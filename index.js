const express = require('express');
const axios = require('axios');
const cheerio = require('cheerio');
const path = require('path');
const fs = require('fs');
const crypto = require('crypto');
const http = require('http');
const https = require('https');
const { pipeline } = require('stream');

const app = express();
const PORT = process.env.PORT || 3000;

/* =========================================================
   APP
========================================================= */

app.disable('x-powered-by');
try { app.use(require('compression')()); } catch { console.log('Tip: npm i compression (smaller responses)'); }
app.use(express.json({ limit: '5mb' }));

const PUBLIC_DIR = path.join(__dirname, 'public');
app.use(express.static(PUBLIC_DIR));

/* =========================================================
   GLOBAL CONFIG
========================================================= */

const HEADERS = {
  'User-Agent':
    'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36',
  'Accept-Language': 'en-US,en;q=0.9',
  Accept: 'text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8',
};

const WT = 'https://www.webtoons.com';
const WT_COOKIE = 'needGDPR=false; needCCPA=false; needCOPPA=false; ageGatePass=true; locale=en';

// WeebCentral (HTML scraping, no official API). Set WEEBCENTRAL_BASE if the domain changes.
const WEEBC = (process.env.WEEBCENTRAL_BASE || 'https://weebcentral.com').replace(/\/$/, '');
const MGEKO = (process.env.MGEKO_BASE || 'https://www.mgeko.cc').replace(/\/$/, '');

const clean = (s) => (s || '').replace(/\s+/g, ' ').trim();

function abs(base, href) {
  if (!href) return null;
  try {
    return new URL(href, base).href;
  } catch {
    if (String(href).startsWith('http')) return href;
    return base + href;
  }
}

/* Shared HTTP client */
const client = axios.create({
  httpAgent: new http.Agent({ keepAlive: true, maxSockets: 32 }),
  httpsAgent: new https.Agent({ keepAlive: true, maxSockets: 32 }),
  maxRedirects: 5,
});

/* =========================================================
   ACCOUNT SYNC (PostgreSQL)
========================================================= */

const { Pool } = require('pg');

const DATABASE_URL = process.env.DATABASE_URL || '';

// Replit's built-in database (host "helium") and localhost don't speak SSL; hosted ones (Neon, Supabase ...) do
const useSsl = !!DATABASE_URL && !/localhost|127\.0\.0\.1|@helium[:/]|sslmode=disable/i.test(DATABASE_URL);

const pool = new Pool({
  connectionString: DATABASE_URL || undefined,
  ssl: useSsl ? { rejectUnauthorized: false } : false,
});

// A dropped idle connection must never crash the server
pool.on('error', (err) => console.error('[Database] idle client error:', err.message));

// Where the OLD file-based accounts lived. Anything found here is imported into the database at startup
// (safe to repeat: a file only replaces a row when the file is newer). Set SKIP_LEGACY_IMPORT=1 to turn it off.
const LEGACY_ACCOUNT_DIR = process.env.ACCOUNT_DIR || path.join(__dirname, 'data', 'accounts');

// No 0/O/1/I so codes are easy to read and type
const CODE_ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';

function normalizeCode(input) {
  return String(input || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
}

function formatCode(raw) {
  return raw.replace(/(.{4})(?=.)/g, '$1-');
}

function generateCode() {
  let out = '';
  for (let i = 0; i < 12; i++) {
    out += CODE_ALPHABET[crypto.randomInt(CODE_ALPHABET.length)];
  }
  return out;
}

function hashCode(rawCode) {
  return crypto.createHash('sha256').update(rawCode).digest('hex');
}

function cleanAccountData(data) {
  const obj = (v) => (v && typeof v === 'object' && !Array.isArray(v) ? v : {});
  return {
    favs: obj(data?.favs),
    history: obj(data?.history),
    read: obj(data?.read),
  };
}

/* ---------- Database readiness ---------- */

let dbReady = false;
let dbError = null;
let dbInitPromise = null;

// Creates the table (and imports old files) the first time it is called. If the database was not
// reachable, the next call tries again instead of staying broken until the server restarts.
function ensureDb() {
  if (dbReady) return Promise.resolve(true);

  if (!dbInitPromise) {
    dbInitPromise = (async () => {
      if (!DATABASE_URL) throw new Error('DATABASE_URL is not set');

      await pool.query(`
        CREATE TABLE IF NOT EXISTS accounts (
          code_hash TEXT PRIMARY KEY,
          code TEXT NOT NULL,
          updated BIGINT NOT NULL,
          data JSONB NOT NULL
        );
      `);

      dbReady = true;
      dbError = null;
      console.log('[Database] Accounts table ready');

      await importLegacyAccounts();
      return true;
    })()
      .catch((err) => {
        dbError = err.message;
        console.error('[Database Init Error]', err.message);
        return false;
      })
      .finally(() => {
        dbInitPromise = null;
      });
  }

  return dbInitPromise;
}

/* ---------- Account storage ---------- */

async function writeAccount(rawCode, data, updated = Date.now()) {
  await pool.query(
    `INSERT INTO accounts (code_hash, code, updated, data)
     VALUES ($1, $2, $3, $4::jsonb)
     ON CONFLICT (code_hash)
     DO UPDATE SET code = EXCLUDED.code, updated = EXCLUDED.updated, data = EXCLUDED.data`,
    [hashCode(rawCode), formatCode(rawCode), Math.floor(updated), JSON.stringify(cleanAccountData(data))]
  );
}

// Throws on a database problem (it used to return null, which showed up as "Account not found")
async function readAccount(rawCode) {
  const result = await pool.query('SELECT code, updated, data FROM accounts WHERE code_hash = $1', [hashCode(rawCode)]);
  if (!result.rows.length) return null;

  const row = result.rows[0];
  return { code: row.code, updated: Number(row.updated), data: row.data };
}

async function codeExists(rawCode) {
  const result = await pool.query('SELECT 1 FROM accounts WHERE code_hash = $1', [hashCode(rawCode)]);
  return result.rows.length > 0;
}

/* ---------- Import of the old account files ---------- */

// Understands the shapes the old server wrote:
//   { code, updated, data: { favs, history, read } }
//   { data: ... } with the code only in the file name
//   { favs, history, read }  (the file is the data)
function extractLegacyAccount(parsed, filename, mtime) {
  if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) return null;

  let code = normalizeCode(parsed.code || parsed.accountCode || parsed.account_code);
  if (code.length !== 12) code = normalizeCode(String(filename).replace(/\.json$/i, ''));
  if (code.length !== 12) return null;

  let data = parsed.data ?? parsed.state ?? parsed.payload ?? null;
  if (typeof data === 'string') {
    try {
      data = JSON.parse(data);
    } catch {
      data = null;
    }
  }
  if ((!data || typeof data !== 'object') && (parsed.favs || parsed.history || parsed.read)) data = parsed;

  // BIGINT column: must be a whole number (file mtimes are fractional)
  const updated = Math.floor(Number(parsed.updated ?? parsed.updatedAt ?? parsed.updated_at) || mtime || Date.now());
  return { code, updated, data: data || {} };
}

async function importLegacyAccounts() {
  if (process.env.SKIP_LEGACY_IMPORT === '1') return;

  let files;
  try {
    files = fs.readdirSync(LEGACY_ACCOUNT_DIR).filter((f) => /\.json$/i.test(f));
  } catch {
    return; // no old folder: nothing to import
  }
  if (!files.length) return;

  let added = 0;
  let refreshed = 0;
  let upToDate = 0;
  let skipped = 0;

  for (const file of files) {
    try {
      const full = path.join(LEGACY_ACCOUNT_DIR, file);
      const parsed = JSON.parse(fs.readFileSync(full, 'utf8'));
      const acc = extractLegacyAccount(parsed, file, fs.statSync(full).mtimeMs);

      if (!acc) {
        skipped++;
        console.warn('[Accounts] Skipped (no 12-character code found):', file);
        continue;
      }

      const existing = await pool.query('SELECT updated FROM accounts WHERE code_hash = $1', [hashCode(acc.code)]);

      if (existing.rows.length && Number(existing.rows[0].updated) >= acc.updated) {
        upToDate++; // the database copy is the same or newer
        continue;
      }

      await writeAccount(acc.code, acc.data, acc.updated);
      if (existing.rows.length) refreshed++;
      else added++;
    } catch (err) {
      skipped++;
      console.error('[Accounts] Could not import', file, '-', err.message);
    }
  }

  console.log(
    `[Accounts] Imported old account files from ${LEGACY_ACCOUNT_DIR}: ${files.length} file(s) -> ` +
      `${added} added, ${refreshed} updated, ${upToDate} already up to date, ${skipped} skipped`
  );
}

/* ---------- Brute-force protection ---------- */

// 10 attempts per IP per 10 minutes
const loginAttempts = new Map();
function tooManyAttempts(ip) {
  const now = Date.now();
  const entry = loginAttempts.get(ip) || { count: 0, reset: now + 10 * 60 * 1000 };
  if (now > entry.reset) {
    entry.count = 0;
    entry.reset = now + 10 * 60 * 1000;
  }
  entry.count++;
  loginAttempts.set(ip, entry);
  return entry.count > 10;
}

/* ---------- Routes ---------- */

// Every account route needs the database; say so plainly if it is down
app.use('/api/account', async (req, res, next) => {
  try {
    if (await ensureDb()) return next();
  } catch {}
  res.status(503).json({
    ok: false,
    error: 'The account database is not available right now. Check DATABASE_URL and the server log.',
  });
});

app.post('/api/account/create', async (req, res) => {
  try {
    let raw;
    do {
      raw = generateCode();
    } while (await codeExists(raw));

    // A brand-new account must ALWAYS start empty.
    const data = { favs: {}, history: {}, read: {} };
    await writeAccount(raw, data);
    res.json({ ok: true, code: formatCode(raw), data });
  } catch (err) {
    console.error('[Account Create]', err.message);
    res.status(500).json({ ok: false, error: 'Could not create account' });
  }
});

app.post('/api/account/login', async (req, res) => {
  if (tooManyAttempts(req.ip)) {
    return res.status(429).json({ ok: false, error: 'Too many attempts. Try again later.' });
  }

  const raw = normalizeCode(req.body?.code);
  if (raw.length !== 12) {
    return res.status(400).json({ ok: false, error: 'Enter a 12-character account code.' });
  }

  let account;
  try {
    account = await readAccount(raw);
  } catch (err) {
    console.error('[Account Login]', err.message);
    return res.status(500).json({ ok: false, error: 'Account database error. Try again in a moment.' });
  }

  if (!account) {
    return res.status(404).json({ ok: false, error: 'Account not found' });
  }

  res.json({ ok: true, code: formatCode(raw), data: cleanAccountData(account.data) });
});

app.put('/api/account/data', async (req, res) => {
  const raw = normalizeCode(req.body?.code);
  if (raw.length !== 12) {
    return res.status(400).json({ ok: false, error: 'Invalid account code' });
  }

  try {
    if (!(await codeExists(raw))) {
      // The browser still holds this code and its data, but the server has no row for it
      // (the database was reset, or the old file was never imported). Restore it from the
      // browser's copy instead of failing forever. Creating rows is rate limited per IP.
      if (tooManyAttempts(req.ip + ':restore')) {
        return res.status(429).json({ ok: false, error: 'Too many attempts. Try again later.' });
      }
      console.log('[Accounts] Restoring a missing account from the browser copy:', formatCode(raw).slice(0, 4) + '-****-****');
    }

    await writeAccount(raw, req.body?.data);
    res.json({ ok: true });
  } catch (err) {
    console.error('[Account Save]', err.message);
    res.status(500).json({ ok: false, error: 'Save failed' });
  }
});

ensureDb(); // warm up now so the first request is fast and problems show in the log immediately

/* =========================================================
   CONCURRENCY
========================================================= */

async function pmap(items, limit, fn) {
  const out = new Array(items.length);
  let cursor = 0;
  const workers = Math.min(limit, items.length);

  await Promise.all(
    Array.from({ length: workers }, async () => {
      while (true) {
        const index = cursor++;
        if (index >= items.length) break;
        try {
          out[index] = await fn(items[index], index);
        } catch (err) {
          console.error('[pmap]', err.message);
          out[index] = null;
        }
      }
    })
  );

  return out;
}

/* =========================================================
   IMAGE HELPERS
========================================================= */

function imgSrc($img, base) {
  if (!$img || !$img.length) return null;

  const attrs = ['data-src', 'data-original', 'data-lazy-src', 'data-src-url', 'data-image', 'data-url', 'src'];

  for (const attr of attrs) {
    const value = $img.attr(attr);
    if (!value || value.startsWith('data:')) continue;
    if (value.startsWith('//')) return 'https:' + value;
    return abs(base, value);
  }

  const srcset = $img.attr('data-srcset') || $img.attr('srcset') || $img.attr('data-lazy-srcset');

  if (srcset) {
    const first = srcset.split(',').map((x) => x.trim()).filter(Boolean)[0];
    if (first) {
      const url = first.split(/\s+/)[0];
      if (url.startsWith('//')) return 'https:' + url;
      return abs(base, url);
    }
  }

  return null;
}

function cover(url, referer = '') {
  if (!url) return null;
  return '/api/proxy-image?url=' + encodeURIComponent(url) + '&referer=' + encodeURIComponent(referer);
}

function proxied(pages) {
  return pages.map((page) => ({
    proxiedUrl:
      '/api/proxy-image?url=' +
      encodeURIComponent(page.url) +
      '&referer=' +
      encodeURIComponent(page.referer || ''),
  }));
}

/* =========================================================
   HTML CACHE
========================================================= */

const htmlCache = new Map();
const HTML_TTL = 5 * 60 * 1000;

const inflight = new Map();

async function load(url, referer, cookie, ttl = HTML_TTL) {
  const key = url + '|' + (cookie || '');
  const cached = htmlCache.get(key);
  if (cached && Date.now() - cached.at < ttl) return cheerio.load(cached.html);

  // Requests for the same URL that are already running share one fetch
  if (!inflight.has(key)) {
    const p = client
      .get(url, {
        timeout: 20000,
        headers: {
          ...HEADERS,
          ...(referer ? { Referer: referer } : {}),
          ...(cookie ? { Cookie: cookie } : {}),
        },
        validateStatus: (status) => status >= 200 && status < 400,
      })
      .then((response) => {
        const html = String(response.data);
        htmlCache.set(key, { at: Date.now(), html });
        if (htmlCache.size > 500) htmlCache.delete(htmlCache.keys().next().value);
        return html;
      })
      .finally(() => inflight.delete(key));
    inflight.set(key, p);
  }

  return cheerio.load(await inflight.get(key));
}

/* =========================================================
   IMAGE PROXY (memory + disk cache, in-flight dedupe)
========================================================= */

// Add more image hosts with PROXY_ALLOW=host1.com,host2.net
const PROXY_HOSTS = [
  'mangadex.org', 'mangadex.network', 'asurascans.com', 'asuracomic.net',
  'webtoons.com', 'pstatic.net',
  'weebcentral.com', 'planeptune.us', 'lastation.us', 'lowee.us', 'compsci88.com',
  'mgeko.cc', 'mgeko.com', 'imgsrv5.com',
  // MangaBaka covers
  'mangabaka.dev', 'mangabaka.org',
  ...(process.env.PROXY_ALLOW || '').split(',').map((x) => x.trim()).filter(Boolean),
];
const hostAllowed = (h) => PROXY_HOSTS.some((d) => h === d || h.endsWith('.' + d));

const PRIVATE_HOST = /^(localhost|127\.|10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|169\.254\.|0\.|\[?::1)/i;

function mdFallbackImage(url) {
  if (!/\.mangadex\.network$/i.test(url.hostname)) return null;
  const m = url.pathname.match(/\/(data|data-saver)\/[^/]+\/[^/]+$/);
  return m ? 'https://uploads.mangadex.org' + m[0] : null;
}

/* ---------- Caches ---------- */

const IMG_CACHE_DIR = process.env.IMG_CACHE_DIR || path.join(__dirname, '.cache', 'images');
const IMG_MEM_MAX = Number(process.env.IMG_MEM_MAX || 500);
const IMG_MEM_BYTES = Number(process.env.IMG_MEM_BYTES || 128 * 1024 * 1024);   // ~128 MB
const IMG_DISK_TTL = Number(process.env.IMG_DISK_TTL || 7 * 24 * 60 * 60 * 1000); // 7 days
const IMG_MAX_BYTES = Number(process.env.IMG_MAX_BYTES || 12 * 1024 * 1024);      // only cache ≤ 12 MB
const IMG_HARD_LIMIT = Number(process.env.IMG_HARD_LIMIT || 32 * 1024 * 1024);    // refuse anything > 32 MB
const IMG_UPSTREAM_TIMEOUT = Number(process.env.IMG_UPSTREAM_TIMEOUT || 10000);

try { fs.mkdirSync(IMG_CACHE_DIR, { recursive: true }); } catch {}

// --- in-memory LRU keyed on total bytes ---
const imgMem = new Map();     // key -> { type, body: Buffer }
let imgMemBytes = 0;
const imgInflight = new Map(); // key -> Promise

function imgMemGet(key) {
  const hit = imgMem.get(key);
  if (!hit) return null;
  imgMem.delete(key);         // move to end
  imgMem.set(key, hit);
  return hit;
}
function imgMemSet(key, entry) {
  const prev = imgMem.get(key);
  if (prev) { imgMemBytes -= prev.body.length; imgMem.delete(key); }
  imgMem.set(key, entry);
  imgMemBytes += entry.body.length;
  while (imgMemBytes > IMG_MEM_BYTES || imgMem.size > IMG_MEM_MAX) {
    const oldestKey = imgMem.keys().next().value;
    const oldest = imgMem.get(oldestKey);
    imgMem.delete(oldestKey);
    imgMemBytes -= oldest.body.length;
  }
}

// --- disk cache (safe to delete any time) ---
const imgDiskHash = (key) => crypto.createHash('sha1').update(key).digest('hex');
const imgDiskPath = (key) => {
  const h = imgDiskHash(key);
  return path.join(IMG_CACHE_DIR, h.slice(0, 2), h);
};

function imgDiskGet(key) {
  try {
    const p = imgDiskPath(key);
    const stat = fs.statSync(p);
    if (Date.now() - stat.mtimeMs > IMG_DISK_TTL) return null;
    const meta = JSON.parse(fs.readFileSync(p + '.json', 'utf8'));
    return { type: meta.type || 'application/octet-stream', body: fs.readFileSync(p) };
  } catch {
    return null;
  }
}
function imgDiskSet(key, type, body) {
  try {
    const p = imgDiskPath(key);
    fs.mkdirSync(path.dirname(p), { recursive: true });
    fs.writeFileSync(p, body);
    fs.writeFileSync(p + '.json', JSON.stringify({ type }));
  } catch (err) {
    console.warn('[Image Proxy] disk cache write failed:', err.message);
  }
}

// Housekeeping: sweep expired entries once an hour (unref so it never keeps the process alive on shutdown)
setInterval(() => {
  try {
    const now = Date.now();
    const stack = [IMG_CACHE_DIR];
    while (stack.length) {
      const dir = stack.pop();
      for (const name of fs.readdirSync(dir)) {
        const full = path.join(dir, name);
        let stat;
        try { stat = fs.statSync(full); } catch { continue; }
        if (stat.isDirectory()) stack.push(full);
        else if (now - stat.mtimeMs > IMG_DISK_TTL && name.endsWith('.json')) {
          const body = full.slice(0, -5);
          try { fs.unlinkSync(body); } catch {}
          try { fs.unlinkSync(full); } catch {}
        }
      }
    }
  } catch {}
}, 60 * 60 * 1000).unref?.();

/* ---------- Upstream fetch ---------- */

async function imgFetch(url, referer) {
  const response = await client.get(url, {
    responseType: 'arraybuffer',
    timeout: IMG_UPSTREAM_TIMEOUT,
    maxRedirects: 3,
    maxContentLength: IMG_HARD_LIMIT,
    // `Accept-Encoding: identity` keeps the CDN from gzipping images (which would waste CPU on both ends)
    headers: {
      ...HEADERS,
      Accept: 'image/avif,image/webp,image/apng,image/*,*/*;q=0.8',
      'Accept-Encoding': 'identity',
      ...(referer ? { Referer: referer } : {}),
    },
    validateStatus: (s) => s >= 200 && s < 300,
  });
  const type = response.headers['content-type'] || 'application/octet-stream';
  return { type, body: Buffer.from(response.data) };
}

async function getImage(target, referer) {
  const key = target.href + '|' + referer;

  const mem = imgMemGet(key);
  if (mem) return mem;

  const disk = imgDiskGet(key);
  if (disk) {
    imgMemSet(key, disk);
    return disk;
  }

  // Two callers asking for the same image share one upstream fetch
  const pending = imgInflight.get(key);
  if (pending) return pending;

  const p = (async () => {
    let response;
    try {
      response = await imgFetch(target.href, referer);
    } catch (err) {
      const fallback = mdFallbackImage(target);
      if (!fallback) throw err;
      console.log('[Image Proxy] MangaDex node failed, using uploads.mangadex.org:', err.message);
      response = await imgFetch(fallback, referer);
    }

    if (!response.type.startsWith('image/') && !response.type.includes('octet-stream')) {
      throw Object.assign(new Error('Not an image: ' + response.type), { status: 415 });
    }

    if (response.body.length <= IMG_MAX_BYTES) {
      imgMemSet(key, response);
      imgDiskSet(key, response.type, response.body);
    }
    return response;
  })().finally(() => imgInflight.delete(key));

  imgInflight.set(key, p);
  return p;
}

/* ---------- Route ---------- */

app.get('/api/proxy-image', async (req, res) => {
  let target;
  try {
    target = new URL(req.query.url);
  } catch {
    return res.status(400).send('Bad URL');
  }

  if (!/^https?:$/.test(target.protocol) || PRIVATE_HOST.test(target.hostname) || !hostAllowed(target.hostname)) {
    console.warn('[Image Proxy] blocked host:', target.hostname, '(add it with PROXY_ALLOW if it is legitimate)');
    return res.status(400).send('Blocked URL');
  }

  const referer = req.query.referer ? String(req.query.referer) : '';
  const etag = '"' + crypto.createHash('sha1').update(target.href + '|' + referer).digest('hex').slice(0, 20) + '"';

  res.setHeader('ETag', etag);
  if (req.headers['if-none-match'] === etag) return res.status(304).end();

  try {
    const { type, body } = await getImage(target, referer);
    res.setHeader('Content-Type', type);
    res.setHeader('Cache-Control', 'public, max-age=604800, immutable');
    res.end(body);
  } catch (err) {
    if (err.status === 415) return res.status(415).send('Not an image');
    console.error('[Image Proxy]', err.message);
    if (!res.headersSent) res.status(502).send('Proxy error');
  }
});

/* =========================================================
   GENERIC INFO
========================================================= */

function genericInfo($) {
  const uniqueText = (selector) => [
    ...new Set(
      $(selector)
        .map((_, element) => clean($(element).text()))
        .get()
        .filter((text) => text && text.length < 150)
    ),
  ];

  return {
    description: clean(
      $('meta[property="og:description"]').attr('content') ||
        $('meta[name="description"]').attr('content') ||
        ''
    ),
    genres: uniqueText('a[href*="genre"]').slice(0, 12),
    author: uniqueText('a[href*="author"]').slice(0, 3).join(', '),
  };
}

/* =========================================================
   WEBTOONS
========================================================= */

function webtoonTitleFromLink($, el) {
  const element = $(el);
  const selectors = ['.subj', '.title', '.title_area', '.info .title', 'strong', 'h3'];

  for (const selector of selectors) {
    const text = clean(element.find(selector).first().text());
    if (text) return text;
  }

  const alt = clean(element.find('img').first().attr('alt'));
  if (alt) return alt.replace(/\s+(webtoon|comic)$/i, '').trim();

  const p = clean(element.find('p').first().text());
  if (p) return p;

  return clean(element.text());
}

function webtoonSeriesId(href) {
  if (!href) return null;
  const absolute = abs(WT, href);
  if (!absolute) return null;

  try {
    const url = new URL(absolute);
    const titleNo = url.searchParams.get('title_no');
    if (titleNo) return titleNo;
    return url.href;
  } catch {
    return absolute;
  }
}

function webtoonIsSeriesLink(href) {
  if (!href) return false;

  try {
    const url = new URL(abs(WT, href));
    if (url.hostname !== new URL(WT).hostname) return false;
    if (url.searchParams.has('title_no')) return true;
    return /^\/en\/[^/]+\/[^/]+\/list\/?$/i.test(url.pathname);
  } catch {
    return false;
  }
}

function wtCards($, limit = 24) {
  const found = new Map();

  $('a[href]').each((_, el) => {
    const href = $(el).attr('href');
    if (!webtoonIsSeriesLink(href)) return;

    const absolute = abs(WT, href);
    const id = webtoonSeriesId(href);
    if (!id || found.has(id)) return;

    // The URL slug (/en/action/omniscient-reader/list) is a clean title that doesn't depend on page markup
    let slug = '';
    try {
      const parts = new URL(absolute).pathname.split('/').filter(Boolean);
      const li = parts.indexOf('list');
      if (li > 0) slug = parts[li - 1].replace(/-/g, ' ');
    } catch {}

    const alt = clean($(el).find('img').first().attr('alt')).replace(/\s+(webtoon|comic)$/i, '').trim();
    const title = webtoonTitleFromLink($, el) || slug;
    if (!title) return;

    let image = imgSrc($(el).find('img').first(), WT);
    if (!image) image = imgSrc($(el).parent().find('img').first(), WT);
    if (!image) image = imgSrc($(el).closest('li').find('img').first(), WT);
    if (!image) image = imgSrc($(el).closest('[class]').find('img').first(), WT);

    found.set(id, {
      id: absolute,
      title,
      names: [...new Set([title, slug, alt].filter(Boolean))],
      cover: cover(image, WT + '/'),
    });
  });

  return [...found.values()].slice(0, limit);
}

const webtoons = {
  async info(id) {
    if (/^\d+$/.test(String(id))) {
      throw new Error('Webtoon requires the full series URL. Search again and open the result.');
    }

    const $ = await load(abs(WT, id), WT + '/', WT_COOKIE);
    const info = genericInfo($);

    const genres = [
      ...new Set(
        $('.genre')
          .map((_, e) => clean($(e).text()))
          .get()
          .filter(Boolean)
      ),
    ];

    if (genres.length) info.genres = genres.slice(0, 12);

    info.author =
      clean(
        $('meta[property="com-linewebtoon:webtoon:author"]').attr('content') ||
          $('.author_area, .author').first().text()
      )
        .replace(/author info/i, '')
        .trim() || info.author;

    info.description =
      clean($('p.summary').first().text()) ||
      clean($('meta[property="og:description"]').attr('content')) ||
      info.description;

    return info;
  },

  async search(query) {
    query = clean(query);
    if (!query) return [];

    if (/^https?:\/\/(www\.)?webtoons\.com\/.+/i.test(query)) {
      return [{ id: query, title: 'Open pasted Webtoon' }];
    }

    const urls = [
      WT + '/en/search?keyword=' + encodeURIComponent(query),
      WT + '/en/search?keyword=' + encodeURIComponent(query) + '&sortOrder=POPULAR',
    ];

    let results = [];

    for (const url of urls) {
      try {
        const $ = await load(url, WT + '/', WT_COOKIE, 5 * 60 * 1000);
        results = wtCards($, 24);
        if (results.length) break;
      } catch (err) {
        console.error('[Webtoon Search]', err.message);
      }
    }

    // Search page empty, JS-rendered, or unrelated? Look through the catalog pages instead
    const hit = (item) => [item.title, ...(item.names || [])].some((n) => matchesQuery(n, query));

    if (!results.some(hit)) {
      try {
        const extra = (await this.catalog()).filter(hit);
        const ids = new Set(results.map((r) => r.id));
        results = [...extra.filter((c) => !ids.has(c.id)), ...results].slice(0, 24);
      } catch (err) {
        console.error('[Webtoon Catalog]', err.message);
      }
    }

    return results;
  },

  // Built once and shared for 30 minutes (it used to be re-parsed on every failed search)
  catalog() {
    const hit = this._catalog;
    if (hit && Date.now() - hit.at < 30 * 60 * 1000) return hit.promise;

    const promise = this._loadCatalog().then(
      (list) => {
        if (!list.length && this._catalog && this._catalog.promise === promise) this._catalog = null;
        return list;
      },
      (err) => {
        if (this._catalog && this._catalog.promise === promise) this._catalog = null;
        throw err;
      }
    );
    this._catalog = { at: Date.now(), promise };
    return promise;
  },

  async _loadCatalog() {
    // /en/originals alone only lists today's weekday, so every day (and the
    // completed tab) is loaded to cover the whole Originals catalog
    const days = ['monday', 'tuesday', 'wednesday', 'thursday', 'friday', 'saturday', 'sunday', 'complete'];
    const urls = [
      WT + '/en/ranking/trending',
      WT + '/en/ranking/originals',
      ...days.map((d) => WT + '/en/originals/' + d),
    ];
    const all = new Map();

    // A page that errors (like the 500s on the sortOrder pages) is skipped for 30 minutes
    // instead of being retried and logged on every search
    this._badUrls = this._badUrls || new Map();
    const live = urls.filter((u) => !(this._badUrls.get(u) > Date.now() - 30 * 60 * 1000));

    // A few at a time (gentler on Webtoons than all at once), merged in the original order
    const pages = await pmap(live, 4, async (url) => {
      try {
        return await load(url, WT + '/', WT_COOKIE, 30 * 60 * 1000);
      } catch (err) {
        this._badUrls.set(url, Date.now());
        console.error('[Webtoon Catalog] skipping', url, '-', err.message);
        return null;
      }
    });

    pages.forEach(($) => {
      if ($) wtCards($, 500).forEach((c) => all.set(c.id, c));
    });

    return [...all.values()];
  },

  async trending() {
    const urls = [
      WT + '/en/ranking/trending',
      WT + '/en/ranking/trending?webtoon-platform-redirect=true',
      WT + '/en/ranking/originals',
    ];

    for (const url of urls) {
      try {
        const $ = await load(url, WT + '/', WT_COOKIE, 10 * 60 * 1000);
        const items = wtCards($, 20);
        console.log(`[Webtoons] ${url} -> ${items.length} series`);
        if (items.length) return items;
      } catch (err) {
        console.error('[Webtoons Trending]', url, err.message);
      }
    }

    return [];
  },

  async chapters(id) {
    const seriesUrl = abs(WT, id);
    if (!seriesUrl) throw new Error('Invalid Webtoon series URL');

    const fetchPage = async (page) => {
      try {
        const url = new URL(seriesUrl);
        if (page > 1) url.searchParams.set('page', page);

        const $ = await load(url.toString(), WT + '/', WT_COOKIE);

        let links = $('#_listUl li a');
        if (!links.length) links = $('a[href*="/viewer"][href*="episode_no="]');
        if (!links.length) links = $('a[href*="episode_no="]');

        const items = [];

        links.each((_, el) => {
          const href = $(el).attr('href');
          if (!href) return;

          const match = href.match(/episode_no=(\d+)/);
          if (!match) return;

          const number = parseInt(match[1], 10);

          const title =
            clean($(el).find('.subj span').first().text()) ||
            clean($(el).find('.subj, .sub_title').first().text()) ||
            clean($(el).text()) ||
            `Episode ${number}`;

          items.push({ key: String(number), no: number, id: abs(WT, href), title });
        });

        return items;
      } catch (err) {
        console.error('[Webtoon Chapter Page]', err.message);
        return [];
      }
    };

    const first = await fetchPage(1);
    if (!first.length) return [];

    const all = new Map();
    const add = (items) => items.forEach((item) => all.set(item.key, item));

    add(first);

    const perPage = first.length;
    const maxNo = Math.max(...first.map((item) => item.no));
    const estimatedPages = Math.ceil(maxNo / Math.max(perPage, 1)) + 1;

    if (estimatedPages > 2) {
      const pages = Array.from({ length: Math.min(estimatedPages, 300) - 1 }, (_, i) => i + 2);
      const results = await pmap(pages, 12, fetchPage);
      results.filter(Boolean).forEach(add);
    } else {
      const batchSize = 8;

      for (let start = 2; start <= 300; start += batchSize) {
        const before = all.size;
        const results = await Promise.all(
          Array.from({ length: batchSize }, (_, i) => fetchPage(start + i))
        );
        results.forEach(add);
        if (all.size === before) break;
      }
    }

    return [...all.values()]
      .sort((a, b) => a.no - b.no)
      .map(({ id, title }) => ({ id, title }));
  },

  async pages(chapterId) {
    const $ = await load(abs(WT, chapterId), WT + '/', WT_COOKIE);
    const pages = [];

    $('#_imageList img, .viewer_img img, img._images').each((_, el) => {
      const src = $(el).attr('data-url') || $(el).attr('data-src') || $(el).attr('src');
      if (src && /^https?:\/\//i.test(src)) {
        pages.push({ url: src, referer: WT + '/' });
      }
    });

    return proxied(pages);
  },
};

/* =========================================================
   MANGADEX
========================================================= */

const LANG_TYPE = { ko: 'Manhwa', ja: 'Manga', zh: 'Manhua', 'zh-hk': 'Manhua' };

function mdCard(item, withNames = false) {
  const titleObject = item.attributes?.title || {};
  const coverRelation = item.relationships?.find((r) => r.type === 'cover_art');
  const file = coverRelation?.attributes?.fileName;

  return {
    id: item.id,
    title: titleObject.en || Object.values(titleObject)[0] || 'Unknown Title',
    // Alternate titles let the "Available on" matcher recognise a series under another name
    ...(withNames
      ? {
          names: [
            ...Object.values(titleObject),
            ...(item.attributes?.altTitles || []).flatMap((o) => Object.values(o)),
          ].filter(Boolean),
        }
      : {}),
    cover: file
      ? cover(`https://uploads.mangadex.org/covers/${item.id}/${file}.256.jpg`, 'https://mangadex.org/')
      : null,
  };
}

const mdAtHome = new Map();

const MD_SITES = {
  'kmanga.kodansha.com': 'K Manga', 'mangaplus.shueisha.co.jp': 'MANGA Plus', 'comikey.com': 'Comikey',
  'azuki.co': 'Azuki', 'inkr.com': 'INKR', 'viz.com': 'VIZ', 'bilibilicomics.com': 'Bilibili Comics',
  'tappytoon.com': 'Tappytoon', 'webtoons.com': 'Webtoon', 'tapas.io': 'Tapas', 'mangaup.net': 'Manga UP!',
};
function mdSiteName(url) {
  try {
    const host = new URL(url).hostname.replace(/^www\./, '');
    const key = Object.keys(MD_SITES).find((d) => host === d || host.endsWith('.' + d));
    return key ? MD_SITES[key] : host;
  } catch {
    return 'official site';
  }
}

const mangadex = {
  async info(id) {
    const response = await client.get('https://api.mangadex.org/manga/' + encodeURIComponent(id), {
      params: { 'includes[]': ['author', 'artist'] },
      timeout: 15000,
    });

    const data = response.data;
    const attributes = data.data.attributes;

    const people = (type) =>
      [
        ...new Set(
          data.data.relationships
            .filter((r) => r.type === type)
            .map((r) => r.attributes && r.attributes.name)
            .filter(Boolean)
        ),
      ].join(', ');

    const raw = attributes.description?.en || Object.values(attributes.description || {})[0] || '';

    return {
      description: raw
        .split(/\n\s*---/)[0]
        .replace(/\[([^\]]+)\]\([^)]*\)/g, '$1')
        .replace(/[*_]{1,3}/g, '')
        .trim(),
      genres: (attributes.tags || []).map((tag) => tag.attributes?.name?.en).filter(Boolean),
      status: attributes.status,
      year: attributes.year,
      type: LANG_TYPE[attributes.originalLanguage],
      author: people('author'),
      artist: people('artist'),
    };
  },

  async list(params = {}, withNames = false) {
    const response = await client.get('https://api.mangadex.org/manga', {
      params: { limit: 24, 'includes[]': 'cover_art', ...params },
      timeout: 15000,
    });

    return response.data.data.map((item) => mdCard(item, withNames));
  },

  // MangaDex sorts searches by "latest upload" unless told otherwise, which puts spin-offs and
  // side stories ahead of the main series. Relevance puts the best title match first.
  search(query) {
    return this.list({ title: query, 'order[relevance]': 'desc' }, true);
  },

  // GET /manga/{id}/feed (https://api.mangadex.org/docs/04-chapter/feed/), paged with limit/offset
  // (max 500 per request, 10,000 total). MangaDex lists one entry per scanlation group, so a chapter
  // translated by three groups appears three times, and licensed series often only have "external"
  // entries (links to MangaPlus, K Manga ...) or removed ones, which have no images to read.
  // One readable copy of each chapter is kept, preferring the group that translated the most.
  async chapters(id) {
    const feed = async (extra) => {
      const out = [];
      let offset = 0;
      let total = 1;
      while (offset < total && offset < 10000) {
        const r = await client.get('https://api.mangadex.org/manga/' + encodeURIComponent(id) + '/feed', {
          params: {
            'translatedLanguage[]': ['en'],
            'contentRating[]': ['safe', 'suggestive', 'erotica', 'pornographic'],
            'order[volume]': 'asc',
            'order[chapter]': 'asc',
            limit: 500,
            offset,
            ...extra,
          },
          timeout: 15000,
        });
        total = r.data.total || 0;
        out.push(...(r.data.data || []));
        offset += 500;
      }
      return out;
    };

    // includeExternalUrl / includeEmptyPages / includeFuturePublishAt are left unset on purpose.
    // Per https://api.mangadex.org/docs/04-chapter/search/ setting one to 1 means "ONLY chapters
    // with that condition" (includeExternalUrl=1 returns nothing but official links), and 0 means
    // "none of them". Unset returns every released chapter: readable scans and official links alike.
    const all = await feed({});

    const at = (ch) => ch.attributes || {};
    const groupOf = (ch) => ch.relationships?.find((r) => r.type === 'scanlation_group')?.id || 'none';
    const readable = all.filter((ch) => !at(ch).externalUrl && !at(ch).isUnavailable && at(ch).pages > 0);

    const groupCount = new Map();
    readable.forEach((ch) => groupCount.set(groupOf(ch), (groupCount.get(groupOf(ch)) || 0) + 1));

    const better = (a, b) => {
      const ga = groupCount.get(groupOf(a)), gb = groupCount.get(groupOf(b));
      if (ga !== gb) return ga > gb ? a : b;
      if (at(a).pages !== at(b).pages) return at(a).pages > at(b).pages ? a : b;
      return at(a).publishAt > at(b).publishAt ? a : b; // newer upload, usually a fixed version
    };

    // Chapters without a number (oneshots, extras) are all kept
    const keyOf = (ch) => {
      const n = at(ch).chapter;
      return n == null || n === '' || isNaN(parseFloat(n)) ? 'id:' + ch.id : 'n:' + parseFloat(n);
    };

    const byNumber = new Map();
    for (const ch of readable) {
      const cur = byNumber.get(keyOf(ch));
      byNumber.set(keyOf(ch), cur ? better(cur, ch) : ch);
    }

    // Official-only chapters (K Manga, MANGA Plus ...) are listed as links to the publisher,
    // but only where no readable copy of the same chapter exists
    for (const ch of all) {
      const ext = at(ch).externalUrl;
      if (!ext || !/^https:\/\//i.test(ext) || byNumber.has(keyOf(ch))) continue;
      byNumber.set(keyOf(ch), ch);
    }

    if (all.length && !byNumber.size) {
      throw new Error('MangaDex has English chapter entries for this series but none have pages (they were removed). Try another source above.');
    }

    console.log(`[MangaDex Feed] ${id}: ${all.length} entries, ${readable.length} readable -> ${byNumber.size} chapters`);

    return [...byNumber.values()]
      .map((ch) => {
        const n = at(ch).chapter;
        const title = at(ch).title;
        const ext = at(ch).externalUrl;
        const num = parseFloat(n);
        return {
          id: ch.id,
          num: isNaN(num) ? Infinity : num,
          title: n ? 'Chapter ' + n + (title ? ': ' + title : '') : title || 'Oneshot',
          ...(ext ? { external: ext, site: mdSiteName(ext) } : {}),
        };
      })
      .sort((a, b) => a.num - b.num)
      .map(({ num, ...rest }) => rest);
  },

  async pages(chapterId) {
    const hit = mdAtHome.get(chapterId);
    let data = hit && Date.now() - hit.at < 5 * 60 * 1000 ? hit.data : null;

    if (!data) {
      const response = await client.get(
        'https://api.mangadex.org/at-home/server/' + encodeURIComponent(chapterId),
        { timeout: 15000 }
      );
      data = response.data;
      mdAtHome.set(chapterId, { at: Date.now(), data });
      if (mdAtHome.size > 200) mdAtHome.delete(mdAtHome.keys().next().value);
    }

    const files = data.chapter?.data || [];
    if (!files.length) throw new Error('MangaDex has no images for this chapter (it may only be on an official site)');

    return proxied(
      files.map((file) => ({
        url: data.baseUrl + '/data/' + data.chapter.hash + '/' + file,
        referer: 'https://mangadex.org/',
      }))
    );
  },
};

/* =========================================================
   ASURA SCANS
========================================================= */

const ASURA = (process.env.ASURA_BASE || 'https://asurascans.com').replace(/\/$/, '');

// Every apostrophe / quote style is dropped so "Solo Leveling's" and "Solo Levelings" compare equal
const norm = (value) =>
  (value || '')
    .toLowerCase()
    .replace(/['’‘´`"“”]/g, '')
    .replace(/[^a-z0-9]+/g, ' ')
    .trim();

const matchesQuery = (title, query) => {
  const normalizedTitle = norm(title);
  return norm(query)
    .split(' ')
    .filter(Boolean)
    .every((word) => normalizedTitle.includes(word));
};

function asuraTitle($, el, pathName) {
  const alt = clean($(el).find('img').first().attr('alt'));
  if (alt) return alt;

  let title = clean($(el).text())
    .replace(/^\d+\s+/, '')
    .replace(/\s+\d+(\.\d+)?$/, '');

  const half = Math.floor(title.length / 2);
  const a = title.slice(0, half).trim();
  const b = title.slice(half).trim();

  if (a && a === b) title = a;
  if (title) return title;

  return pathName
    .split('/')
    .pop()
    .replace(/-[0-9a-f]{8}$/, '')
    .replace(/-/g, ' ')
    .replace(/\b\w/g, (c) => c.toUpperCase());
}

const asura = {
  async info(id) {
    const $ = await load(abs(ASURA, id), ASURA + '/');
    const info = genericInfo($);

    const unique = (selector) => [
      ...new Set(
        $(selector)
          .map((_, e) => clean($(e).text()))
          .get()
          .filter(Boolean)
      ),
    ];

    info.genres = unique('a[href*="browse?genres="]').slice(0, 12);
    info.author = unique('a[href*="browse?author="]').join(', ');
    info.artist = unique('a[href*="browse?artist="]').join(', ');

    let best = '';

    $('p, div').each((_, e) => {
      if ($(e).children('p, div').length) return;

      const text = clean($(e).text());

      if (
        text.length > best.length &&
        text.length > 80 &&
        text.length < 2500 &&
        !/sign up|reactions|comments/i.test(text)
      ) {
        best = text;
      }
    });

    if (best.length > info.description.length) {
      info.description = best.replace(/\s*Show more\s*$/i, '');
    }

    const body = clean($('body').text());

    info.status = (body.match(/Status\s+([a-z]+)/i) || [])[1];
    info.type = (body.match(/Type\s+([a-z]+)/i) || [])[1];
    info.rating = (body.match(/Rating\s+(\d+(?:\.\d+)?)/i) || [])[1];

    return info;
  },

  async search(query, opts = {}) {
    const found = new Map();
    const q = clean(query);

    const collect = ($) => {
      $('a[href*="/comics/"]').each((_, el) => {
        const href = $(el).attr('href') || '';
        let pathName;

        try {
          pathName = new URL(href, ASURA).pathname.replace(/\/$/, '');
        } catch {
          return;
        }

        if (!/^\/comics\/[^/]+$/i.test(pathName) || found.has(pathName)) return;

        const title = asuraTitle($, el, pathName);
        if (q && !matchesQuery(title, q)) return;

        found.set(pathName, {
          id: pathName,
          title,
          src: imgSrc($(el).find('img').first(), ASURA),
        });
      });
    };

    const urls = [
      ASURA + (q ? '/browse?search=' + encodeURIComponent(q) : '/series-ranking'),
      ASURA + '/series-ranking',
    ];

    for (const url of urls) {
      try {
        collect(await load(url, ASURA + '/'));
        if (found.size) break;
      } catch (err) {
        console.error('[Asura Search]', err.message);
      }
    }

    const items = [...found.values()].slice(0, 24);

    if (opts.covers !== false) {
      await pmap(items.filter((item) => !item.src).slice(0, 12), 6, async (item) => {
        try {
          item.src = (await load(ASURA + item.id, ASURA + '/'))('meta[property="og:image"]').attr('content');
        } catch {}
      });
    }

    return items.map((item) => ({
      id: item.id,
      title: item.title,
      cover: cover(item.src, ASURA + '/'),
    }));
  },

  async coverOf(id) {
    const img = (await load(ASURA + id, ASURA + '/'))('meta[property="og:image"]').attr('content');
    return img ? cover(img, ASURA + '/') : null;
  },

  async chapters(id) {
    const url = abs(ASURA, id);
    const $ = await load(url, ASURA + '/');

    const canonical = (
      $('link[rel="canonical"]').attr('href') ||
      $('meta[property="og:url"]').attr('content') ||
      url
    ).replace(/\/$/, '');

    const found = new Map();

    $('a[href*="/chapter/"]').each((_, el) => {
      const href = $(el).attr('href') || '';
      const match = href.match(/\/chapter\/(\d+(?:\.\d+)?)/);

      if (match && !found.has(match[1])) {
        found.set(match[1], {
          no: parseFloat(match[1]),
          id: new URL(href, ASURA).href,
          title: 'Chapter ' + match[1],
        });
      }
    });

    if (found.size > 1) {
      return [...found.values()]
        .sort((a, b) => a.no - b.no)
        .map(({ id, title }) => ({ id, title }));
    }

    const count = parseInt(
      ($('body').text().match(/(\d[\d,]*)\s*Chapters/i) || [])[1]?.replace(/,/g, ''),
      10
    );

    if (!count) {
      return [...found.values()].map(({ id, title }) => ({ id, title }));
    }

    return Array.from({ length: Math.min(count, 3000) }, (_, index) => ({
      id: canonical + '/chapter/' + (index + 1),
      title: 'Chapter ' + (index + 1),
    }));
  },

  async pages(chapterId) {
    const response = await client.get(chapterId, {
      timeout: 15000,
      headers: { ...HEADERS, Referer: ASURA + '/' },
    });

    const html = String(response.data)
      .replace(/\\\//g, '/')
      .replace(/&quot;/g, '"')
      .replace(/&amp;/g, '&');

    const urls = [];

    for (const match of html.matchAll(
      /https:\/\/cdn\.asurascans\.com\/[^"'\s\\<>)]+\.(?:webp|jpe?g|png|avif)/gi
    )) {
      const url = match[0];
      if (/\/covers\/|logo|avatar|icon/i.test(url)) continue;
      if (!urls.includes(url)) urls.push(url);
    }

    return proxied(urls.map((url) => ({ url, referer: ASURA + '/' })));
  },
};

/* =========================================================
   WEEBCENTRAL (HTML scraping of the site's own HTMX fragments)
========================================================= */

const wcCache = new Map();

async function wcHtml(url, ttl = 5 * 60 * 1000) {
  const hit = wcCache.get(url);
  if (ttl && hit && Date.now() - hit.at < ttl) return cheerio.load(hit.html);

  const r = await client.get(url, {
    timeout: 20000,
    headers: { ...HEADERS, Referer: WEEBC + '/', 'HX-Request': 'true' },
    validateStatus: (s) => s >= 200 && s < 300,
  });

  const html = String(r.data);
  if (ttl) {
    wcCache.set(url, { at: Date.now(), html });
    if (wcCache.size > 300) wcCache.delete(wcCache.keys().next().value);
  }
  return cheerio.load(html);
}

const wcCover = (id) => cover(`https://temp.compsci88.com/cover/normal/${id}.webp`, WEEBC + '/');

const weebcentral = {
  async search(query) {
    query = clean(query);
    if (!query) return [];

    const params = new URLSearchParams({
      text: query,
      sort: 'Best Match',
      order: 'Descending',
      official: 'Any',
      anime: 'Any',
      adult: 'Any',
      display_mode: 'Full Display',
      limit: '32',
      offset: '0',
    });

    const $ = await wcHtml(WEEBC + '/search/data?' + params);
    const found = new Map();

    $('a[href*="/series/"]').each((_, el) => {
      const m = ($(el).attr('href') || '').match(/\/series\/([A-Za-z0-9]+)(?:\/([^/?#]*))?/);
      if (!m) return;

      const id = m[1];
      const slugTitle = (m[2] || '').replace(/-/g, ' ');
      const alt = clean($(el).find('img').first().attr('alt')).replace(/\s+cover$/i, '');
      const text = clean($(el).text());

      const entry = found.get(id) || { id, title: '', names: new Set() };
      if (alt) entry.names.add(alt);
      if (slugTitle) entry.names.add(slugTitle); // the URL slug never contains apostrophes
      if (text && text.length < 150) entry.names.add(text);
      entry.title = alt || entry.title || (text.length < 150 ? text : '') || slugTitle;
      found.set(id, entry);
    });

    return [...found.values()]
      .filter((i) => i.title)
      .slice(0, 24)
      .map((i) => ({ id: i.id, title: i.title, names: [...i.names], cover: wcCover(i.id) }));
  },

  async info(id) {
    const $ = await load(`${WEEBC}/series/${encodeURIComponent(id)}`, WEEBC + '/');
    const info = genericInfo($);

    const unique = (sel) => [...new Set($(sel).map((_, e) => clean($(e).text())).get().filter(Boolean))];

    info.genres = unique('a[href*="included_tag="]').slice(0, 12);
    info.author = unique('a[href*="author="]').join(', ');

    const isFiller = (t) => /online for free|read .{0,200} manga online|weeb ?central/i.test(t) && t.length < 200;
    const multiline = (t) =>
      String(t || '').replace(/\r/g, '').replace(/[ \t]+/g, ' ').replace(/ ?\n ?/g, '\n').replace(/\n{3,}/g, '\n\n').trim();

    let desc = '';

    $('strong, h2, h3, h4, span').each((_, e) => {
      if (desc || !/^description:?$/i.test(clean($(e).text()))) return;

      let p = $(e).nextAll('p, div').first();
      if (!p.length) p = $(e).parent().find('p').first();
      const t = multiline(p.text());
      if (t.length > 20 && !isFiller(t)) desc = t;
    });

    if (!desc) {
      let best = '';
      $('p, div').each((_, e) => {
        if ($(e).children('p, div').length) return;
        const t = multiline($(e).text());
        if (t.length > best.length && t.length > 80 && t.length < 2500 && !isFiller(t) && !/sign up|login|cookie/i.test(t)) {
          best = t;
        }
      });
      desc = best;
    }

    info.description = desc;

    const body = clean($('body').text());
    info.status = (body.match(/Status:?\s+(Ongoing|Complete|Hiatus|Canceled|Cancelled)/i) || [])[1];
    info.type = (body.match(/Type:?\s+(Manga|Manhwa|Manhua|OEL)/i) || [])[1];
    info.year = (body.match(/Released:?\s+(\d{4})/i) || [])[1];

    return info;
  },

  async chapters(id) {
    const $ = await wcHtml(`${WEEBC}/series/${encodeURIComponent(id)}/full-chapter-list`);
    const out = [];
    const seen = new Set();

    $('a[href*="/chapters/"]').each((_, el) => {
      const m = ($(el).attr('href') || '').match(/\/chapters\/([A-Za-z0-9]+)/);
      if (!m || seen.has(m[1])) return;
      seen.add(m[1]);

      const stripBadges = (t) =>
        clean(t)
          .replace(/\d{4}-\d{2}-\d{2}T[\d:.]+Z?/g, '')
          .replace(/\b(last read|new)\b/gi, '')
          .replace(/\s+/g, ' ')
          .trim();

      const spans = $(el)
        .find('span')
        .filter((_, s) => !$(s).find('span').length)
        .map((_, s) => stripBadges($(s).text()))
        .get()
        .filter(Boolean);

      const label =
        spans.find((t) => /^(chapter|ch\.?|episode|ep\.?|volume|vol\.?|extra|side|special|oneshot)/i.test(t)) ||
        spans.find((t) => t.length <= 60 && /\d/.test(t));

      const title = label || stripBadges($(el).text()).slice(0, 60) || 'Chapter';
      const num = parseFloat((title.match(/(\d+(?:\.\d+)?)/) || [])[1]);

      out.push({ id: m[1], title, num: Number.isFinite(num) ? num : null });
    });

    out.reverse();

    if (out.length && out.every((c) => c.num !== null)) out.sort((a, b) => a.num - b.num);

    return out.map(({ id, title }) => ({ id, title }));
  },

  async pages(chapterId) {
    const $ = await wcHtml(
      `${WEEBC}/chapters/${encodeURIComponent(chapterId)}/images?is_prev=False&current_page=1&reading_style=long_strip`,
      0
    );

    const pages = [];
    $('img').each((_, el) => {
      const src = $(el).attr('src') || $(el).attr('data-src');
      if (!src || !/^https?:\/\//i.test(src) || /\/static\/|broken|logo/i.test(src)) return;
      pages.push({ url: src, referer: WEEBC + '/' });
    });

    if (!pages.length) throw new Error('WeebCentral returned no images for this chapter');
    return proxied(pages);
  },
};

/* =========================================================
   MGEKO
========================================================= */

function mgekoParseHtml(html, add) {
  const $ = cheerio.load(html);

  $('a[href]').each((_, el) => {
    const link = $(el);
    const href = link.attr('href');
    if (!href) return;

    const img = link.find('img').first();
    const card = link.closest('li, article, div');

    const title =
      link.attr('title') ||
      link.find('.novel-title, .title, .name, h2, h3, h4').first().text() ||
      card.find('.novel-title, .title, .name, h2, h3, h4').first().text() ||
      img.attr('alt') ||
      link.text();

    add(href, title, imgSrc(img.length ? img : card.find('img').first(), MGEKO));
  });
}

function mgekoParseResults(body) {
  const found = new Map();
  const originHost = new URL(MGEKO).origin;

  const add = (href, title, imgUrl) => {
    let parsed;
    try {
      parsed = new URL(href, MGEKO);
    } catch {
      return;
    }
    if (parsed.origin !== originHost) return;

    const pathname = parsed.pathname.replace(/\/+$/, '');
    if (!/^\/manga\/[^/]+$/i.test(pathname)) return;

    title = clean(String(title || '').replace(/^NEW\s+/i, '').replace(/^\d(\.\d)?\s+/, ''));
    if (!title) {
      title = clean(decodeURIComponent(pathname.split('/').pop()).replace(/-/g, ' '));
    }
    if (!title || title.length > 180) return;

    const id = parsed.origin + pathname + '/';
    if (!found.has(id)) {
      found.set(id, { id, title, cover: imgUrl ? cover(imgUrl, MGEKO + '/') : null });
    }
  };

  const text = typeof body === 'string' ? body : JSON.stringify(body);
  const trimmed = text.trim();

  if (typeof body === 'object' || trimmed.startsWith('{') || trimmed.startsWith('[')) {
    let data = body;
    if (typeof body === 'string') {
      try {
        data = JSON.parse(trimmed);
      } catch {
        data = null;
      }
    }

    if (data) {
      const walk = (node) => {
        if (!node) return;
        if (Array.isArray(node)) return node.forEach(walk);
        if (typeof node !== 'object') return;

        for (const value of Object.values(node)) {
          if (typeof value === 'string' && /<a\s[^>]*href=/i.test(value)) {
            mgekoParseHtml(value, add);
          }
        }

        const link = node.url || node.link || node.href || node.path;
        const slug = node.slug || node.id_slug;
        const title = node.title || node.name || node.label;
        const img = node.cover || node.image || node.thumbnail || node.thumb || node.img;

        if (title && (link || slug)) {
          add(link || '/manga/' + slug + '/', title, typeof img === 'string' ? abs(MGEKO, img) : null);
        }
        Object.values(node).forEach(walk);
      };
      walk(data);
    }
    if (found.size) return [...found.values()];
  }

  mgekoParseHtml(text, add);
  return [...found.values()];
}

const mgeko = {
  lastAttempts: [],

  async search(query) {
    query = clean(query);
    if (!query) return [];

    if (/^https?:\/\/(www\.)?mgeko\.(cc|com)\//i.test(query)) {
      return [{ id: query.split('#')[0].split('?')[0], title: 'Open Mgeko series' }];
    }

    const q = encodeURIComponent(query);

    const attempts = [
      { name: 'search?search=', url: MGEKO + '/search/?search=' + q, json: false },
      { name: 'search?q=', url: MGEKO + '/search/?q=' + q, json: false },
      { name: 'browse-comics?search=', url: MGEKO + '/browse-comics/?search=' + q + '&page=1', json: false },
      { name: 'browse-comics/data', url: MGEKO + '/browse-comics/data/?search=' + q + '&page=1', json: true },
    ];

    mgeko.lastAttempts = [];

    for (const attempt of attempts) {
      const info = { name: attempt.name, url: attempt.url };
      mgeko.lastAttempts.push(info);

      try {
        const response = await client.get(attempt.url, {
          timeout: 20000,
          headers: {
            ...HEADERS,
            Referer: MGEKO + '/',
            ...(attempt.json
              ? { 'X-Requested-With': 'XMLHttpRequest', Accept: 'application/json, text/plain, */*' }
              : {}),
          },
          validateStatus: () => true,
        });

        info.status = response.status;
        const body = response.data;
        const sample = typeof body === 'string' ? body : JSON.stringify(body);
        info.length = sample.length;

        if (response.status >= 400) {
          info.note = /just a moment|cf-chl|cloudflare/i.test(sample)
            ? 'Blocked by Cloudflare challenge'
            : 'HTTP ' + response.status;
          continue;
        }

        const results = mgekoParseResults(body);
        info.results = results.length;
        console.log('[Mgeko]', attempt.name, '->', response.status, results.length, 'results');

        if (results.length) return results.slice(0, 24);
      } catch (err) {
        info.error = err.message;
        console.log('[Mgeko]', attempt.name, 'failed:', err.message);
      }
    }

    console.log('[Mgeko] No results from any attempt for:', query);
    return [];
  },

  async info(id) {
    const url = /^https?:\/\//i.test(id) ? id : abs(MGEKO, id);
    if (!url) throw new Error('Invalid Mgeko series URL');

    const $ = await load(url, MGEKO + '/');
    const meta = genericInfo($);

    meta.description = clean(
      $('meta[property="og:description"]').attr('content') ||
      $('.description, .summary, .synopsis').first().text()
    );

    const title = clean(
      $('meta[property="og:title"]').attr('content') ||
      $('.titles').first().text() ||
      $('h1').first().text()
    );

    if (title) {
      meta.title = title.replace(/\s*[-|].*$/, '');
    }

    const image = $('meta[property="og:image"]').attr('content');
    if (image) {
      meta.cover = cover(abs(MGEKO, image), MGEKO + '/');
    }

    return meta;
  },

  // The series page only lists the newest chapters ("Click Here to Load All Chapters" hides the rest),
  // so the full list at /manga/<slug>/all-chapters/ is read too and the two are merged.
  async chapters(id) {
    const url = /^https?:\/\//i.test(id) ? id : abs(MGEKO, id);
    if (!url) throw new Error('Invalid Mgeko series URL');

    const base = url.split('#')[0].split('?')[0].replace(/\/(all-chapters\/?)?$/, '') + '/';
    const pages = await Promise.all(
      [base + 'all-chapters/', base].map((u) => load(u, MGEKO + '/').catch((err) => {
        console.log('[Mgeko] chapter list failed:', u, err.message);
        return null;
      }))
    );
    if (!pages.some(Boolean)) throw new Error('Could not load Mgeko chapters');

    // "/reader/en/solo-leveling-chapter-10-5-eng-li/" -> 10.5 ; "274-eng-li" -> 274
    const numberOf = (href, text) => {
      const m =
        href.match(/chapter-(\d+)(?:[-.](\d+))?(?=[-/]|$)/i) ||
        text.match(/(?:chapter|ch\.?|episode|ep\.?)\s*(\d+)(?:[.-](\d+))?/i) ||
        text.match(/^(\d+)(?:[.-](\d+))?(?=\D|$)/);
      return m ? parseFloat(m[1] + (m[2] ? '.' + m[2] : '')) : NaN;
    };

    const found = new Map();

    pages.forEach(($) => {
      if (!$) return;
      $('a[href*="/reader/"], a[href*="/chapter/"]').each((_, el) => {
        const link = $(el);
        const href = abs(MGEKO, link.attr('href'));
        if (!href) return;
        const key = href.split('#')[0].split('?')[0];
        if (found.has(key)) return;

        // The list item also holds an "updated 1 year ago" line, so prefer the dedicated title element
        const label = clean(
          link.find('.chapter-title, .chapter-number, strong').first().text() || link.attr('title') || link.text()
        );
        const number = numberOf(key, label);
        if (!Number.isFinite(number) && (!label || label.length > 140)) return;

        found.set(key, {
          id: key,
          title: Number.isFinite(number) ? 'Chapter ' + number : label,
          number,
        });
      });
    });

    return [...found.values()]
      .sort((a, b) => (Number.isFinite(a.number) && Number.isFinite(b.number) ? a.number - b.number : 0))
      .map(({ id, title }) => ({ id, title }));
  },

  async pages(chapterId) {
    const url = /^https?:\/\//i.test(chapterId) ? chapterId : abs(MGEKO, chapterId);
    if (!url) throw new Error('Invalid Mgeko chapter URL');

    const $ = await load(url, MGEKO + '/');
    const pages = [];

    $(
      '#chapter-reader img, ' +
      'img[id^="image-"], ' +
      '.reader-content img, ' +
      '.reading-content img'
    ).each((_, el) => {
      const src = imgSrc($(el), MGEKO);
      if (!src || /logo|avatar|icon|banner/i.test(src)) return;

      if (!pages.some(page => page.url === src)) {
        pages.push({
          url: src,
          referer: MGEKO + '/',
        });
      }
    });

    if (!pages.length) {
      console.warn('[Mgeko] No chapter images found:', url);
    }

    return proxied(pages);
  },
};

/* =========================================================
   MANGABAKA (open metadata database: discovery, filters, details)
   No API key is needed. MangaBaka is a catalogue, not a reading site, so
   readable copies are found through the "Available on" matcher further down.
========================================================= */

const MANGABAKA_BASE = (process.env.MANGABAKA_BASE || 'https://api.mangabaka.org').replace(/\/$/, '');

const MB_RATINGS = ['safe', 'suggestive']; // explicit content is never requested
const MB_TYPES = ['manga', 'manhwa', 'manhua', 'novel', 'oel', 'other'];
const MB_STATUSES = ['releasing', 'completed', 'hiatus', 'upcoming', 'cancelled'];
const MB_SORTS = new Set([
  'relevance_desc', 'popularity_desc', 'popularity_asc', 'trending_7d', 'trending_30d', 'score_desc', 'score_asc',
  'latest', 'name_asc', 'name_desc', 'chapters_desc', 'chapters_asc', 'volumes_desc',
  'published_start_date_desc', 'published_start_date_asc', 'random',
]);

// Genres that only exist for explicit material are not offered in the picker
const MB_HIDDEN_GENRES = new Set(['adult', 'erotica', 'hentai', 'lolicon', 'shotacon', 'smut']);

const MB_FALLBACK_GENRES = [
  'action', 'adventure', 'avant_garde', 'award_winning', 'boys_love', 'comedy', 'doujinshi', 'drama', 'ecchi',
  'fantasy', 'gender_bender', 'girls_love', 'gourmet', 'harem', 'historical', 'horror', 'josei', 'mahou_shoujo',
  'martial_arts', 'mature', 'mecha', 'music', 'mystery', 'psychological', 'romance', 'school_life', 'sci-fi',
  'seinen', 'shoujo', 'shoujo_ai', 'shounen', 'shounen_ai', 'slice_of_life', 'sports', 'supernatural', 'suspense',
  'thriller', 'tragedy', 'yaoi', 'yuri',
].map((value) => ({ value, label: value.replace(/[_-]/g, ' ').replace(/\b\w/g, (c) => c.toUpperCase()) }));

const mbCache = new Map();
const mbInflight = new Map();

// GET <MANGABAKA_BASE><endpoint>?params -> the whole JSON body. Arrays become repeated params (genre=a&genre=b).
async function mbGet(endpoint, params = {}, ttl = 10 * 60 * 1000) {
  const url = new URL(MANGABAKA_BASE + endpoint);

  for (const [key, value] of Object.entries(params)) {
    if (value === undefined || value === null || value === '') continue;
    (Array.isArray(value) ? value : [value]).forEach((v) => url.searchParams.append(key, String(v)));
  }

  const key = url.href;
  const hit = mbCache.get(key);
  if (ttl && hit && Date.now() - hit.at < ttl) return hit.data;
  if (mbInflight.has(key)) return mbInflight.get(key);

  const promise = client
    .get(url.href, {
      timeout: 20000,
      headers: { Accept: 'application/json' },
      validateStatus: (s) => s >= 200 && s < 300,
    })
    .then((r) => {
      const body = r.data;
      if (!body || typeof body !== 'object') throw new Error('MangaBaka returned an unexpected response');
      if (ttl) {
        mbCache.set(key, { at: Date.now(), data: body });
        if (mbCache.size > 400) mbCache.delete(mbCache.keys().next().value);
      }
      return body;
    })
    .catch((err) => {
      const e = new Error(err.response?.data?.message || err.message || 'MangaBaka request failed');
      e.status = err.response?.status;
      throw e;
    })
    .finally(() => mbInflight.delete(key));

  mbInflight.set(key, promise);
  return promise;
}

/* ---------- Normalizers ---------- */

const mbPick = (...values) => values.find((v) => typeof v === 'string' && v) || null;

function mbTitle(item) {
  const t = Array.isArray(item?.titles) ? item.titles : [];
  const lang = (e) => String(e?.language || '').toLowerCase();
  const pick =
    item?.title ||
    t.find((e) => e?.is_primary && lang(e) === 'en')?.title ||
    t.find((e) => lang(e) === 'en')?.title ||
    item?.romanized_title ||
    t.find((e) => MB_ROMANIZED_SET.has(lang(e)))?.title ||
    t.find((e) => e?.is_primary)?.title ||
    item?.native_title ||
    t[0]?.title ||
    '';
  return clean(pick) || 'Unknown Title';
}

const MB_ROMANIZED_SET = new Set(['ja-ro', 'ko-ro', 'zh-ro', 'ja-latn', 'ko-latn', 'zh-latn']);

// v1 covers are { x250: { x1, x2 } }, v2 covers are { x250: 'url' }
function mbCoverUrl(item, size = 'card') {
  const c = item?.cover || {};
  const at = (k, d) => (typeof c[k] === 'string' ? (d === 'x2' ? c[k].replace('@1', '@2') : c[k]) : c[k]?.[d]);
  const raw = typeof c.raw === 'string' ? c.raw : c.raw?.url;
  return size === 'large'
    ? mbPick(at('x350', 'x2'), at('x350', 'x1'), at('x250', 'x2'), at('x250', 'x1'), raw)
    : mbPick(at('x250', 'x1'), at('x250', 'x2'), at('x150', 'x2'), at('x150', 'x1'), raw);
}

const mbYear = (item) =>
  item?.year || (item?.published?.start_date ? Number(String(item.published.start_date).slice(0, 4)) || null : null);

// Compact version used for cards and lists
function mbCard(item) {
  if (!item || item.id == null) return null;

  return {
    id: String(item.id),
    title: mbTitle(item),
   cover:cover(mbCoverUrl(item, 'card'), 'https://mangabaka.org/'),
    type: item.type || null,
    status: item.status || null,
    year: mbYear(item),
    rating: typeof item.rating === 'number' ? Math.round(item.rating * 10) / 10 : null,
    contentRating: item.content_rating || null,
    chapters: item.total_chapters || null,
    source: 'mangabaka',
  };
}

const mbCards = (data) => (Array.isArray(data) ? data : []).map(mbCard).filter(Boolean);

/* ---------- Browse / search ---------- */

const mbList = (v) =>
  (Array.isArray(v) ? v : [v])
    .flatMap((x) => String(x ?? '').split(','))
    .map((x) => x.trim().toLowerCase())
    .filter(Boolean);

const mbGenreOk = (g) => /^[a-z0-9_-]{2,30}$/.test(g) && !MB_HIDDEN_GENRES.has(g);

// Turns the page's filter choices into MangaBaka search parameters (everything is validated here)
function mbSearchParams(o = {}) {
  const p = { content_rating: MB_RATINGS };

  const q = clean(o.q);
  if (q) p.q = q.slice(0, 200);

  const type = String(o.type || 'comics').toLowerCase();
  if (type === 'comics') p.type_not = ['novel'];
  else if (MB_TYPES.includes(type)) p.type = [type];

  const status = String(o.status || '').toLowerCase();
  if (MB_STATUSES.includes(status)) p.status = [status];

  const genre = mbList(o.genre || []).filter(mbGenreOk);
  if (genre.length) p.genre = genre.slice(0, 12);

  const genreNot = mbList(o.genre_not || []).filter(mbGenreOk);
  if (genreNot.length) p.genre_not = genreNot.slice(0, 12);

  const tag = mbList(o.tag || []).filter((t) => /^\d{1,8}$/.test(t));
  if (tag.length) {
    p.tag = tag.slice(0, 8);
    p.tag_mode = String(o.tag_mode).toLowerCase() === 'or' ? 'or' : 'and';
  }

  const tagNot = mbList(o.tag_not || []).filter((t) => /^\d{1,8}$/.test(t));
  if (tagNot.length) p.tag_not = tagNot.slice(0, 8);
  if (tag.length > 1 || (tag.length && tagNot.length)) p.tag_mode = String(o.tag_mode).toLowerCase() === 'or' ? 'or' : 'and';

  const minRating = Number(o.rating_lower);
  if (Number.isFinite(minRating) && minRating > 0) p.rating_lower = Math.min(minRating, 100);

  const dateOk = (d) => /^\d{4}(-\d{2}(-\d{2})?)?$/.test(String(d || ''));
  if (dateOk(o.published_start_date_lower)) p.published_start_date_lower = String(o.published_start_date_lower);

  const wanted = String(o.sort_by || o.sort || '').toLowerCase();
  p.sort_by = MB_SORTS.has(wanted) ? wanted : q ? 'relevance_desc' : 'popularity_desc';

  const limit = Math.min(Math.max(parseInt(o.limit, 10) || 24, 1), 100);
  let page = Math.max(parseInt(o.page, 10) || 1, 1);
  page = Math.min(page, Math.floor(12000 / limit)); // the API only reaches 12,000 rows deep
  p.limit = limit;
  p.page = page;

  return p;
}

async function mbBrowse(options) {
  const params = mbSearchParams(options);
  const body = await mbGet('/v1/series/search', params, params.sort_by === 'random' ? 0 : 10 * 60 * 1000);
  const pg = body.pagination || {};

  return {
    items: mbCards(body.data),
    page: params.page,
    limit: params.limit,
    total: Number(pg.count) || 0,
    hasMore: !!pg.next,
    pages: Math.max(1, Math.min(Math.ceil((Number(pg.count) || 0) / params.limit), Math.floor(12000 / params.limit))),
  };
}

/* ---------- Genres ---------- */

async function mbGenres() {
  try {
    const body = await mbGet('/v1/genres', {}, 60 * 60 * 1000);
    const list = (Array.isArray(body.data) ? body.data : [])
      .filter((g) => g && g.value && !MB_HIDDEN_GENRES.has(g.value))
      .map((g) => ({ value: String(g.value), label: clean(g.label) || String(g.value) }));
    if (list.length) return list;
  } catch (err) {
    console.error('[MangaBaka Genres]', err.message);
  }
  return MB_FALLBACK_GENRES;
}

/* ---------- Series details ---------- */

// The series as MangaBaka returns it. Merged duplicates are followed to the surviving series.
async function mbSeriesRaw(id, depth = 0) {
  if (!/^\d{1,9}$/.test(String(id))) throw new Error('Invalid MangaBaka series ID');

  const body = await mbGet('/v1/series/' + id, {}, 30 * 60 * 1000);
  const item = body.data;
  if (!item || item.id == null) throw new Error('MangaBaka series not found');

  if (item.state === 'merged' && item.merged_with && depth < 3 && String(item.merged_with) !== String(id)) {
    return mbSeriesRaw(item.merged_with, depth + 1);
  }
  return item;
}

const MB_ROMANIZED = new Set(['ja-ro', 'ko-ro', 'zh-ro', 'ru-ro', 'ja-latn', 'ko-latn', 'zh-latn', 'yue-latn']);

// Every title worth searching with, best first (official English, romanized, then the rest)
function mbTitleCandidates(item) {
  const entries = Array.isArray(item?.titles) ? item.titles : [];
  const lang = (e) => String(e?.language || '').toLowerCase();

  const ordered = [
    item?.title,
    ...entries.filter((e) => e.is_primary).map((e) => e.title),
    ...entries.filter((e) => lang(e) === 'en').map((e) => e.title),
    item?.romanized_title,
    ...entries.filter((e) => MB_ROMANIZED.has(lang(e))).map((e) => e.title),
    ...entries.map((e) => e.title),
  ];

  const seen = new Set();
  const out = [];
  for (const t of ordered) {
    const c = clean(t);
    const n = norm(c);
    if (n.length >= 2 && !seen.has(n)) {
      seen.add(n);
      out.push(c);
    }
  }
  return out;
}

// Direct reading-site links MangaBaka knows about (an exact id beats any title search)
function mbLinkIds(item) {
  const urls = [
    ...(Array.isArray(item?.links_v2) ? item.links_v2 : []).map((l) => l?.url),
    ...(Array.isArray(item?.links) ? item.links : []).map((l) => (typeof l === 'string' ? l : l?.url)),
  ].filter((u) => typeof u === 'string');

  const md = urls
    .map((u) => u.match(/mangadex\.org\/title\/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})/i))
    .find(Boolean);

  return {
    mangadex: md ? md[1].toLowerCase() : null,
    webtoons: urls.find((u) => /^https?:\/\/(www\.)?webtoons\.com\/en\//i.test(u)) || null,
    anilist: item?.source?.anilist?.id || null,
  };
}

const MB_WEIGHT_ORDER = { core: 0, defining: 1, recurrent: 2, incidental: 3, unweighted: 4 };

function mbDetail(item) {
  const tagsAll = Array.isArray(item.tags_v2) ? item.tags_v2 : [];
  const usable = tagsAll.filter(
    (t) =>
      t && t.name && !t.is_spoiler && !t.is_explicit && !['erotica', 'pornographic'].includes(t.content_rating)
  );

  const genres = usable.filter((t) => t.is_genre).map((t) => ({ id: t.id, name: t.name }));
  const tags = usable
    .filter((t) => !t.is_genre)
    .sort((a, b) => (MB_WEIGHT_ORDER[a.weight] ?? 9) - (MB_WEIGHT_ORDER[b.weight] ?? 9))
    .slice(0, 18)
    .map((t) => ({ id: t.id, name: t.name }));

  const ids = {
    anilist: item.source?.anilist?.id || null,
    myanimelist: item.source?.my_anime_list?.id || null,
    mangaupdates: item.source?.manga_updates?.id || null,
    kitsu: item.source?.kitsu?.id || null,
  };

  // Outbound links people can open (the API already hides dead/blocked ones; piracy-typed are dropped too)
  const links = (Array.isArray(item.links_v2) ? item.links_v2 : [])
    .filter((l) => l && /^https:\/\//i.test(l.url || '') && l.type !== 'piracy')
    .slice(0, 12)
    .map((l) => ({ name: clean(l.name_display || l.name), url: l.url, type: l.type }));

  const trackers = [
    ids.anilist && { name: 'AniList', url: 'https://anilist.co/manga/' + ids.anilist, type: 'info' },
    ids.myanimelist && { name: 'MyAnimeList', url: 'https://myanimelist.net/manga/' + ids.myanimelist, type: 'info' },
  ].filter(Boolean);

    return {
      ...mbCard(item),
      coverLarge: cover(mbCoverUrl(item, 'large'), 'https://mangabaka.org/'),
      description: cleanDescription(item.description || '', 3000),
    originalLanguage: item.original_language || null,
    authors: [...new Set((item.authors || []).map(clean).filter(Boolean))],
    artists: [...new Set((item.artists || []).map(clean).filter(Boolean))],
    volumes: item.final_volume || null,
    isLicensed: !!item.is_licensed,
    hasAnime: !!item.has_anime,
    publishers: [...new Set((item.publishers || []).map((p) => clean(p?.name)).filter(Boolean))].slice(0, 6),
    titles: mbTitleCandidates(item).slice(0, 14),
    genres,
    tags,
    links: [...trackers, ...links],
    canonicalUrl: item.canonical_url || null,
    published: item.published?.start_date || null,
  };
}

/* ---------- Home sections ---------- */

const mbYearsAgo = (n) => {
  const d = new Date();
  d.setFullYear(d.getFullYear() - n);
  return d.toISOString().slice(0, 10);
};

// Modelled on mangabaka.org's charts (/popular, trending ...) plus per-format rows.
//  filter:   what "See all" opens (a paged chart). Discover feeds have no full list, so no "See all".
//  feature:  the big first block (posters on the left, a ranked list on the right)
const MB_HOME = [
  { key: 'trending', title: 'Trending', feature: true, ranked: true, filter: () => ({ type: 'comics', sort: 'trending_7d' }) },
  { key: 'popular', title: 'Most Popular', ranked: true, filter: () => ({ type: 'comics', sort: 'popularity_desc' }) },
  { key: 'month', title: 'Trending This Month', ranked: true, filter: () => ({ type: 'comics', sort: 'trending_30d' }) },
  { key: 'manhwa', title: 'Trending Manhwa', filter: () => ({ type: 'manhwa', sort: 'trending_7d' }) },
  { key: 'manga', title: 'Trending Manga', filter: () => ({ type: 'manga', sort: 'trending_7d' }) },
  { key: 'manhua', title: 'Trending Manhua', filter: () => ({ type: 'manhua', sort: 'trending_7d' }) },
  { key: 'rising', title: 'Rising in Libraries', discover: 'rising' },
  { key: 'acclaimed', title: 'Acclaimed Favorites', filter: () => ({ type: 'comics', sort: 'popularity_desc', score: '85' }) },
  { key: 'new', title: 'New This Year', filter: () => ({ type: 'comics', sort: 'popularity_desc', since: mbYearsAgo(1) }) },
  { key: 'updated', title: 'Recently Updated', filter: () => ({ type: 'comics', status: 'releasing', sort: 'latest' }) },
  { key: 'gems', title: 'Hidden Gems', discover: 'hidden-gems' },
  { key: 'completed', title: 'Completed Series', filter: () => ({ type: 'comics', status: 'completed', sort: 'popularity_desc' }) },
];

// The page's filter names -> the search parameters mbBrowse understands
const mbFilterParams = (f) => ({
  type: f.type,
  status: f.status,
  sort_by: f.sort,
  rating_lower: f.score,
  published_start_date_lower: f.since,
});

async function mbSection(section, filter) {
  if (section.discover) {
    const body = await mbGet('/v2/series/discover/' + section.discover, { limit: 20, content_rating: MB_RATINGS }, 60 * 60 * 1000);
    return mbCards(body.data);
  }
  return (await mbBrowse({ ...mbFilterParams(filter), limit: 20 })).items;
}

let mbHomeCache = { at: 0, data: null };

async function mbHome() {
  if (mbHomeCache.data && Date.now() - mbHomeCache.at < 10 * 60 * 1000) return mbHomeCache.data;

  const filters = MB_HOME.map((s) => (s.filter ? s.filter() : null));

  const results = await pmap(MB_HOME, 3, async (section, i) => {
    try {
      return await mbSection(section, filters[i]);
    } catch (err) {
      console.error(`[MangaBaka Home] ${section.title}:`, err.message);
      return [];
    }
  });

  const sections = MB_HOME.map((s, i) => ({
    key: s.key,
    title: s.title,
    ranked: !!s.ranked,
    feature: !!s.feature,
    filter: filters[i],
    items: results[i] || [],
  })).filter((s) => s.items.length);

  if (sections.length) mbHomeCache = { at: Date.now(), data: sections };
  return sections;
}

/* ---------- Routes ---------- */

const mbFail = (res, label, err) => {
  console.error(`[MangaBaka ${label}]`, err.status || '', err.message);
  res.status(502).json({ error: 'MangaBaka request failed', details: err.message });
};

app.get('/api/mangabaka/genres', async (req, res) => {
  res.set('Cache-Control', 'public, max-age=300');
  res.json(await mbGenres());
});

// Tag browser. ?q=word searches every tag (up to 60 matches); ?parent=ID lists a category's sub-tags;
// no parameters lists the top-level categories. Spoiler and explicit tags are never returned.
const mbTagOk = (t) =>
  t && t.id && t.name && !t.merged_with && !t.is_spoiler && !t.is_explicit &&
  !['erotica', 'pornographic'].includes(t.content_rating);

app.get('/api/mangabaka/tags', async (req, res) => {
  const q = clean(req.query.q).slice(0, 100);
  const parent = /^\d{1,8}$/.test(String(req.query.parent || '')) ? Number(req.query.parent) : null;
  const params = { content_rating: MB_RATINGS };

  if (q) {
    params.q = q;
    params.limit = 60;
  } else if (parent) {
    params.parent = parent;
    params.depth = 2; // the category itself plus its direct children
    params.limit = 1000;
  } else {
    params.depth = 1; // top-level categories
    params.limit = 500;
  }

  try {
    const body = await mbGet('/v1/tags', params, 30 * 60 * 1000);
    let list = (Array.isArray(body.data) ? body.data : []).filter(mbTagOk);

    if (parent && !q) list = list.filter((t) => Number(t.parent_id) === parent);

    // Which tags have sub-tags, so the page can offer to open them
    const parents = new Set();
    if (!q) {
      try {
        const deeper = await mbGet('/v1/tags', { ...params, depth: (params.depth || 1) + 1, limit: 5000 }, 30 * 60 * 1000);
        (deeper.data || []).forEach((t) => t?.parent_id && parents.add(Number(t.parent_id)));
      } catch {}
    }

    list = list.map((t) => ({
      id: t.id,
      name: t.name,
      path: t.name_path || t.name,
      count: Number(t.series_count) || 0,
      genre: !!t.is_genre,
      parent: t.parent_id || null,
      hasChildren: q ? undefined : parents.has(Number(t.id)),
    }));
    if (!q) list.sort((a, b) => b.count - a.count);

    res.set('Cache-Control', 'public, max-age=300');
    res.json(list);
  } catch (err) {
    mbFail(res, 'Tags', err);
  }
});

app.get('/api/mangabaka/home', async (req, res) => {
  try {
    const sections = await mbHome();
    res.set('Cache-Control', 'public, max-age=120');
    res.json(sections);
  } catch (err) {
    mbFail(res, 'Home', err);
  }
});

app.get('/api/mangabaka/browse', async (req, res) => {
  try {
    const result = await mbBrowse(req.query);
    res.set('Cache-Control', 'public, max-age=60');
    res.json(result);
  } catch (err) {
    mbFail(res, 'Browse', err);
  }
});

app.get('/api/mangabaka/series/:id', async (req, res) => {
  try {
    const item = await mbSeriesRaw(req.params.id);
    const detail = mbDetail(item);

    // Similar series are a bonus: a failure here must not break the page
    let similar = [];
    try {
      const body = await mbGet(`/v1/series/${item.id}/similar`, { limit: 12, content_rating: MB_RATINGS }, 60 * 60 * 1000);
      similar = mbCards(body.data).filter((s) => s.id !== detail.id);
    } catch (err) {
      console.log('[MangaBaka Similar]', err.message);
    }

    res.set('Cache-Control', 'public, max-age=120');
    res.json({ ...detail, similar });
  } catch (err) {
    if (/Invalid|not found/i.test(err.message) || err.status === 404) {
      return res.status(404).json({ error: err.message });
    }
    mbFail(res, 'Series', err);
  }
});

// Debug: /api/mangabaka-test  ->  checks each endpoint the page uses
app.get('/api/mangabaka-test', async (req, res) => {
  const checks = {};
  const run = async (name, fn) => {
    const started = Date.now();
    try {
      checks[name] = { ok: true, ms: Date.now() - started, ...(await fn()) };
    } catch (err) {
      checks[name] = { ok: false, ms: Date.now() - started, error: err.message, status: err.status };
    }
  };

  await run('genres', async () => ({ count: (await mbGenres()).length }));
  await run('browse', async () => {
    const r = await mbBrowse({ q: clean(req.query.title) || 'solo', limit: 5 });
    return { total: r.total, first: r.items[0] || null };
  });
  await run('trending', async () => {
    const r = await mbBrowse({ type: 'comics', sort_by: 'trending_7d', limit: 5 });
    return { count: r.items.length, first: r.items[0]?.title || null };
  });
  if (checks.browse.ok && checks.browse.first) {
    await run('detail', async () => {
      const raw = await mbSeriesRaw(checks.browse.first.id);
      const d = mbDetail(raw);
      return {
        title: d.title,
        genres: d.genres.length,
        tags: d.tags.length,
        titles: d.titles.length,
        links: d.links.length,
        linkIds: mbLinkIds(raw),
      };
    });
  }

  res.json({ ok: Object.values(checks).every((c) => c.ok), base: MANGABAKA_BASE, checks });
});

/* ---------- Source adapter (so /api/search?source=mangabaka and friends keep working) ---------- */

const mangabaka = {
  async search(query) {
    const r = await mbBrowse({ q: query, type: 'any', limit: 24 });
    return r.items.map((i) => ({ id: i.id, title: i.title, cover: i.cover }));
  },

  async info(id) {
    const d = mbDetail(await mbSeriesRaw(id));
    return {
      description: d.description,
      genres: d.genres.map((g) => g.name),
      author: d.authors.join(', '),
      artist: d.artists.join(', '),
      status: d.status,
      type: d.type,
      year: d.year,
    };
  },

  // A metadata catalogue: nothing to read here
  async chapters() {
    return [];
  },
  async pages() {
    return [];
  },
};

/* =========================================================
   SOURCE REGISTRY
========================================================= */

const SOURCES = {
  webtoons,
  asurascans: asura,
  mangadex,
  mgeko,
  weebcentral,
  mangabaka,
};

/* =========================================================
   HOME
========================================================= */

const mdSafe = (extra) =>
  mangadex.list({
    'contentRating[]': ['safe'],
    hasAvailableChapters: 'true',
    ...extra,
  });

const HOME = [
  { title: 'Top 10 Most Popular', source: 'mangadex', ranked: true,
    load: () => mdSafe({ 'order[followedCount]': 'desc', limit: 10 }).catch(() => []) },
  { title: 'Recently Updated', source: 'mangadex',
    load: () => mdSafe({ 'order[latestUploadedChapter]': 'desc', limit: 20 }).catch(() => []) },
  { title: 'Top Rated', source: 'mangadex', ranked: true,
    load: () => mdSafe({ 'order[rating]': 'desc', limit: 15 }).catch(() => []) },
  { title: 'Popular Manhwa', source: 'mangadex',
    load: () => mdSafe({ 'originalLanguage[]': ['ko'], 'order[followedCount]': 'desc', limit: 20 }).catch(() => []) },
  { title: 'Popular Manga', source: 'mangadex',
    load: () => mdSafe({ 'originalLanguage[]': ['ja'], 'order[followedCount]': 'desc', limit: 20 }).catch(() => []) },
  { title: 'Popular Manhua', source: 'mangadex',
    load: () => mdSafe({ 'originalLanguage[]': ['zh'], 'order[followedCount]': 'desc', limit: 20 }).catch(() => []) },
  { title: 'Newly Added', source: 'mangadex',
    load: () => mdSafe({ 'order[createdAt]': 'desc', limit: 20 }).catch(() => []) },
  { title: 'Trending on Asura Scans', source: 'asurascans', ranked: true,
    load: () => asura.search('').catch(() => []) },
  { title: 'Trending on Webtoons', source: 'webtoons', ranked: true,
    load: () => webtoons.trending().catch(() => []) },
];

let homeCache = { at: 0, data: null };

app.get('/api/home', async (req, res) => {
  try {
    if (homeCache.data && Date.now() - homeCache.at < 10 * 60 * 1000) {
      return res.json(homeCache.data);
    }

    const settled = await pmap(HOME, 3, async (section) => {
      try {
        return { status: 'fulfilled', value: await section.load() };
      } catch (reason) {
        return { status: 'rejected', reason };
      }
    });

    const sections = HOME.map((section, index) => {
      const result = settled[index];

      if (result.status === 'rejected') {
        console.error(`[Home Error] ${section.title}:`, result.reason?.message || result.reason);
      }

      return {
        title: section.title,
        source: section.source,
        ranked: !!section.ranked,
        items:
          result.status === 'fulfilled' ? (Array.isArray(result.value) ? result.value : []) : [],
      };
    }).filter((section) => section.items.length);

    if (sections.length) {
      homeCache = { at: Date.now(), data: sections };
    }

    return res.json(sections);
  } catch (err) {
    console.error('[Home Fatal]', err);

    return res.status(500).json({
      error: 'Home request failed',
      details: process.env.NODE_ENV === 'development' ? err.message : undefined,
    });
  }
});

function cleanDescription(raw, max = 1800) {
  let t = String(raw || '').replace(/<br\s*\/?>/gi, '\n');
  t = cheerio.load('<div>' + t + '</div>').text();
  t = t
    .replace(/\[([^\]]+)\]\([^)]*\)/g, '$1')
    .replace(/[*_]{2,3}/g, '')
    .replace(/\r/g, '')
    .replace(/[ \t]+\n/g, '\n')
    .replace(/\n{3,}/g, '\n\n')
    .replace(/\s*(Show more|Read more|See more)\s*$/i, '')
    .trim();
  if (t.length > max) {
    t = t.slice(0, max);
    t = t.slice(0, Math.max(t.lastIndexOf(' '), Math.floor(max * 0.8))).trim() + '…';
  }
  return t;
}

/* =========================================================
   EXPLICIT API ROUTES
========================================================= */

function sourceRoute(action, parameter) {
  app.get(`/api/${action}`, async (req, res) => {
    const sourceName = clean(req.query.source);
    const value = req.query[parameter];

    if (!sourceName) {
      return res.status(400).json({
        error: 'source is required',
        availableSources: Object.keys(SOURCES),
      });
    }

    const source = SOURCES[sourceName];

    if (!source) {
      return res.status(400).json({
        error: 'Unknown source',
        source: sourceName,
        availableSources: Object.keys(SOURCES),
      });
    }

    if (!value) {
      return res.status(400).json({ error: `${parameter} is required` });
    }

    if (typeof source[action] !== 'function') {
      return res.status(404).json({
        error: `Action "${action}" is not available for source "${sourceName}"`,
      });
    }

    try {
      const result = await source[action](value);

      if (action === 'info' && result) {
        result.description = cleanDescription(result.description);

        const title = clean(req.query.title);
        if (!result.description && title && sourceName !== 'mangadex') {
          try {
            const found = await mangadex.list({ title, limit: 1, 'order[relevance]': 'desc' });
            if (found[0]) {
              result.description = cleanDescription((await mangadex.info(found[0].id)).description);
              if (result.description) result.descriptionFrom = 'MangaDex';
            }
          } catch {}
        }
      }

      return res.json(result);
    } catch (err) {
      console.error(`[API Error] ${action}/${sourceName}`, err);

      return res.status(502).json({
        error: 'Source request failed',
        source: sourceName,
        action,
        details: err.message,
      });
    }
  });
}

sourceRoute('search', 'title');
sourceRoute('chapters', 'id');
sourceRoute('info', 'id');
sourceRoute('pages', 'chapterId');

/* =========================================================
   OTHER SOURCES FOR A TITLE ("Available on")
========================================================= */

const SOURCE_LABELS = {
  mangadex: 'MangaDex',
  asurascans: 'Asura Scans',
  webtoons: 'Webtoons',
  weebcentral: 'WeebCentral',
  mgeko: 'Mgeko',
};
const altCache = new Map();
const LANG_PRIORITY = ['en', 'ja-ro', 'ko-ro', 'zh-ro', 'ja', 'ko', 'zh'];

function bestMatch(items, titles) {
  const ts = (Array.isArray(titles) ? titles : [titles]).map(norm).filter((t) => t.length >= 2);
  if (!ts.length) return null;

  const namesOf = (i) => [i.title, ...(i.names || [])].map(norm).filter(Boolean);

  const exact = items.find((i) => namesOf(i).some((n) => ts.includes(n)));
  if (exact) return exact;

  return (
    items.find((i) =>
      namesOf(i).some((n) =>
        ts.some((t) => {
          const short = Math.min(n.length, t.length);
          const long = Math.max(n.length, t.length);
          return short >= 4 && short / long > 0.6 && (n.startsWith(t) || t.startsWith(n));
        })
      )
    ) || null
  );
}

async function anilistLookup(vars) {
  const r = await client.post(
    'https://graphql.anilist.co',
    {
      query: `query ($id: Int, $search: String) {
        Media(id: $id, search: $search, type: MANGA) {
          id
          title { romaji english }
          synonyms
          externalLinks { site url }
        }
      }`,
      variables: vars,
    },
    { timeout: 8000, headers: { 'Content-Type': 'application/json', Accept: 'application/json' } }
  );
  return r.data?.data?.Media || null;
}

const isWebtoonsUrl = (u) => typeof u === 'string' && /^https?:\/\/(www\.)?webtoons\.com\/en\//i.test(u);

// Collects every title a series is known by, plus exact ids/links where they are known.
// A MangaBaka series already carries all of that, so it is used first when it is the starting point.
async function seriesInfo(title, source, id) {
  const list = [];
  const seen = new Set();
  const add = (t) => {
    const c = clean(t);
    const n = norm(c);
    if (n.length >= 2 && !seen.has(n)) {
      seen.add(n);
      list.push(c);
    }
  };

  let webtoonsUrl = null;
  const considerLink = (u) => {
    if (!webtoonsUrl && isWebtoonsUrl(u)) webtoonsUrl = u;
  };

  let knownMangadex = null; // an exact MangaDex id (from MangaBaka's links or the MangaDex match)
  let knownAnilist = null;

  add(title);
  add(String(title).replace(/\s*\([^)]*\)/g, ''));
  for (const m of String(title).matchAll(/\(([^)]+)\)/g)) add(m[1]);

  if (source === 'mangabaka') {
    try {
      const item = await mbSeriesRaw(id);
      mbTitleCandidates(item).forEach(add);
      const ids = mbLinkIds(item);
      knownMangadex = ids.mangadex;
      knownAnilist = ids.anilist;
      considerLink(ids.webtoons);
    } catch (err) {
      console.log('[Alt] MangaBaka lookup failed:', err.message);
    }
  }

  const fromMangaDex = async () => {
    let mdId = source === 'mangadex' ? id : knownMangadex;

    if (!mdId) {
      const found = await mangadex.list({ title, limit: 5, 'order[relevance]': 'desc' });
      mdId = bestMatch(found, list.length ? list : [title])?.id;
    }
    if (!mdId) return null;
    knownMangadex = mdId;

    const r = await client.get('https://api.mangadex.org/manga/' + encodeURIComponent(mdId), { timeout: 8000 });
    const a = r.data.data.attributes;
    const alts = (a.altTitles || []).flatMap((o) => Object.entries(o));

    add(a.title?.en);
    for (const lang of LANG_PRIORITY) alts.filter(([l]) => l === lang).forEach(([, t]) => add(t));
    alts.forEach(([, t]) => add(t));
    Object.values(a.title || {}).forEach(add);

    considerLink(a.links?.engtl);
    return a.links?.al || null;
  };

  const fromAniList = async (alId) => {
    const media = await anilistLookup(alId ? { id: Number(alId) } : { search: list[0] || title });
    if (!media) return;

    const same =
      alId ||
      bestMatch(
        [{ title: media.title.english || media.title.romaji || '', names: [media.title.romaji, ...(media.synonyms || [])] }],
        list
      );
    if (!same) return;

    add(media.title.english);
    add(media.title.romaji);
    (media.synonyms || []).forEach(add);
    (media.externalLinks || []).forEach((l) => considerLink(l.url));
  };

  if (source === 'mangadex') {
    const alId = await fromMangaDex().catch(() => null);
    await fromAniList(alId).catch(() => {});
  } else {
    await Promise.allSettled([fromMangaDex(), fromAniList(knownAnilist)]);
  }

  return { candidates: list, webtoonsUrl, mangadexId: knownMangadex };
}

async function webtoonsEntry(url, fallbackTitle) {
  const $ = await load(url, WT + '/', WT_COOKIE);
  const img = $('meta[property="og:image"]').attr('content');
  const found = clean($('meta[property="og:title"]').attr('content')) || fallbackTitle;

  return {
    source: 'webtoons',
    label: SOURCE_LABELS.webtoons,
    id: abs(WT, url),
    title: found,
    cover: img ? cover(img, WT + '/') : null,
  };
}

// A MangaDex series looked up by its exact id
async function mangadexEntry(mdId) {
  const found = await mangadex.list({ 'ids[]': [mdId], limit: 1 });
  const m = found[0];
  return m ? { source: 'mangadex', label: SOURCE_LABELS.mangadex, id: m.id, title: m.title, cover: m.cover || null } : null;
}

const searchCache = new Map();
function cachedSearch(name, q) {
  const key = name + '|' + norm(q);
  const hit = searchCache.get(key);
  if (hit && Date.now() - hit.at < hit.ttl) return hit.promise;

  const entry = { at: Date.now(), ttl: 10 * 60 * 1000, promise: null };
  entry.promise = Promise.resolve()
    .then(() => SOURCES[name].search(q, { covers: false }))
    .then((items) => {
      items = items || [];
      if (!items.length) entry.ttl = 2 * 60 * 1000;
      return items;
    })
    .catch((err) => {
      if (searchCache.get(key) === entry) searchCache.delete(key);
      throw err;
    });

  searchCache.set(key, entry);
  if (searchCache.size > 400) searchCache.delete(searchCache.keys().next().value);
  return entry.promise;
}

function findInSource(name, queries, candidates) {
  return new Promise((resolve) => {
    let left = queries.length;
    if (!left) return resolve(null);

    queries.forEach((q) => {
      cachedSearch(name, q)
        .then(async (items) => {
          const m = bestMatch(items || [], candidates);
          if (m && !m.cover && SOURCES[name].coverOf) {
            const c = await SOURCES[name].coverOf(m.id).catch(() => null);
            if (c) return { ...m, cover: c };
          }
          return m;
        })
        .catch(() => null)
        .then((m) => {
          if (m) {
            resolve({ source: name, label: SOURCE_LABELS[name], id: m.id, title: m.title, cover: m.cover || null });
          } else if (--left === 0) {
            resolve(null);
          }
        });
    });
  });
}

const withTimeout = (promise, ms) =>
  Promise.race([promise, new Promise((_, reject) => setTimeout(() => reject(new Error('timeout')), ms))]);

// Titles collide between series, so a MangaBaka lookup is keyed by its id as well
const altKey = (title, source, id) => norm(title) + '|' + source + (source === 'mangabaka' ? ':' + id : '');

const infoCache = new Map();
function cachedSeriesInfo(title, source, id) {
  const key = altKey(title, source, id);
  const hit = infoCache.get(key);
  if (hit && Date.now() - hit.at < 30 * 60 * 1000) return hit.promise;

  const promise = seriesInfo(title, source, id).catch(() => ({ candidates: [title], webtoonsUrl: null, mangadexId: null }));
  infoCache.set(key, { at: Date.now(), promise });
  if (infoCache.size > 300) infoCache.delete(infoCache.keys().next().value);
  return promise;
}

async function findAlt(name, title, source, id) {
  const key = `${altKey(title, source, id)}|${name}`;
  const hit = altCache.get(key);
  if (hit && Date.now() - hit.at < (hit.data ? 30 : 5) * 60 * 1000) return hit.data;

  const info = cachedSeriesInfo(title, source, id);
  let result = null;
  let settled = false;

  // From MangaBaka the exact MangaDex id is usually known, so a loose title search is skipped for MangaDex
  const quick =
    source === 'mangabaka' && name === 'mangadex'
      ? Promise.resolve(null)
      : withTimeout(findInSource(name, [title], [title]), 8000).catch(() => null);

  const viaInfo = info
    .then(async ({ candidates, webtoonsUrl, mangadexId }) => {
      if (settled) return null;

      if (name === 'mangadex' && mangadexId && source !== 'mangadex') {
        const entry = await mangadexEntry(mangadexId).catch(() => null);
        if (entry) return entry;
      }
      if (settled) return null;

      if (name === 'webtoons' && webtoonsUrl) {
        const entry = await webtoonsEntry(webtoonsUrl, candidates[0] || title).catch(() => null);
        if (entry) return entry;
      }
      if (settled) return null;

      return withTimeout(findInSource(name, candidates.slice(0, 3), candidates), 12000).catch(() => null);
    })
    .catch(() => null);

  try {
    result = await new Promise((resolve) => {
      let left = 2;
      const done = (v) => {
        if (v) resolve(v);
        else if (--left === 0) resolve(null);
      };
      quick.then(done, () => done(null));
      viaInfo.then(done, () => done(null));
    });
  } catch {}
  settled = true;

  altCache.set(key, { at: Date.now(), data: result || null });
  if (altCache.size > 600) altCache.delete(altCache.keys().next().value);

  return result || null;
}

// One source at a time: the page fills its "Available on" chips as each answer arrives
app.get('/api/alt-source', async (req, res) => {
  const name = clean(req.query.name);
  const title = clean(req.query.title);
  const source = clean(req.query.source);
  const id = clean(req.query.id);

  if (!title || !SOURCE_LABELS[name] || name === source) {
    return res.status(400).json({ error: 'bad request' });
  }

  res.json(await findAlt(name, title, source, id));
});

app.get('/api/alt-sources', async (req, res) => {
  const title = clean(req.query.title);
  const source = clean(req.query.source);
  const id = clean(req.query.id);

  if (!title) return res.json([]);

  const names = Object.keys(SOURCE_LABELS).filter((n) => n !== source);
  const found = await Promise.all(names.map((n) => findAlt(n, title, source, id).catch(() => null)));

  res.json(found.filter(Boolean));
});

app.get('/api/alt-debug', async (req, res) => {
  const title = clean(req.query.title);
  if (!title) return res.status(400).json({ error: 'title is required' });

  const info = await seriesInfo(title, clean(req.query.source), clean(req.query.id));
  const candidates = info.candidates;
  const sources = {};

  for (const name of Object.keys(SOURCE_LABELS)) {
    const query = candidates[0] || title;
    try {
      const items = await SOURCES[name].search(query);
      sources[name] = {
        query,
        count: items.length,
        results: items.slice(0, 8).map((i) => i.title),
        match: bestMatch(items, candidates)?.title || null,
      };
    } catch (err) {
      sources[name] = { query, error: err.message };
    }
  }

  res.json({ candidates: candidates.slice(0, 15), webtoonsUrl: info.webtoonsUrl, mangadexId: info.mangadexId, sources });
});

/* =========================================================
   HEALTH / DEBUG
========================================================= */

app.get('/api/health', async (req, res) => {
  let db;

  try {
    if (await ensureDb()) {
      const r = await pool.query('SELECT COUNT(*)::int AS n FROM accounts');
      db = { ready: true, accounts: r.rows[0].n };
    } else {
      db = { ready: false, hint: 'See the server log for "[Database Init Error]"' };
    }
  } catch (err) {
    console.error('[Health] database check failed:', err.message);
    db = { ready: false, hint: 'Database query failed - see the server log' };
  }

  res.json({
    ok: true,
    server: 'AnimaVerse',
    db,
    sources: Object.keys(SOURCES),
    routes: [
      '/api/home',
      '/api/search',
      '/api/info',
      '/api/chapters',
      '/api/pages',
      '/api/alt-source',
      '/api/alt-sources',
      '/api/mangabaka/home',
      '/api/mangabaka/browse',
      '/api/mangabaka/genres',
      '/api/mangabaka/tags',
      '/api/mangabaka/series/:id',
      '/api/proxy-image',
      '/api/account/create',
      '/api/account/login',
      '/api/account/data',
      '/api/health',
    ],
  });
});

app.get('/api/webtoons-test', async (req, res) => {
  try {
    const results = await webtoons.trending();
    res.json({ ok: true, count: results.length, results });
  } catch (err) {
    console.error('[Webtoons Test]', err);
    res.status(502).json({ ok: false, error: err.message });
  }
});

app.get('/api/mgeko-test', async (req, res) => {
  const title = clean(req.query.title);
  if (!title) return res.status(400).json({ error: 'title is required' });

  try {
    const results = await mgeko.search(title);
    res.json({ ok: results.length > 0, count: results.length, results, attempts: mgeko.lastAttempts });
  } catch (err) {
    console.error('[Mgeko Test]', err);
    res.status(502).json({ ok: false, error: err.message, attempts: mgeko.lastAttempts });
  }
});

app.get('/api/weebcentral-test', async (req, res) => {
  const title = clean(req.query.title) || 'solo';
  const steps = { base: WEEBC };

  try {
    const results = await weebcentral.search(title);
    steps.search = { count: results.length, first: results[0] || null };
    if (!results.length) return res.json({ ok: false, steps, hint: 'Search returned nothing: the site markup or search URL changed.' });

    const chapters = await weebcentral.chapters(results[0].id);
    steps.chapters = { count: chapters.length, first: chapters[0] || null, last: chapters[chapters.length - 1] || null };
    if (!chapters.length) return res.json({ ok: false, steps, hint: 'No chapters parsed.' });

    const pages = await weebcentral.pages(chapters[0].id);
    steps.pages = { count: pages.length, sample: pages[0] || null };

    res.json({ ok: pages.length > 0, steps });
  } catch (err) {
    console.error('[WeebCentral Test]', err.message);
    res.status(502).json({ ok: false, steps, error: err.message, status: err.response?.status });
  }
});

/* =========================================================
   API 404
========================================================= */

app.use('/api', (req, res) => {
  res.status(404).json({
    error: 'API route does not exist',
    method: req.method,
    path: req.originalUrl,
    availableRoutes: [
      '/api/home',
      '/api/search?source=mangadex&title=...',
      '/api/info?source=mangadex&id=...',
      '/api/chapters?source=mangadex&id=...',
      '/api/pages?source=mangadex&chapterId=...',
      '/api/alt-source?name=mangadex&source=mangabaka&id=...&title=...',
      '/api/mangabaka/home',
      '/api/mangabaka/browse?q=...&genre=action&sort_by=popularity_desc',
      '/api/mangabaka/genres',
      '/api/mangabaka/tags?q=...',
      '/api/mangabaka/series/:id',
      '/api/mangabaka-test',
      '/api/webtoons-test',
      '/api/mgeko-test?title=...',
      '/api/weebcentral-test?title=...',
      '/api/health',
    ],
  });
});

/* =========================================================
   SPA FALLBACK
========================================================= */

app.get('*', (req, res) => {
  res.sendFile(path.join(PUBLIC_DIR, 'index.html'));
});

/* =========================================================
   PROCESS SAFETY
========================================================= */

process.on('uncaughtException', (err) => {
  console.error('[Uncaught Exception]', err);
});

process.on('unhandledRejection', (reason) => {
  console.error('[Unhandled Rejection]', reason);
});

/* =========================================================
   START
========================================================= */

app.listen(PORT, () => {
  console.log('');
  console.log('========================================');
  console.log(` AnimaVerse running on http://localhost:${PORT}`);
  console.log('========================================');
  console.log('API health:', `http://localhost:${PORT}/api/health`);
  console.log('Legacy accounts path:', LEGACY_ACCOUNT_DIR);
  console.log('');

  // Build the Webtoons catalog in the background so the first "Available on" check is fast
  setTimeout(() => webtoons.catalog().catch(() => {}), 1500);
});
