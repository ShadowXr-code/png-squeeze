// png-squeeze entry: lossless PNG re-encoder.
// Reads /input/i001..i008/image.png (1280x720 RGBA stored PNGs), writes
// /output/<id>/image.png — the same pixels, losslessly, in as few bytes as
// the encoder can manage. Node 22, standard library only, deterministic.
//
// TIME BUDGET: the grader gives one 60 s wall for all 8 instances on 1 CPU,
// and runs the entry twice, requiring byte-identical outputs. So effort is
// budgeted by WORK (filtered data size), never by the clock, in the normal
// path: hash-chain length, parse passes and filter search all shrink as the
// data grows. A wall-clock guard exists only as a last-resort backstop in
// runAll (45 s): if it ever fires, the remaining instances take a fast
// lossless path instead of timing out. The normal path measures ~29 s of
// CPU on the practice set, so the guard should never fire.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { inflateSync, deflateSync } from 'node:zlib';
import { join } from 'node:path';

const WIDTH = 1280;
const HEIGHT = 720;

// ---------------------------------------------------------------- CRC-32
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------------------------------------------------------------- PNG out
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- PNG in
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Decode any 8-bit non-interlaced PNG of colour type 0, 2, 3, 4 or 6 to RGBA.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  while (at + 8 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- analyse
// What the image holds: whether every pixel is opaque, whether every pixel is
// grey, and its colours when at most 256 (each {r,g,b,a,word,count,first}).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const w = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(w);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(w, { r, g, b, a, word: w, count: 1, first: i });
      } else k.count++;
    }
  }
  return { opaque, grey, colours: many ? null : [...counts.values()] };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// The raw data of `samples` (height rows of width x bpp), each row behind its
// filter byte, by `choice`: a fixed filter 0..4 for every row, or 'minsum',
// 'pairs' or 'brute' (per row, the lower type on a tie).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trial[t][0] = t;
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// Every choice in `choices` for one form, filtered in a single sweep: the
// five trial filters are computed once per row and each choice picks its own
// best type from those same trials. The old per-choice `filtered` re-ran all
// five filter passes for every choice (up to 7x the work on RGBA forms).
// Returns [{choice, data}] in the order of `choices`. 'brute' is not
// supported here (measured: it loses to 'pairs' on 6 of 8 practice
// instances and costs ~0.5 s of CPU each).
function filteredMulti(samples, width, height, bpp, choices) {
  const stride = width * bpp;
  const raws = choices.map(() => new Uint8Array(height * (stride + 1)));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trial[t][0] = t;
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    for (let t = 0; t < 5; t++) filterRow(t, cur, prev, bpp, trial[t].subarray(1));
    for (let ci = 0; ci < choices.length; ci++) {
      const choice = choices[ci];
      let type = 0;
      if (typeof choice === 'number') type = choice;
      else {
        let best = Infinity;
        for (let t = 0; t < 5; t++) {
          const cost = choice === 'minsum' ? signedSum(trial[t].subarray(1)) : pairsOf(trial[t].subarray(1), seen, ++stamp);
          if (cost < best) { best = cost; type = t; }
        }
      }
      raws[ci].set(trial[type], at);
    }
  }
  return choices.map((choice, ci) => ({ choice, data: raws[ci] }));
}

// ---------------------------------------------------------------- forms
const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;

// Palette entries in the order a trial writes them: transparent ones first
// (by alpha), then by `order`: 'count' (most frequent first), 'luminance',
// 'first' (first occurrence), or 'smooth' (a greedy nearest-neighbour path
// through colour space, seeded at the most frequent colour).
function paletteOrder(colours, order) {
  const byAlpha = (x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    return 0;
  };
  if (order === 'smooth') {
    const sorted = [...colours].sort((x, y) => byAlpha(x, y) || y.count - x.count || x.word - y.word);
    const used = new Uint8Array(sorted.length);
    const out = [];
    let cur = sorted[0];
    used[0] = 1;
    out.push(cur);
    for (let k = 1; k < sorted.length; k++) {
      let bi = -1;
      let bd = Infinity;
      for (let i = 0; i < sorted.length; i++) {
        if (used[i]) continue;
        const c = sorted[i];
        if (byAlpha(cur, c) !== 0) continue;
        const dr = c.r - cur.r, dg = c.g - cur.g, db = c.b - cur.b, da = c.a - cur.a;
        const d = 299 * dr * dr + 587 * dg * dg + 114 * db * db + 512 * da * da;
        if (d < bd) { bd = d; bi = i; }
      }
      if (bi === -1) {
        for (let i = 0; i < sorted.length; i++) if (!used[i]) { bi = i; break; }
      }
      used[bi] = 1;
      cur = sorted[bi];
      out.push(cur);
    }
    return out;
  }
  return [...colours].sort((x, y) => {
    const a = byAlpha(x, y);
    if (a !== 0) return a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const w = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(w);
  }
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// The forms to try for an image: each {colourType, bpp, samples, plte, trns, filters}.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance', 'first', 'smooth']) {
      const filters = order === 'count' ? [0] : [0, 'minsum', 'pairs'];
      forms.push({ ...paletteForm(rgba, colours, order), filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 3, 4, 'minsum', 'pairs'] });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// Screen every form/filter choice; return the best few, each
// {form, choice, data, bytes}, smallest first. Ranking uses zlib level 6:
// level 1 was tried and mis-ranks badly (on i002 it picks 'pairs' at
// 89,227 over filter 0 at 94,220, while at level 6 filter 0 wins 55,006 to
// 57,762 — level 1 cannot tell choices a few percent apart). The winner is
// re-compressed properly by finalDeflate afterwards.
function screen(rgba, width, height, keep = 3) {
  const best = [];
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const { choice, data } of filteredMulti(form.samples, width, height, form.bpp, form.filters)) {
      const zlib = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = zlib.length + chunks;
      best.push({ form, choice, data, bytes });
    }
  }
  best.sort((a, b) => a.bytes - b.bytes);
  return best.slice(0, keep);
}

// ---------------------------------------------------------------- deflate
// Optimal-parsing DEFLATE (in the manner of zopfli), written from the
// DEFLATE spec (RFC 1951). It finds matches with hash chains, picks the
// cheapest parse by shortest path, and writes each block with a Huffman
// table built from the parse (length-limited by package-merge). The best
// of dynamic, fixed and stored is kept per block.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM_END = new Uint16Array(29);
const LEN_SYM = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const end = LEN_BASE[s] + (1 << LEN_EXTRA[s]) - 1;
  LEN_SYM_END[s] = end;
  for (let L = LEN_BASE[s]; L <= end; L++) LEN_SYM[L] = s;
}
const DIST_SYM = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  const end = DIST_BASE[s] + (1 << DIST_EXTRA[s]) - 1;
  for (let d = DIST_BASE[s]; d <= Math.min(end, 32768); d++) DIST_SYM[d] = s;
}
const FIXED_LIT = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST = new Uint8Array(30).fill(5);

class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.at = 0;
    this.acc = 0;
    this.nbits = 0;
  }
  reserve(extra) {
    if (this.at + extra > this.buf.length) {
      const grown = new Uint8Array(Math.max(this.buf.length * 2, this.at + extra));
      grown.set(this.buf.subarray(0, this.at), 0);
      this.buf = grown;
    }
  }
  write(value, len) {
    this.reserve(8);
    this.acc += value * (1 << this.nbits);
    this.nbits += len;
    while (this.nbits >= 8) {
      this.buf[this.at++] = this.acc & 255;
      this.acc = Math.floor(this.acc / 256);
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      this.reserve(1);
      this.buf[this.at++] = this.acc & 255;
      this.acc = 0;
      this.nbits = 0;
    }
  }
  bytes() {
    return this.buf.subarray(0, this.at);
  }
}

function reverseBits(v, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (v & 1); v >>>= 1; }
  return r;
}

// Length-limited Huffman lengths from frequencies, by the package-merge
// algorithm (Larmore & Hirschberg): an optimal prefix code whose longest
// code is at most maxBits. Always returns a valid complete code when the
// number of symbols fits in 2^maxBits.
function huffmanLengths(freqs, maxBits = 15) {
  const n0 = freqs.length;
  const syms = [];
  for (let i = 0; i < n0; i++) if (freqs[i] > 0) syms.push({ sym: i, w: freqs[i] });
  const n = syms.length;
  const out = new Uint8Array(n0);
  if (n === 0) return out;
  if (n === 1) { out[syms[0].sym] = 1; return out; }
  syms.sort((a, b) => a.w - b.w || a.sym - b.sym);
  // A code for n symbols never needs more than n-1 bits.
  const L = Math.max(1, Math.min(maxBits, n - 1));
  const leaves = syms.map((s) => ({ w: s.w, leaf: true, sym: s.sym }));
  // Q[0] holds the leaves; Q[k] merges the leaves with the packages of Q[k-1].
  const Q = [leaves];
  for (let k = 1; k < L; k++) {
    const prev = Q[k - 1];
    const P = [];
    for (let j = 0; j + 1 < prev.length; j += 2) {
      P.push({ w: prev[j].w + prev[j + 1].w, leaf: false, sym: -1 });
    }
    const merged = [];
    let a = 0, b = 0;
    while (a < leaves.length || b < P.length) {
      if (b >= P.length) merged.push(leaves[a++]);
      else if (a >= leaves.length) merged.push(P[b++]);
      else if (leaves[a].w <= P[b].w) merged.push(leaves[a++]);
      else merged.push(P[b++]);
    }
    Q[k] = merged;
  }
  const lens = new Uint8Array(n);
  let r = 2 * n - 2;
  for (let k = L - 1; k >= 0; k--) {
    const list = Q[k];
    const take = Math.min(r, list.length);
    let c = 0;
    for (let j = 0; j < take; j++) if (list[j].leaf) c++;
    for (let j = 0; j < c; j++) lens[j]++;
    r = 2 * (r - c);
  }
  for (let j = 0; j < n; j++) out[syms[j].sym] = lens[j];
  return out;
}

function canonicalCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Uint16Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint16Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l) codes[i] = reverseBits(nextCode[l]++, l);
  }
  return codes;
}

// For every position: the longest match (len1/dist1) and the longest
// near match with distance <= 512 (len2/dist2), via hash chains.
function findMatches(data, maxChain) {
  const n = data.length;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const len1 = new Uint16Array(n);
  const dist1 = new Uint16Array(n);
  const len2 = new Uint16Array(n);
  const dist2 = new Uint16Array(n);
  for (let i = 0; i + 3 <= n; i++) {
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 32767;
    const maxLen = Math.min(258, n - i);
    let bestLen = 0, bestDist = 0, nearLen = 0, nearDist = 0;
    let cand = head[h];
    let steps = 0;
    while (cand !== -1 && steps < maxChain) {
      steps++;
      const dist = i - cand;
      if (dist > 32768) break;
      if (bestLen < maxLen && data[cand + bestLen] !== data[i + bestLen]) { cand = prev[cand]; continue; }
      let L = 0;
      while (L < maxLen && data[cand + L] === data[i + L]) L++;
      if (L >= 3) {
        if (L > bestLen || (L === bestLen && dist < bestDist)) { bestLen = L; bestDist = dist; }
        if (dist <= 512 && (L > nearLen || (L === nearLen && dist < nearDist))) { nearLen = L; nearDist = dist; }
        if (bestLen === maxLen) break;
      }
      cand = prev[cand];
    }
    len1[i] = bestLen; dist1[i] = bestDist;
    len2[i] = nearLen; dist2[i] = nearDist;
    prev[i] = head[h];
    head[h] = i;
  }
  return { len1, dist1, len2, dist2 };
}

// Shortest-path parse of data[start..end) with the given bit costs.
// litCost: Float64Array(288) for literal/length symbols, distCost: Float64Array(30).
// Returns tokens: numbers (literals) or {len, dist}.
function optimalParse(data, start, end, m, litCost, distCost) {
  const n = end - start;
  const dp = new Float64Array(n + 1).fill(Infinity);
  const chLen = new Int16Array(n + 1);
  const chDist = new Int32Array(n + 1);
  dp[0] = 0;
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === Infinity) continue;
    const pos = start + i;
    const lc = base + litCost[data[pos]];
    if (lc < dp[i + 1]) { dp[i + 1] = lc; chLen[i + 1] = 0; }
    const rem = end - pos;
    for (let c = 0; c < 2; c++) {
      const L = c === 0 ? m.len1[pos] : m.len2[pos];
      const D = c === 0 ? m.dist1[pos] : m.dist2[pos];
      if (L < 3 || D === 0) continue;
      const maxL = Math.min(L, rem);
      const ds = DIST_SYM[D];
      const dc = distCost[ds] + DIST_EXTRA[ds];
      for (let s = 0; s < 29; s++) {
        if (LEN_BASE[s] > maxL) break;
        const L2 = Math.min(LEN_SYM_END[s], maxL);
        const cost = base + litCost[257 + s] + LEN_EXTRA[s] + dc;
        if (cost < dp[i + L2]) { dp[i + L2] = cost; chLen[i + L2] = L2; chDist[i + L2] = D; }
      }
    }
  }
  const tokens = [];
  let i = n;
  while (i > 0) {
    const L = chLen[i];
    if (L === 0) { tokens.push(data[start + i - 1]); i--; }
    else { tokens.push({ len: L, dist: chDist[i] }); i -= L; }
  }
  tokens.reverse();
  return tokens;
}

function tokenFrequencies(tokens) {
  const ll = new Uint32Array(288);
  const dd = new Uint32Array(30);
  for (const t of tokens) {
    if (typeof t === 'number') ll[t]++;
    else { ll[257 + LEN_SYM[t.len]]++; dd[DIST_SYM[t.dist]]++; }
  }
  ll[256]++;
  // Every symbol gets a count of 1 so the DP never faces an unencodable
  // symbol. Only symbols 0..285 exist in a dynamic header (286/287 are
  // never used and HLIT must be at most 286), so 286/287 stay at zero.
  for (let i = 0; i < 286; i++) ll[i]++;
  for (let i = 0; i < 30; i++) dd[i]++;
  return { ll, dd };
}

function costsFromLengths(lengths) {
  const out = new Float64Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) out[i] = lengths[i] === 0 ? Infinity : lengths[i];
  return out;
}

const CLEN_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// RLE-encode a lengths array into {sym, extra, extraBits} items.
function rleLengths(lengths) {
  const out = [];
  let i = 0;
  while (i < lengths.length) {
    const v = lengths[i];
    let run = 1;
    while (i + run < lengths.length && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); out.push({ sym: 18, extra: take - 11, extraBits: 7 }); r -= take; }
      if (r >= 3) { out.push({ sym: 17, extra: r - 3, extraBits: 3 }); r = 0; }
      while (r > 0) { out.push({ sym: 0, extra: 0, extraBits: 0 }); r--; }
    } else {
      out.push({ sym: v, extra: 0, extraBits: 0 });
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); out.push({ sym: 16, extra: take - 3, extraBits: 2 }); r -= take; }
      while (r > 0) { out.push({ sym: v, extra: 0, extraBits: 0 }); r--; }
    }
    i += run;
  }
  return out;
}

function emitTokens(bw, tokens, litCodes, litLens, distCodes, distLens) {
  for (const t of tokens) {
    if (typeof t === 'number') {
      bw.write(litCodes[t], litLens[t]);
    } else {
      const s = LEN_SYM[t.len];
      bw.write(litCodes[257 + s], litLens[257 + s]);
      if (LEN_EXTRA[s] > 0) bw.write(t.len - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = DIST_SYM[t.dist];
      bw.write(distCodes[ds], distLens[ds]);
      if (DIST_EXTRA[ds] > 0) bw.write(t.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  bw.write(litCodes[256], litLens[256]);
}

function emitDynamicBlock(bw, isLast, tokens, llLens, ddLens) {
  // Trim trailing zero lengths (but keep at least 257 lit and 1 dist codes).
  // HLIT is at most 286: codes 286/287 never exist in a dynamic header.
  let hlit = 286;
  while (hlit > 257 && llLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && ddLens[hdist - 1] === 0) hdist--;
  const llTrim = llLens.subarray(0, hlit);
  const ddTrim = ddLens.subarray(0, hdist);
  const all = new Uint8Array(hlit + hdist);
  all.set(llTrim, 0);
  all.set(ddTrim, hlit);
  const rle = rleLengths(all);
  const clFreq = new Uint32Array(19);
  for (const it of rle) clFreq[it.sym]++;
  // The code-length code's lengths are written in 3-bit fields, so they
  // must be at most 7; package-merge guarantees that.
  const clLens = huffmanLengths(clFreq, 7);
  // HCLEN: entries in CLEN_ORDER with a nonzero length, at least 4, trailing zeros trimmed.
  let hclen = 19;
  while (hclen > 4 && clLens[CLEN_ORDER[hclen - 1]] === 0) hclen--;
  const clCodes = canonicalCodes(clLens);
  const litCodes = canonicalCodes(llTrim);
  const distCodes = canonicalCodes(ddTrim);
  bw.write(isLast ? 1 : 0, 1);
  bw.write(2, 2);
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLens[CLEN_ORDER[k]], 3);
  for (const it of rle) {
    bw.write(clCodes[it.sym], clLens[it.sym]);
    if (it.extraBits > 0) bw.write(it.extra, it.extraBits);
  }
  emitTokens(bw, tokens, litCodes, llTrim, distCodes, ddTrim);
}

function emitFixedBlock(bw, isLast, tokens) {
  const litCodes = canonicalCodes(FIXED_LIT);
  const distCodes = canonicalCodes(FIXED_DIST);
  bw.write(isLast ? 1 : 0, 1);
  bw.write(1, 2);
  emitTokens(bw, tokens, litCodes, FIXED_LIT, distCodes, FIXED_DIST);
}

function emitStoredBlock(bw, isLast, data, start, end) {
  bw.write(isLast ? 1 : 0, 1);
  bw.write(0, 2);
  bw.align();
  const len = end - start;
  bw.reserve(4 + len);
  bw.buf[bw.at++] = len & 255;
  bw.buf[bw.at++] = (len >> 8) & 255;
  bw.buf[bw.at++] = (~len) & 255;
  bw.buf[bw.at++] = ((~len) >> 8) & 255;
  bw.buf.set(data.subarray(start, end), bw.at);
  bw.at += len;
}

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Compress `data` to a complete zlib stream with optimal parsing.
function optimalDeflate(data) {
  const n = data.length;
  // Effort is budgeted by WORK (data size), so the run is deterministic.
  // Two parse passes always run (the second pass is worth ~2-3% and costs
  // ~1 s on the largest data). Hash chains are long (256) on small data,
  // where they are cheap and buy up to ~9% on grey images, and capped at
  // 64 on large data, where 128/256 cost ~1-2 s more for under ~1%.
  // The old settings (chain 256 everywhere) cost ~33 s of CPU on the
  // practice set and timed out on the grader's 1 CPU.
  const maxChain = n < 1500000 ? 256 : 64;
  const twoPass = true;
  return optimalDeflateWith(data, maxChain, twoPass);
}

function optimalDeflateWith(data, maxChain, twoPass) {
  const n = data.length;
  const m = findMatches(data, maxChain);
  const fixedLitCost = costsFromLengths(FIXED_LIT);
  const fixedDistCost = costsFromLengths(FIXED_DIST);
  const bw = new BitWriter(n + 4096);
  bw.buf[bw.at++] = 0x78;
  bw.buf[bw.at++] = 0xda;
  if (n === 0) {
    // One empty fixed block (just the end-of-block code).
    emitFixedBlock(bw, true, []);
    bw.align();
    const adler0 = adler32(data);
    bw.buf[bw.at++] = (adler0 >>> 24) & 255;
    bw.buf[bw.at++] = (adler0 >>> 16) & 255;
    bw.buf[bw.at++] = (adler0 >>> 8) & 255;
    bw.buf[bw.at++] = adler0 & 255;
    return bw.bytes();
  }
  const BLOCK = 500000;
  for (let start = 0; start < n;) {
    const end = Math.min(n, start + BLOCK);
    const isLast = end === n;
    // Pass 1: parse with fixed costs.
    const tokens1 = optimalParse(data, start, end, m, fixedLitCost, fixedDistCost);
    // Dynamic lengths from the pass-1 tokens; a second parse with those
    // costs runs only on small data, where it is cheap.
    let tokensDyn = tokens1;
    let llDyn;
    let ddDyn;
    if (twoPass) {
      const f1 = tokenFrequencies(tokens1);
      const ll1 = huffmanLengths(f1.ll);
      const dd1 = huffmanLengths(f1.dd);
      tokensDyn = optimalParse(data, start, end, m, costsFromLengths(ll1), costsFromLengths(dd1));
      const f2 = tokenFrequencies(tokensDyn);
      llDyn = huffmanLengths(f2.ll);
      ddDyn = huffmanLengths(f2.dd);
    } else {
      const f1 = tokenFrequencies(tokens1);
      llDyn = huffmanLengths(f1.ll);
      ddDyn = huffmanLengths(f1.dd);
    }
    // Emit the best of fixed / dynamic / stored for this block. Each trial
    // emit is captured as a copy of its bytes, because the next trial
    // overwrites them in the writer's buffer.
    const rawBits = (end - start) * 8;
    const tryEmit = (fn) => {
      const saveAt = bw.at, saveAcc = bw.acc, saveNbits = bw.nbits;
      fn();
      const bits = (bw.at - saveAt) * 8 + bw.nbits - saveNbits;
      const bytes = bw.buf.slice(saveAt, bw.at);
      const endAcc = bw.acc, endNbits = bw.nbits;
      bw.at = saveAt; bw.acc = saveAcc; bw.nbits = saveNbits;
      return { bits, bytes, endAcc, endNbits, saveAt };
    };
    const apply = (t) => {
      bw.reserve(t.bytes.length);
      bw.buf.set(t.bytes, t.saveAt);
      bw.at = t.saveAt + t.bytes.length;
      bw.acc = t.endAcc;
      bw.nbits = t.endNbits;
    };
    const dyn = tryEmit(() => emitDynamicBlock(bw, isLast, tokensDyn, llDyn, ddDyn));
    const fix = tryEmit(() => emitFixedBlock(bw, isLast, tokens1));
    // Stored: 3 header bits + padding to a byte + 4 length bytes + raw bytes.
    const storedBits = 3 + (8 - ((bw.nbits + 3) % 8)) % 8 + 32 + rawBits;
    let pick = 'fix';
    let bestBits = fix.bits;
    if (dyn.bits < bestBits) { pick = 'dyn'; bestBits = dyn.bits; }
    if (storedBits < bestBits) pick = 'stored';
    if (pick === 'dyn') apply(dyn);
    else if (pick === 'fix') apply(fix);
    else emitStoredBlock(bw, isLast, data, start, end);
    start = end;
  }
  bw.align();
  const adler = adler32(data);
  bw.buf[bw.at++] = (adler >>> 24) & 255;
  bw.buf[bw.at++] = (adler >>> 16) & 255;
  bw.buf[bw.at++] = (adler >>> 8) & 255;
  bw.buf[bw.at++] = adler & 255;
  return bw.bytes();
}

function zlibDeflate(data) {
  // Two combinations only: level 6 (fast) and level 9 (smallest). The old
  // four-combination sweep cost ~0.5 s per instance for ~nothing.
  const cands = [];
  cands.push(deflateSync(data, { level: 6, memLevel: 8 }));
  cands.push(deflateSync(data, { level: 9, memLevel: 9 }));
  let smallest = cands[0];
  for (const c of cands) if (c.length < smallest.length) smallest = c;
  return new Uint8Array(smallest.buffer, smallest.byteOffset, smallest.length);
}

function finalDeflate(data) {
  // The optimal-parsing deflate usually wins, but Node's zlib level 9
  // sometimes beats it on flat images, and level 6 on others; keep the best.
  const best = optimalDeflate(data);
  const z = zlibDeflate(data);
  return z.length < best.length ? z : best;
}

// ---------------------------------------------------------------- encode
function encodeImage(rgba, width, height) {
  const cands = screen(rgba, width, height, 2);
  let best = null;
  // The optimal deflate is slow, so it runs only on the leading candidate;
  // the runner-up is tried with zlib only, which is fast. (The old
  // brute-force filter search on the best form is gone: measured on the
  // practice set it lost to 'pairs' on 6 of 8 instances and cost ~0.5 s
  // of CPU each.)
  const first = finalDeflate(cands[0].data);
  best = { form: cands[0].form, zlib: first, bytes: first.length + chunkBytes(cands[0].form) };
  if (cands.length > 1 && cands[1].bytes - chunkBytes(cands[1].form) < (best.bytes - chunkBytes(best.form)) * 1.03) {
    // The runner-up is only tried when its screened level-6 size is within
    // 3% of the leader's final size: its zlib stream can beat the leader
    // only then (level 9 rarely gains more than a few percent over level 6),
    // and skipping the two deflates saves ~0.5 s on large instances.
    const second = zlibDeflate(cands[1].data);
    const bytes = second.length + chunkBytes(cands[1].form);
    if (bytes < best.bytes) best = { form: cands[1].form, zlib: second, bytes };
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Fast backstop path, used only when the wall-clock guard fires. Tries the
// 'pairs' filter with zlib level 6 on every form and keeps the smallest:
// the first form alone is a trap (the frequency-ordered palette's pairs
// filter gives 197 KB on one practice instance where the luminance-ordered
// palette gives 111 KB). Still lossless and valid, just larger, and ~0.5 s
// an instance at most.
function fastEncode(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const data = filtered(form.samples, width, height, form.bpp, 'pairs');
    const zlib = deflateSync(data, { level: 6, memLevel: 8 });
    const bytes = zlib.length + chunkBytes(form);
    if (best === null || bytes < best.bytes) best = { form, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- main
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Wall-clock backstop only: the normal path is budgeted by work and should
// finish in ~29 s of CPU on a practice-sized set. If the clock says 45 s
// have passed before an instance starts, the remaining instances take the
// fast path rather than risking the 60 s wall (a timeout scores zero on
// every instance). Checked only between instances, so each instance's own
// work stays deterministic.
const START_MS = Date.now();
const GUARD_MS = 45000;

export function runAll() {
  for (let k = 1; k <= 8; k++) {
    const id = 'i' + String(k).padStart(3, '0');
    const input = readFileSync(join(INPUT_DIR, id, 'image.png'));
    const { width, height, rgba } = decodePng(new Uint8Array(input));
    const out = Date.now() - START_MS > GUARD_MS ? fastEncode(rgba, width, height) : encodeImage(rgba, width, height);
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'image.png'), out);
  }
}

if (process.argv[1] !== undefined && process.argv[1].endsWith('/main.ts')) runAll();

export { decodePng, analyse, formsOf, screen, encodeImage, fastEncode, filtered, filteredMulti, filterRow, signedSum, optimalDeflate, optimalDeflateWith, zlibDeflate, finalDeflate };
