// png-squeeze entry: lossless PNG re-encode in as few bytes as possible.
// Colour-type/palette reduction + per-row filter search (fixed, minsum, entropy, pairs, brute-context)
// screened by zlib level 6, winners re-compressed at level 9. Deterministic: fixed work only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const SIG = [137, 80, 78, 71, 13, 10, 26, 10];
const CH = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(b, s, e) {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC[(c ^ b[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(out, at, type, data) {
  const v = new DataView(out.buffer, out.byteOffset);
  v.setUint32(at, data.length);
  for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
  out.set(data, at + 8);
  v.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}

// ---- decode any accepted PNG to RGBA ----
function decode(bytes) {
  const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, hdr = null, plte = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = v.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') hdr = { w: v.getUint32(at + 8), h: v.getUint32(at + 12), ct: data[9] };
    else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
  }
  const { w, h, ct } = hdr;
  const bpp = CH[ct], stride = w * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const s = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)], src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? s[o + i - bpp] : 0, b = y > 0 ? s[p + i] : 0, c = y > 0 && i >= bpp ? s[p + i - bpp] : 0;
      let pred = 0;
      if (ft === 1) pred = a; else if (ft === 2) pred = b; else if (ft === 3) pred = (a + b) >> 1; else if (ft === 4) pred = paeth(a, b, c);
      s[o + i] = raw[src + i] + pred;
    }
  }
  const n = w * h, rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(s);
  else if (ct === 2) {
    const key = trns ? (trns[1] << 16) | (trns[3] << 8) | trns[5] : -1;
    for (let i = 0, q = 0, d = 0; i < n; i++, q += 3, d += 4) {
      rgba[d] = s[q]; rgba[d + 1] = s[q + 1]; rgba[d + 2] = s[q + 2];
      rgba[d + 3] = ((s[q] << 16) | (s[q + 1] << 8) | s[q + 2]) === key ? 0 : 255;
    }
  } else if (ct === 0) {
    const key = trns ? trns[1] : -1;
    for (let i = 0, d = 0; i < n; i++, d += 4) { rgba[d] = rgba[d + 1] = rgba[d + 2] = s[i]; rgba[d + 3] = s[i] === key ? 0 : 255; }
  } else if (ct === 4) {
    for (let i = 0, q = 0, d = 0; i < n; i++, q += 2, d += 4) { rgba[d] = rgba[d + 1] = rgba[d + 2] = s[q]; rgba[d + 3] = s[q + 1]; }
  } else {
    const e = plte.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const k = s[i];
      rgba[d] = plte[k * 3]; rgba[d + 1] = plte[k * 3 + 1]; rgba[d + 2] = plte[k * 3 + 2];
      rgba[d + 3] = trns && k < trns.length ? trns[k] : 255;
    }
  }
  return { w, h, rgba };
}

// ---- filtering ----
function filterRow(t, cur, prev, bpp, out) {
  const n = cur.length;
  if (t === 0) out.set(cur);
  else if (t === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (t === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev ? prev[i] : 0);
  else if (t === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1);
  else for (let i = 0; i < n; i++) out[i] = cur[i] - paeth(i >= bpp ? cur[i - bpp] : 0, prev ? prev[i] : 0, prev && i >= bpp ? prev[i - bpp] : 0);
}
const LOG2 = new Float64Array(921601);
for (let i = 2; i < LOG2.length; i++) LOG2[i] = Math.log2(i);
function costOf(kind, row, seen, stamp) {
  if (kind === 'minsum') {
    let s = 0;
    for (let i = 0; i < row.length; i++) { const x = row[i]; s += x < 128 ? x : 256 - x; }
    return s;
  }
  if (kind === 'pairs') {
    let s = 0;
    for (let i = 1; i < row.length; i++) { const p = (row[i - 1] << 8) | row[i]; if (seen[p] !== stamp) { seen[p] = stamp; s++; } }
    return s;
  }
  // entropy: maximise sum c*log2(c)  <=>  minimise its negation
  const hist = costOf.hist, touched = costOf.touched;
  let tn = 0;
  for (let i = 0; i < row.length; i++) { const x = row[i]; if (hist[x] === 0) touched[tn++] = x; hist[x]++; }
  let s = 0;
  for (let i = 0; i < tn; i++) { const c = hist[touched[i]]; s -= c * LOG2[c]; hist[touched[i]] = 0; }
  return s;
}
costOf.hist = new Int32Array(256);
costOf.touched = new Uint8Array(256);

function filtered(samples, w, h, bpp, choice) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let c;
      if (choice === 'brute') {
        const dict = raw.subarray(Math.max(0, at - 32768), at);
        c = deflateSync(trial[t], dict.length ? { level: 4, memLevel: 9, dictionary: dict } : { level: 4, memLevel: 9 }).length;
      } else c = costOf(choice, trial[t].subarray(1), seen, ++stamp);
      if (c < best) { best = c; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---- forms ----
function analyse(rgba) {
  const n = rgba.length >> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (rgba[d] | (rgba[d + 1] << 8) | (rgba[d + 2] << 16) | (rgba[d + 3] << 24)) >>> 0;
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  return { opaque, grey, counts: many ? null : counts };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function paletteForm(rgba, counts, order) {
  const cols = [...counts.entries()].map(([c, count]) => ({ r: c & 255, g: (c >> 8) & 255, b: (c >> 16) & 255, a: (c >>> 24) & 255, c, count }));
  cols.sort((x, y) => {
    const tx = x.a === 255 ? 1 : 0, ty = y.a === 255 ? 1 : 0;
    if (tx !== ty) return tx - ty;
    if (tx === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'lum') return (299 * x.r + 587 * x.g + 114 * x.b) - (299 * y.r + 587 * y.g + 114 * y.b) || x.c - y.c;
    return y.count - x.count || x.c - y.c;
  });
  const index = new Map(cols.map((c, i) => [c.c, i]));
  const plte = new Uint8Array(cols.length * 3);
  let tn = 0;
  cols.forEach((c, i) => { plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b; if (c.a !== 255) tn = i + 1; });
  const trns = tn === 0 ? null : Uint8Array.from(cols.slice(0, tn), (c) => c.a);
  const n = rgba.length >> 2, indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) indices[i] = index.get((rgba[d] | (rgba[d + 1] << 8) | (rgba[d + 2] << 16) | (rgba[d + 3] << 24)) >>> 0);
  return { ct: 3, bpp: 1, samples: indices, plte, trns };
}
function channelForm(rgba, opaque, grey) {
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) { ct = opaque || key !== null ? 0 : 4; if (key !== null) trns = Uint8Array.of(0, key); }
  else { ct = opaque || key !== null ? 2 : 6; if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255); }
  const n = rgba.length >> 2, ch = CH[ct];
  let samples = rgba;
  if (ct !== 6) {
    samples = new Uint8Array(n * ch);
    for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
      if (ct === 0) samples[s] = rgba[d];
      else if (ct === 4) { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 3]; }
      else { samples[s] = rgba[d]; samples[s + 1] = rgba[d + 1]; samples[s + 2] = rgba[d + 2]; }
    }
  }
  return { ct, bpp: ch, samples, plte: null, trns };
}
function overhead(form) {
  return 8 + 25 + (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0) + 12 + 12;
}
function writePng(w, h, form, z) {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, w); v.setUint32(4, h); ihdr[8] = 8; ihdr[9] = form.ct;
  const out = new Uint8Array(overhead(form) + z.length);
  out.set(SIG, 0);
  let at = 8;
  at = chunk(out, at, 'IHDR', ihdr);
  if (form.plte) at = chunk(out, at, 'PLTE', form.plte);
  if (form.trns) at = chunk(out, at, 'tRNS', form.trns);
  at = chunk(out, at, 'IDAT', z);
  chunk(out, at, 'IEND', new Uint8Array(0));
  return out;
}

// ---- optimal-parsing deflate (single dynamic block), self-checked by caller ----
const LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXTRA = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXTRA = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const LEN_CODE = new Uint8Array(259), DIST_CODE = new Uint8Array(32769);
for (let l = 3; l <= 258; l++) { let i = 28; while (l < LEN_BASE[i]) i--; LEN_CODE[l] = i; }
for (let d = 1; d <= 32768; d++) { let i = 29; while (d < DIST_BASE[i]) i--; DIST_CODE[d] = i; }
function huffmanLengths(freq, maxbits) {
  const n = freq.length, lengths = new Array(n).fill(0);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  const leaves = syms.map((s) => ({ w: freq[s], syms: [s] })).sort((a, b) => a.w - b.w || a.syms[0] - b.syms[0]);
  let list = leaves;
  for (let level = 1; level < maxbits; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < list.length; i += 2) packaged.push({ w: list[i].w + list[i + 1].w, syms: list[i].syms.concat(list[i + 1].syms) });
    const merged = [];
    let a = 0, b = 0;
    while (a < leaves.length && b < packaged.length) merged.push(leaves[a].w <= packaged[b].w ? leaves[a++] : packaged[b++]);
    while (a < leaves.length) merged.push(leaves[a++]);
    while (b < packaged.length) merged.push(packaged[b++]);
    list = merged;
  }
  const take = list.slice(0, 2 * syms.length - 2);
  for (const item of take) for (const s of item.syms) lengths[s]++;
  return lengths;
}
function canonicalCodes(lengths) {
  let max = 0;
  for (const l of lengths) if (l > max) max = l;
  const bl = new Array(max + 1).fill(0);
  for (const l of lengths) if (l) bl[l]++;
  const next = new Array(max + 1).fill(0);
  let code = 0;
  for (let b = 1; b <= max; b++) { code = (code + bl[b - 1]) << 1; next[b] = code; }
  const codes = new Array(lengths.length).fill(0);
  for (let i = 0; i < lengths.length; i++) if (lengths[i]) codes[i] = next[lengths[i]]++;
  return codes;
}
function reverseBits(code, len) { let r = 0; for (let i = 0; i < len; i++) r = (r << 1) | ((code >>> i) & 1); return r; }
function optimalDeflate(data) {
  const n = data.length;
  const HSIZE = 32768;
  const head = new Int32Array(HSIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const bestLen = new Uint16Array(n), bestDist = new Uint16Array(n);
  for (let i = 0; i + 2 < n; i++) {
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & (HSIZE - 1);
    let cand = head[h];
    let best = 0, bd = 0, chain = 0;
    const maxLen = Math.min(258, n - i);
    while (cand >= 0 && i - cand <= 32768 && chain < 24) {
      if (data[cand + best] === data[i + best]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[i + l]) l++;
        if (l > best) { best = l; bd = i - cand; if (best >= maxLen || best >= 128) break; }
      }
      cand = prev[cand];
      chain++;
    }
    if (best >= 3) { bestLen[i] = best; bestDist[i] = bd; }
    prev[i] = head[h];
    head[h] = i;
  }
  let litLen = new Array(288), distLen = new Array(30);
  for (let i = 0; i < 288; i++) litLen[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  for (let i = 0; i < 30; i++) distLen[i] = 5;
  let path = null;
  for (let iter = 0; iter < 2; iter++) {
    const lenCost = new Float64Array(259), distCost = new Float64Array(30);
    for (let len = 3; len <= 258; len++) { const c = LEN_CODE[len]; lenCost[len] = (litLen[257 + c] || 32) + LEN_EXTRA[c]; }
    for (let d = 0; d < 30; d++) distCost[d] = (distLen[d] || 32) + DIST_EXTRA[d];
    const cost = new Float64Array(n + 1).fill(Infinity);
    const plen = new Int32Array(n + 1), pdist = new Int32Array(n + 1);
    cost[0] = 0;
    for (let i = 0; i < n; i++) {
      const ci = cost[i];
      if (ci === Infinity) continue;
      const lc = ci + (litLen[data[i]] || 32);
      if (lc < cost[i + 1]) { cost[i + 1] = lc; plen[i + 1] = 1; pdist[i + 1] = 0; }
      const L = bestLen[i];
      if (L >= 3) {
        const dc = distCost[DIST_CODE[bestDist[i]]];
        for (let len = 3; len <= L; len++) {
          const c = ci + lenCost[len] + dc;
          if (c < cost[i + len]) { cost[i + len] = c; plen[i + len] = len; pdist[i + len] = bestDist[i]; }
        }
      }
    }
    const syms = [];
    let pos = n;
    while (pos > 0) { const l = plen[pos]; if (l === 1) syms.push({ lit: data[pos - 1] }); else syms.push({ len: l, dist: pdist[pos] }); pos -= l; }
    syms.reverse();
    path = syms;
    const lf = new Array(288).fill(0), df = new Array(30).fill(0);
    for (const s of syms) { if (s.lit !== undefined) lf[s.lit]++; else { lf[257 + LEN_CODE[s.len]]++; df[DIST_CODE[s.dist]]++; } }
    lf[256] = 1;
    litLen = huffmanLengths(lf, 15);
    distLen = huffmanLengths(df, 15);
    const nz = df.filter((x) => x > 0).length;
    if (nz === 0) { distLen[0] = 1; distLen[1] = 1; }
    else if (nz === 1) { const used = df.findIndex((x) => x > 0); distLen[used === 0 ? 1 : 0] = 1; }
  }
  const litCodes = canonicalCodes(litLen), distCodes = canonicalCodes(distLen);
  let hlit = 288;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = [...litLen.slice(0, hlit), ...distLen.slice(0, hdist)];
  const rle = [];
  for (let i = 0; i < seq.length;) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); rle.push({ sym: 18, extra: take - 11, ebits: 7 }); r -= take; }
      if (r >= 3) { rle.push({ sym: 17, extra: r - 3, ebits: 3 }); r = 0; }
      while (r-- > 0) rle.push({ sym: 0 });
    } else {
      rle.push({ sym: v });
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); rle.push({ sym: 16, extra: take - 3, ebits: 2 }); r -= take; }
      while (r-- > 0) rle.push({ sym: v });
    }
    i += run;
  }
  const cf = new Array(19).fill(0);
  for (const r of rle) cf[r.sym]++;
  const clen = huffmanLengths(cf, 7);
  const clenCodes = canonicalCodes(clen);
  const ORDER = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
  let hclen = 19;
  while (hclen > 4 && clen[ORDER[hclen - 1]] === 0) hclen--;
  const out = [];
  let bitbuf = 0, bitcnt = 0;
  const bits = (val, count) => { bitbuf |= val << bitcnt; bitcnt += count; while (bitcnt >= 8) { out.push(bitbuf & 255); bitbuf >>>= 8; bitcnt -= 8; } };
  const huff = (code, len) => bits(reverseBits(code, len), len);
  bits(1, 1); bits(2, 2);
  bits(hlit - 257, 5); bits(hdist - 1, 5); bits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bits(clen[ORDER[i]], 3);
  for (const r of rle) { huff(clenCodes[r.sym], clen[r.sym]); if (r.ebits) bits(r.extra, r.ebits); }
  for (const s of path) {
    if (s.lit !== undefined) huff(litCodes[s.lit], litLen[s.lit]);
    else {
      const c = LEN_CODE[s.len];
      huff(litCodes[257 + c], litLen[257 + c]);
      if (LEN_EXTRA[c]) bits(s.len - LEN_BASE[c], LEN_EXTRA[c]);
      const dc = DIST_CODE[s.dist];
      huff(distCodes[dc], distLen[dc]);
      if (DIST_EXTRA[dc]) bits(s.dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  huff(litCodes[256], litLen[256]);
  if (bitcnt > 0) out.push(bitbuf & 255);
  let a = 1, b = 0;
  for (let i = 0; i < n;) {
    const end = Math.min(n, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  const z = new Uint8Array(2 + out.length + 4);
  z[0] = 0x78; z[1] = 0xda;
  z.set(out, 2);
  new DataView(z.buffer).setUint32(2 + out.length, ((b << 16) | a) >>> 0);
  return z;
}

function encode(img) {
  const { w, h, rgba } = img;
  const { opaque, grey, counts } = analyse(rgba);
  const jobs = [];
  if (counts) {
    jobs.push({ form: paletteForm(rgba, counts, 'count'), choices: [0, 'entropy', 'brute'] });
    jobs.push({ form: paletteForm(rgba, counts, 'lum'), choices: [0, 'minsum', 'entropy', 'brute'] });
    if (grey) jobs.push({ form: channelForm(rgba, opaque, grey), choices: [0, 1, 2, 4, 'minsum', 'entropy', 'brute'] });
  } else {
    jobs.push({ form: channelForm(rgba, opaque, grey), choices: [0, 1, 2, 3, 4, 'minsum', 'entropy', 'pairs', 'brute'] });
  }
  const cands = [];
  for (const { form, choices } of jobs) {
    for (const choice of choices) {
      const raw = filtered(form.samples, w, h, form.bpp, choice);
      const z = deflateSync(raw, { level: 6, memLevel: 9 });
      cands.push({ form, raw, total: overhead(form) + z.length, z });
    }
  }
  cands.sort((a, b) => a.total - b.total);
  let best = null;
  const seenRaw = new Set();
  let finals = 0;
  for (const c of cands) {
    if (finals >= 2) break;
    if (seenRaw.has(c.raw)) continue;
    seenRaw.add(c.raw);
    finals++;
    const tries = [c.z,
      deflateSync(c.raw, { level: 9, memLevel: 9 }),
      deflateSync(c.raw, { level: 9, memLevel: 9, strategy: constants.Z_FILTERED }),
      deflateSync(c.raw, { level: 9, memLevel: 8 })];
    if (finals === 1) {
      const zo = optimalDeflate(c.raw);
      const back = inflateSync(zo);
      let ok = back.length === c.raw.length;
      if (ok) for (let i = 0; i < back.length; i++) if (back[i] !== c.raw[i]) { ok = false; break; }
      if (ok) tries.push(zo);
    }
    for (const z of tries) {
      const total = overhead(c.form) + z.length;
      if (!best || total < best.total) best = { form: c.form, z, total };
    }
  }
  return writePng(w, h, best.form, best.z);
}

for (const id of readdirSync(I).sort()) {
  const img = decode(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encode(img));
}
