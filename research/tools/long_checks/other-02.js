// Other-02: patterns of a Miura sheet with 8 flips. Everything is counted again: small sheets one by one, bigger sheets column by column with exact whole numbers.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-02-problem'), T = film('other-02-solution'), C = (n, k) => k < 0 || k > n ? 0 : k ? C(n - 1, k - 1) * n / k : 1;
/* one by one, with peaks and dips from the definition */
const walks = (m, n) => { const out = [], h = span(m).map(() => Array(n)); const go = k => { if (k === m * n) return out.push(h.map(r => [...r])); const i = Math.floor(k / n), j = k % n; for (const v of k ? [-1, 1].map(e => (j ? h[i][j - 1] : h[i - 1][j]) + e) : [0]) { if (i && j && Math.abs(v - h[i - 1][j]) !== 1) continue; h[i][j] = v; go(k + 1); } }; go(0); return out; };
const ends = h => { let lo = 0, hi = 0; h.forEach((r, i) => r.forEach((v, j) => { const d = [[1, 0], [-1, 0], [0, 1], [0, -1]].map(([a, b]) => h[i + a]?.[j + b]).filter(x => x !== undefined).map(x => x - v); if (d.every(x => x === 1)) lo++; if (d.every(x => x === -1)) hi++; })); return [lo, hi]; };
const tally = (m, n) => { const t = {}; walks(m, n).forEach(h => { const d = sum(ends(h)); t[d] = (t[d] || 0) + 1; }); return t; };
/* column by column: state = last two columns (as steps mod 3), number of dips and peaks so far */
const cols = m => { let c = [[0], [1], [2]]; for (let i = 1; i < m; i++) c = c.flatMap(x => [[...x, (x[i - 1] + 1) % 3], [...x, (x[i - 1] + 2) % 3]]); return c; };
function machine(m, N, cap = 8) {       // E[n][d] for n = 2..N
  const K = cols(m), id = new Map(K.map((c, i) => [c.join(''), i])), next = K.map(c => { let r = [[]]; for (let i = 0; i < m; i++) r = r.flatMap(p => [1, 2].map(e => (c[i] + e) % 3).filter(v => !i || v !== p[i - 1]).map(v => [...p, v])); return r.map(x => id.get(x.join(''))); });
  // what the tiles above and below want: 1 all lower by one (peak), 2 all higher (dip), 0 mixed
  const own = K.map(c => c.map((v, i) => { const s = new Set([c[i - 1], c[i + 1]].filter(x => x !== undefined).map(x => (x - v + 3) % 3)); return s.size > 1 ? 0 : [...s][0]; })), hits = (a, b) => { let x = 0; for (let i = 0; i < m; i++) if (own[b][i] && (K[a][i] - K[b][i] + 3) % 3 === own[b][i]) x |= 1 << i; return x; }, bits = x => { let n = 0; for (; x; x &= x - 1) n++; return n; };
  const start = [0]; next.forEach((r, i) => start.push(start[i] + r.length)); const pairs = start.at(-1), D = cap + 1, L = new Int32Array(pairs), R = new Int32Array(pairs), to = new Int32Array(pairs); next.forEach((r, a) => r.forEach((b, q) => { const p = start[a] + q; to[p] = b; L[p] = hits(a, b); R[p] = hits(b, a); }));
  let now = new Float64Array(pairs * D); next.forEach((r, a) => { if (K[a][0] === 0) r.forEach((_, q) => { const e = bits(R[start[a] + q]); if (e <= cap) now[(start[a] + q) * D + e] = 1; }); }); const E = {};
  for (let n = 2; n <= N; n++) { if (n > 2) { const w = new Float64Array(pairs * D); for (let p = 0; p < pairs; p++) { let some = 0; for (let d = 0; d < D; d++) some += now[p * D + d]; if (!some) continue; const b = to[p]; for (let q = start[b]; q < start[b + 1]; q++) { const e = bits(L[p] & R[q]); for (let d = 0; d + e < D; d++) w[q * D + d + e] += now[p * D + d]; } } now = w; }
    const t = Array(D).fill(0); for (let p = 0; p < pairs; p++) { const e = bits(L[p]); for (let d = 0; d + e < D; d++) t[d + e] += now[p * D + d]; } ok.ok(t.every(v => v < 2 ** 53)); E[n] = t; } return E; }
const E = {}; for (let m = 2; m <= 8; m++) { const t = machine(m, 14); for (const n in t) { E[m + ',' + n] = t[n]; E[n + ',' + m] = t[n]; } }
for (const [m, n] of [[2, 2], [2, 4], [3, 3], [3, 4], [4, 4]]) { const t = tally(m, n); span(9).forEach(d => ok.equal(E[m + ',' + n][d], t[d] || 0)); }
/* pictures */
const pic = J(P.PIC); pic.forEach((r, i) => r.forEach((v, j) => { if (j) ok.equal(Math.abs(v - r[j - 1]), 1); if (i) ok.equal(Math.abs(v - pic[i - 1][j]), 1); })); ok.equal(sum(ends(pic)), P.degree(pic)); ok.deepEqual(J(P.SMALL), tally(3, 3)); ok.equal(sum(Object.values(J(P.SMALL))), 82); ok.equal(P.SMALL[4], 26);
/* the landscape that hangs on four dips: a true pattern, its dips are exactly those four, and its peaks are counted */
J(P.VALLEYS).forEach(([D, k]) => { const h = J(P.drape(D)), [lo, hi] = ends(h); h.forEach((r, i) => r.forEach((v, j) => { if (j) ok.equal(Math.abs(v - r[j - 1]), 1); if (i) ok.equal(Math.abs(v - h[i - 1][j]), 1); })); ok.equal(lo, 4); ok.equal(hi, k); D.forEach(([i, j, z]) => ok.equal(h[i][j], z)); });
/* a million patterns a second */
ok.equal(Math.round(1e12 / 1e6 / 86400), 12); ok.equal(Math.round(1e24 / 1e6 / 86400 / 365.25 / 1e9), 32);
J(P.SIZES).forEach(([m, n], i) => { ok.equal(E[m + ',' + n][3], P.E3[i]); ok.equal(E[m + ',' + n][4], P.E4[i]); }); for (let m = 2; m <= 8; m++) for (let n = 2; n <= 14; n++) { const e = E[m + ',' + n]; ok.equal(e[2], 4); if (m > 1 && n > 1) ok.equal(e[3], P.p3(m, n)); if (m > 2 && n > 2) ok.equal(e[4], P.p4(m, n)); }
/* easy patterns: exactly those with all dips on one edge and all peaks on the opposite edge */
for (const [m, n, d] of [[3, 5, 4], [4, 5, 5], [4, 5, 4], [3, 6, 5]]) { const one = walks(m, n).filter(h => sum(ends(h)) === d).filter(h => { const bot = h.map((r, i) => i ? r.every((v, j) => v === h[i - 1][j] + 1) : true).every(x => x), top = h.every((r, i) => !i || r.every((v, j) => v === h[i - 1][j] - 1)); return bot || top; }).length; ok.equal(one, 4 * C(n - 2, d - 2)); }
const roll = J(P.ROLL); ok.deepEqual(ends(roll), [2, 2]); ok.equal(J(P.TURNS).length, 2); roll.forEach((r, i) => i && r.forEach((v, j) => ok.equal(v, roll[i - 1][j] + 1)));
/* the formula and the table */
const p8 = T.p8, F = (m, n) => p8(m, n); for (let m = 2; m <= 8; m++) for (let n = 7; n <= 14; n++) if (m >= 7) ok.equal(E[m + ',' + n][8], F(m, n)); J(T.TABLE).forEach((r, i) => r.forEach((v, j) => { ok.equal(v, F(i + 7, j + 7)); if (E[(i + 7) + ',' + (j + 7)]) ok.equal(v, E[(i + 7) + ',' + (j + 7)][8]); })); ok.equal(E['8,14'][8], 3195476);
ok.ok(E['6,6'][8] !== F(6, 6)); ok.ok(J(T.P8).every(([a, b]) => a + b <= 6)); let red = 0; for (let a = 0; a < 7; a++) for (let b = 0; b < 7; b++) if (a + b > 6 && a + b < 12) red++; ok.equal(red, 20);
/* the rest: total degree 5, from differences along every line through the grid */
const A = (m, n) => F(m, n) - 4 * C(m - 2, 6) - 4 * C(n - 2, 6), diff = (v, k) => k ? diff(v.slice(1).map((x, i) => x - v[i]), k - 1) : v; for (const [a, b] of [[1, 0], [1, 1], [2, 1], [1, 3], [3, 2]]) { const v = span(9).map(t => A(7 + a * t, 7 + b * t)); ok.ok(diff(v, 6).every(x => x === 0)); ok.ok(diff(v, 5).every(x => x !== 0)); }
const strip = m => span(7).map(i => E[m + ',' + (i + 7)][8] - 4 * C(i + 5, 6) - 4 * C(m - 2, 6)); ok.deepEqual(strip(2), J(T.STRIP)); for (let m = 2; m < 7; m++) ok.deepEqual(diff(strip(m), 6), [0]); J(T.DIFF).forEach((r, i) => ok.deepEqual(r, diff(J(T.STRIP), i)));
/* the split on 7 × 7, counted with separate marks: weights 1 and 9 for dips and peaks */
{ const m = 7, K = cols(m), at = new Map(K.map((c, i) => [c.join(''), i])), nx = K.map(c => { let r = [[]]; for (let i = 0; i < m; i++) r = r.flatMap(p => [1, 2].map(e => (c[i] + e) % 3).filter(v => !i || v !== p[i - 1]).map(v => [...p, v])); return r.map(x => at.get(x.join(''))); });
  const mark = (a, b, c) => { let lo = 0, hi = 0; for (let i = 0; i < m; i++) { const v = K[b][i], q = [K[b][i - 1], K[b][i + 1], a < 0 ? undefined : K[a][i], c < 0 ? undefined : K[c][i]].filter(x => x !== undefined).map(x => (x - v + 3) % 3); if (q.every(x => x === 1)) lo++; if (q.every(x => x === 2)) hi++; } return [lo, hi]; };
  let now = new Map(); const add = (M, a, b, lo, hi, w) => { if (lo + hi > 8) return; const k = a * 4096 + b, e = lo * 9 + hi; let t = M.get(k); if (!t) M.set(k, t = new Float64Array(81)); t[e] += w; }; K.forEach((c, a) => { if (!c[0]) nx[a].forEach(b => add(now, a, b, ...mark(-1, a, b), 1)); });
  for (let n = 3; n <= 7; n++) { const w = new Map(); now.forEach((t, k) => { const a = Math.floor(k / 4096), b = k % 4096; nx[b].forEach(c => { const [lo, hi] = mark(a, b, c); t.forEach((v, e) => v && add(w, b, c, Math.floor(e / 9) + lo, e % 9 + hi, v)); }); }); now = w; }
  const N = {}; now.forEach((t, k) => { const a = Math.floor(k / 4096), b = k % 4096, [lo, hi] = mark(a, b, -1); t.forEach((v, e) => { const x = Math.floor(e / 9) + lo, y = e % 9 + hi; if (v && x + y === 8) N[x + ',' + y] = (N[x + ',' + y] || 0) + v; }); }); J(T.SPLIT).forEach(([a, b, v]) => { ok.equal(N[a + ',' + b] || 0, v); ok.equal(N[b + ',' + a] || 0, v); }); }
ok.equal(sum(J(T.SPLIT).map(([a, b, v]) => a === b ? v : 2 * v)), 215820);
const pc = J(T.PIC), dip = J(T.DIPS); pc.forEach((r, i) => r.forEach((v, j) => ok.equal(v, Math.min(...dip.map(([a, b]) => pc[a][b] + Math.abs(a - i) + Math.abs(b - j)))))); ok.deepEqual(ends(pc)[0], dip.length);
/* the pattern of the counting machine, the walks downhill, and the terms that really appear */
const wd = J(T.WIDE); wd.forEach((r, i) => r.forEach((v, j) => { if (j) ok.equal(Math.abs(v - r[j - 1]), 1); if (i) ok.equal(Math.abs(v - wd[i - 1][j]), 1); })); ok.equal(sum(ends(wd)), 8); ok.equal(sum(J(T.FLIPS)), 8);
J(T.SLOPES).forEach(w => { w.slice(1).forEach(([i, j], q) => { ok.equal(pc[i][j], pc[w[q][0]][w[q][1]] - 1); ok.equal(Math.abs(i - w[q][0]) + Math.abs(j - w[q][1]), 1); }); ok.ok(dip.some(([a, b]) => a === w.at(-1)[0] && b === w.at(-1)[1])); });
ok.equal(J(T.REAL).length, 23); ok.equal(J(T.LEFT).length, 20); ok.equal(C(8, 6), 28); ok.equal(4 / 720, 1 / 180);
};
