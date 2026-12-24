// Other-03: the character table worked out from a determinant formula instead of strips; hooks, cores, zeros and minus signs counted again.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-03-problem'), T = film('other-03-partial'), near = (a, b, e = 1e-9) => ok.ok(Math.abs(a - b) <= e * Math.max(1, Math.abs(b)), a + ' ' + b);
const parts = (n, m = n) => n ? span(Math.min(n, m)).flatMap(i => parts(n - i - 1, i + 1).map(r => [i + 1, ...r])) : [[]], same = (a, b) => ok.deepEqual(J(a), J(b));
// Frobenius: the entry is a coefficient of (product of differences) x (product of power sums). Carried as signed exponent lists; mu one part at a time.
const row = lam => { const L = lam.length, start = {}, goal = lam.map((v, i) => v + L - 1 - i); const run = mu => { let now = new Map([[goal.join(), 1]]); for (const k of mu) { const next = new Map(); for (const [key, c] of now) { const e = key.split(',').map(Number); span(L).forEach(i => { if (e[i] < k) return; const f = e.slice(); f[i] -= k; if (new Set(f).size < L) return; let sg = 1; const q = f.slice(); for (let a = 0; a < L; a++) for (let b = a + 1; b < L; b++) if (q[a] < q[b]) sg = -sg; q.sort((x, y) => y - x); const w = q.join(); next.set(w, (next.get(w) || 0) + sg * c); }); } now = next; } return now.get(span(L).reverse().join()) || 0; }; return run; };
const rowOf = (lam, cols) => cols.map(row(lam));
/* the table for 4 squares */
const cols = J(P.COLS); ok.deepEqual(cols.map(S).sort(), parts(4).map(S).sort()); same(P.T, J(P.PART).map(l => rowOf(l, cols)));
// rows and columns of a true character table: shuffles counted by their loops
const size = m => { const f = {}; m.forEach(v => { f[v] = (f[v] || 0) + 1; }); let z = 1; for (const v in f) { z *= v ** f[v]; for (let i = 2; i <= f[v]; i++) z *= i; } return z; }, tab = J(P.T);
tab.forEach((a, i) => tab.forEach((b, j) => near(sum(cols.map((m, k) => a[k] * b[k] / size(m))), +(i === j)))); near(sum(cols.map(m => 24 / size(m))), 24);
cols.forEach((m, j) => { const fixed = m.filter(v => v === 1).length; ok.equal(tab[1][j], fixed - 1); ok.equal(P.ones(m), fixed); ok.equal(tab[4][j], (-1) ** (4 - m.length)); }); ok.deepEqual(J(P.PART)[1], [3, 1]); ok.deepEqual(J(P.PART)[2], [2, 2]); ok.equal(tab[2][2], 2); ok.equal(tab[1][4], -1); ok.equal(tab[2][4], 0);
same(P.WAYS.map(w => w.reduce((a, b) => a * b)), [1, 1]); ok.deepEqual(J(P.WAYS).map(w => w[0]).sort(), [-1, 1]); ok.equal(P.CORNER, -1);
/* counts of partitions, the sign row, whole small tables */
const count = (n, keep = () => 1) => { let a = Array(n + 1).fill(0); a[0] = 1; for (let k = 1; k <= n; k++) if (keep(k)) a = a.map((_, i) => { let t = 0; for (let j = i; j >= 0; j -= k) t += a[j]; return t; }); return a; };
const p = count(1000); span(101).forEach(n => ok.equal(P.P[n], p[n])); ok.equal(p[10] ** 2, 1764); ok.equal(p[44] ** 2, 75175 ** 2); ok.equal((p[100] ** 2 / 1e16).toFixed(1), '3.6'); ok.equal(p[112], P.HOOK[4]); ok.equal(P.HOOK[1] + P.HOOK[2], 112); ok.ok(P.HOOK[3] * 2 > P.HOOK[4]); ok.equal((100 * P.HOOK[3] / P.HOOK[4]).toFixed(2), '50.05');
const zeros = Object.fromEntries(J(P.ZERO)), sign = Object.fromEntries(J(P.SIGN));
for (let n = 4; n <= 11; n++) { const all = parts(n), t = all.map(l => rowOf(l, all)), neg = t.map(r => r.filter(v => v < 0).length), nil = t.map(r => r.filter(v => !v).length), s = all.findIndex(l => l.length === n); ok.equal(neg[s], Math.max(...neg)); near(neg[s] / all.length, sign[n]); ok.equal(Math.max(...nil), zeros[n]); t.forEach((r, i) => ok.ok(r[s] > 0)); }
for (let n = 4; n <= 44; n++) { let even = 0; ok.ok(sign[n] < .5); if (n < 27) { parts(n).forEach(m => { if ((n - m.length) % 2) even++; }); near(even / p[n], sign[n]); } }
// the best rows for zeros, read off again: staircases vanish on every column with an even part, and the listed rows give these counts
const STAIRS = {15: 5, 21: 6, 28: 7}; for (const n in STAIRS) { const l = span(STAIRS[n]).map(i => STAIRS[n] - i), r = row(l); let z = 0; for (const m of parts(+n)) if (m.some(v => v % 2 === 0) || !r(m)) z++; ok.equal(z, zeros[n]); } { const r = row([6, 6, 2, 2, 2, 2]); ok.equal(parts(20).filter(m => !r(m)).length, zeros[20]); }
// all tables up to 19 squares: every column grows out of a smaller one by adding strips
{ const add = {}, grown = (key, k) => add[key + '|' + k] ??= (() => { const l = key ? key.split(',').map(Number) : [], L = l.length + k, b = [...l, ...Array(k).fill(0)].map((v, i) => v + L - 1 - i); return b.filter(x => !b.includes(x + k)).map(x => [b.map(q => q === x ? x + k : q).sort((u, v) => v - u).map((v, i) => v - (L - 1 - i)).filter(v => v).join(), b.filter(q => q > x && q < x + k).length % 2 ? -1 : 1]); })(), full = span(20).map(() => ({})); (function go(n, vec, low) { if (n) for (const [k, v] of vec) if (v) full[n][k] = (full[n][k] || 0) + 1; for (let k = low; n + k < 20; k++) { const w = new Map(); for (const [key, v] of vec) if (v) for (const [q, sg] of grown(key, k)) w.set(q, (w.get(q) || 0) + sg * v); go(n + k, w, k); } })(0, new Map([['', 1]]), 1); for (let n = 4; n < 20; n++) ok.equal(p[n] - Math.min(...Object.values(full[n])), zeros[n]); }
[10, 15, 21, 28].forEach(n => ok.ok(zeros[n] / p[n] > zeros[n - 1] / p[n - 1] && zeros[n] / p[n] > zeros[n + 1] / p[n + 1])); near(1 - Math.exp(-T.DIAL), P.LIMIT);
near(P.LIMIT, .55993458, 1e-7); near(T.LIMIT, P.LIMIT);
/* hooks and cores */
const strips = (l, t) => { const L = l.length + t, b = [...l, ...Array(t).fill(0)].map((v, i) => v + L - 1 - i); return b.filter(x => x >= t && !b.includes(x - t)).length; };
same(T.HOOKS, [[5, 3, 1], [3, 1], [1]]); [1, 2, 3, 4, 5, 6].forEach(t => ok.equal(strips([3, 2, 1], t), J(T.HOOKS).flat().filter(h => h === t).length)); J(T.GALLERY).forEach((l, i) => { ok.equal(sum(l), i + 1); [4, 8, 12].forEach(t => ok.equal(strips(l, t), 0)); }); for (let n = 1; n <= 30; n++) ok.ok(parts(n).some(l => !strips(l, 4)));
same(T.NOCORE, [[2, 2, false], [3, 3, false]]); ok.ok(parts(2).every(l => strips(l, 2))); ok.ok(parts(3).every(l => strips(l, 3)));
const six = J(T.COL6); ok.equal(six.length, 11); ok.ok(J(T.ROW6).every((v, i) => v === row([3, 2, 1])(six[i]))); ok.equal(J(T.ROW6).filter(v => !v).length, 7); six.forEach((m, i) => { if (m.includes(4)) ok.equal(T.ROW6[i], 0); });
for (let n = 4; n <= 14; n++) for (const l of parts(n)) if (!strips(l, 4)) { const r = row(l); for (const m of parts(n)) if (m.some(v => v % 4 === 0)) ok.equal(r(m), 0); }
/* shares of columns */
const free = count(200, k => k % 4); J(T.SIZES).forEach((n, i) => near(T.WITH4[i], 1 - free[n] / p[n])); ok.equal(Math.round(p[200] / free[200]), 32); near(parts(20).filter(m => m.some(v => v % 4 === 0)).length / p[20], T.WITH4[1]);
same(T.ONE, cols.map((_, j) => tab[1][j])); same(T.PLAIN, cols); J(T.BARS).forEach((v, j) => near(v, (p[1000 - j] - p[999 - j]) / p[1000], 1e-6)); near(T.CUT, .64 * Math.sqrt(1000)); near(T.CAUGHT, 1 - p[1000 - 21] / p[1000], 1e-6); near(T.EDGE, 1 - Math.exp(-1)); same(T.HOOK, P.HOOK);
};
