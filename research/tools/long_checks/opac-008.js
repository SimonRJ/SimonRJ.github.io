// OPAC-008: the ring worked out by adding strips of squares, and the size of each layer found as the rank of all products of the tools.
module.exports = ({film, ok, J, sum}) => {
const P = film('opac-008-problem'), S = film('opac-008-solution'), key = l => l.join(','), size = l => sum(l);
const shapes = (k, l) => { let all = [[]]; for (let r = 0; r < k; r++) all = all.flatMap(a => Array.from({length: (r ? a[r - 1] : l) + 1}, (_, v) => [...a, v])); return all; };
const column = (lam, m, l) => { let out = [[]]; for (const v of lam) out = out.flatMap(a => [[...a, v], [...a, v + 1]]); return out.filter(a => sum(a) === sum(lam) + m && a[0] <= l && a.every((v, i) => !i || a[i - 1] >= v)); };
const rank = rows => { rows = rows.map(r => r.slice()); let r = 0; const n = rows[0]?.length || 0; for (let c = 0; c < n; c++) { const p = rows.findIndex((w, i) => i >= r && Math.abs(w[c]) > 1e-9); if (p < 0) continue; [rows[r], rows[p]] = [rows[p], rows[r]]; for (let i = r + 1; i < rows.length; i++) { const f = rows[i][c] / rows[r][c]; if (f) for (let j = c; j < n; j++) rows[i][j] -= f * rows[r][j]; } r++; } return r; };
function layers(k, l) {
  const all = shapes(k, l), by = n => all.filter(a => size(a) === n), dims = m => { const memo = {}; const words = (n, top) => { if (!n) return [{[key(Array(k).fill(0))]: 1}]; const id = n + '/' + top; return memo[id] ??= Array.from({length: Math.min(top, n)}, (_, i) => i + 1).flatMap(t => words(n - t, t).map(v => { const w = {}; for (const a in v) for (const b of column(a.split(',').map(Number), t, l)) w[key(b)] = (w[key(b)] || 0) + v[a]; return w; })); }; return Array.from({length: k * l + 1}, (_, n) => { const base = by(n).map(key), ws = m ? words(n, m) : n ? [] : words(0, 0); return ws.length ? rank(ws.map(w => base.map(b => w[b] || 0))) : 0; }); };
  const d = Array.from({length: k + 1}, (_, m) => dims(m)); return [Array.from({length: k * l + 1}, (_, n) => by(n).length), d.slice(1).map((r, i) => r.map((v, n) => v - d[i][n]))];
}
ok.deepEqual(J(P.A), layers(2, 2)); ok.deepEqual(J(P.B), layers(2, 3)); ok.deepEqual(J(P.D), layers(3, 3)); ok.deepEqual(J(S.T), layers(3, 3)[1]); ok.deepEqual(J(S.SIZE), layers(3, 3)[0]);
ok.deepEqual(J(P.D)[1].map(sum), [9, 9, 1]); ok.deepEqual(J(P.A)[1].map(sum), [4, 1]); ok.deepEqual(J(P.B)[1].map(sum), [6, 3]); ok.deepEqual(J(P.D)[1][1].slice(2, 8), [1, 1, 2, 2, 2, 1]); ok.deepEqual(J(S.groups), [1, 9, 9, 1]);
{ const sq = a => { let r = 0; while (r < 3 && a.slice(0, r + 1).every(v => v >= r + 1)) r++; return r; }, all = shapes(3, 3); for (let r = 0; r < 4; r++) ok.deepEqual(J(S.H)[r], Array.from({length: 10}, (_, n) => all.filter(a => size(a) === n && sq(a) < r).length)); }
// One square four times in the 2 × 2 box, and the two rules as products of columns.
let v = {'0,0': 1}; for (let i = 0; i < 4; i++) { const w = {}; for (const a in v) for (const b of column(a.split(',').map(Number), 1, 2)) w[key(b)] = (w[key(b)] || 0) + v[a]; v = w; } ok.deepEqual(v, {'2,2': 2});
const mul = (...ts) => ts.reduce((v, t) => { const w = {}; for (const a in v) for (const b of column(a.split(',').map(Number), t, 2)) w[key(b)] = (w[key(b)] || 0) + v[a]; return w; }, {'0,0': 1}), mixed = l => { const o = {}; for (const [c, w] of l) for (const a in w) o[a] = (o[a] || 0) + c * w[a]; return Object.fromEntries(Object.entries(o).filter(e => e[1])); };
ok.deepEqual(mixed([[1, mul(1, 1)], [-1, mul(2)]]), {'2,0': 1}); ok.deepEqual(mixed([[1, mul(1, 1, 1)], [-2, mul(1, 2)]]), {}); ok.deepEqual(mixed([[1, mul(2, 2)], [-3, mul(1, 1, 2)], [1, mul(1, 1, 1, 1)]]), {});
// The four blue lines each meet both gold lines, which are the only two lines that do.
const [p0, p1] = P.P, [q0, q1] = P.Q, on = (x, a, b) => { const d = b.map((v, i) => v - a[i]), e = x.map((v, i) => v - a[i]); return Math.hypot(d[1] * e[2] - d[2] * e[1], d[2] * e[0] - d[0] * e[2], d[0] * e[1] - d[1] * e[0]) < 1e-9; };
for (const [a, b] of P.FOURS) { ok.ok(on(a, p0, p1)); ok.ok(on(b, q0, q1)); }
const plu = (a, b) => { const A = [...a, 1], B = [...b, 1], o = []; for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) o.push(A[i] * B[j] - A[j] * B[i]); return o; }; ok.equal(rank(P.FOURS.map(([a, b]) => plu(a, b))), 4);
// The rebuilt problem film: three bars make layer 2 of the 3 by 3 box; the growing boxes, small ones by rank and all by their totals.
{ const h = Array(10).fill(0); for (const b of J(P.BARS)) for (let i = 0; i < 3; i++) h[b + i]++; ok.deepEqual(h, J(P.D)[1][1]); const C = (a, b) => b ? C(a - 1, b - 1) * a / b : 1; for (const [k, l, size, L] of J(P.TOUR)) { ok.equal(size.length, k * l + 1); size.forEach((v, n) => ok.equal(v, (n ? 0 : 1) + sum(L.map(r => r[n])))); L.forEach((r, i) => ok.equal(sum(r), C(k, i + 1) * C(l, i + 1))); if (k < 4 && l < 4) ok.deepEqual([size, L], layers(k, l)); } }
ok.deepEqual(J(S.STEP).slice(0, 6), [1, 1, 2, 2, 2, 1]); ok.deepEqual([0, 0, ...J(S.STEP)].slice(0, 10), J(P.D)[1][1]);
};
