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
const D = layers(3, 3);
ok.deepEqual(J(P.A), layers(2, 2)); ok.deepEqual(J(P.B), layers(2, 3)); ok.deepEqual(J(P.D), D); ok.deepEqual(J(S.L), D[1]); ok.deepEqual(J(S.SIZE), D[0]);
ok.deepEqual(D[1].map(sum), [9, 9, 1]); ok.deepEqual(J(P.A)[1], [[0, 1, 1, 1, 1], [0, 0, 1, 0, 0]]); ok.deepEqual(D[1][1], [0, 0, 1, 1, 2, 2, 2, 1, 0, 0]); ok.deepEqual(D[1][2], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]);
// The shapes that do not contain a square with 4 − m rows and columns: 1, 10 and 19 of them. Then the layers from the top down.
const has = (a, r, c) => a.length >= r && a[r - 1] >= c, hist = (L, N) => Array.from({length: N + 1}, (_, n) => L.filter(a => size(a) === n).length);
{ const all = shapes(3, 3), H = [3, 2, 1].map(r => hist(all.filter(a => !has(a, r, r)), 9)); ok.deepEqual(J(S.H), H.slice().map((_, i) => H[i])); ok.deepEqual(H.map(sum), [19, 10, 1]); ok.deepEqual(H[1], [1, 1, 2, 3, 2, 1, 0, 0, 0, 0]); ok.deepEqual(J(S.REST2).slice(0, 6), [1, 1, 2, 2, 2, 1]); ok.deepEqual([0, ...J(S.REST1)].slice(0, 10), D[1][0]); ok.equal(J(S.HOOKS).length, 10); }
// Polynomials in q.
const mulq = (a, b) => { const o = Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => { o[i + j] += x * y; })); return o; }, up = (a, n) => [...Array(n).fill(0), ...a], add = (a, b, c = 1) => Array.from({length: Math.max(a.length, b.length)}, (_, i) => (a[i] || 0) + c * (b[i] || 0)), trim = a => { a = a.slice(); while (a.length && !a.at(-1)) a.pop(); return a; }, gauss = (n, r) => r < 0 || r > n ? [] : hist(shapes(r, n - r), r * (n - r));
const formula = (k, l, m) => { let s = []; for (let j = 0; j <= k - m; j++) s = add(s, up(j ? gauss(m + j - 1, j) : [1], j * (l - m + 1))); return up(mulq(gauss(l, m), s), m); };
// For boxes up to 4 by 5: counts with and without the rectangle, the step from m + 1 to m, and the formula from the top layer down. Small boxes also by rank.
for (let k = 1; k <= 4; k++) for (let l = k; l <= 5; l++) { const all = shapes(k, l), H = {}, F = {}; for (let m = 1; m <= k; m++) H[m] = hist(all.filter(a => !has(a, k - m + 1, l - m + 1)), k * l); for (let m = k; m; m--) { if (m < k) ok.deepEqual(trim(add(H[m], H[m + 1], -1)), trim(up(mulq(gauss(k, m), gauss(l, m)), (k - m) * (l - m)))); let rest = H[m]; for (let i = m + 1; i <= k; i++) rest = add(rest, F[i], -1); F[m] = up(rest, m); ok.deepEqual(trim(F[m]), trim(formula(k, l, m))); } if (k * l <= 12 && k < 4) { const L = layers(k, l)[1]; for (let m = 1; m <= k; m++) ok.deepEqual(trim(L[m - 1]), trim(F[m])); } }
ok.deepEqual([1, 2, 3].map(m => sum(formula(3, 4, m))), [12, 18, 4]);
// The shape 5, 4, 3, 1 of step 6: it contains 2 rows and 3 columns, but not 3 rows and 4 columns.
ok.ok(has([5, 4, 3, 1], 2, 3) && !has([5, 4, 3, 1], 3, 4));
// Products in a box, as sums of shapes.
const mul = (l, ...ts) => ts.reduce((v, t) => { const w = {}; for (const a in v) for (const b of column(a.split(',').map(Number), t, l)) w[key(b)] = (w[key(b)] || 0) + v[a]; return w; }, {[Array(l).fill(0).join()]: 1}), mixed = L => { const o = {}; for (const [c, w] of L) for (const a in w) o[a] = (o[a] || 0) + c * w[a]; return Object.fromEntries(Object.entries(o).filter(e => e[1])); };
ok.deepEqual(mul(2, 1, 1, 1, 1), {'2,2': 2}); ok.deepEqual(mul(2, 1, 1), {'2,0': 1, '1,1': 1}); ok.deepEqual(mul(2, 1, 1, 1), {'2,1': 2}); ok.deepEqual(mul(2, 1, 2), {'2,1': 1}); ok.deepEqual(mul(2, 2, 2), {'2,2': 1});
ok.deepEqual(mixed([[1, mul(2, 1, 1)], [-1, mul(2, 2)]]), {'2,0': 1}); ok.deepEqual(mixed([[1, mul(2, 1, 1, 1)], [-2, mul(2, 1, 2)]]), {}); ok.deepEqual(mixed([[1, mul(2, 2, 2)], [-3, mul(2, 1, 1, 2)], [1, mul(2, 1, 1, 1, 1)]]), {});
// Products of size 3 in the 3 by 3 box: s1³ = s3 + 2 s21 + s111 and s1 s2 = s3 + s21, with s2 = c1² − c2.
ok.deepEqual(J(P.POWER)[3], {'3': 1, '2,1': 2, '1,1,1': 1}); ok.deepEqual(mul(3, 1, 1, 1), {'3,0,0': 1, '2,1,0': 2, '1,1,1': 1}); ok.deepEqual(mixed([[1, mul(3, 1, 1, 1)], [-1, mul(3, 1, 2)]]), {'3,0,0': 1, '2,1,0': 1});
// The four blue lines each meet both red lines, and these are the only two lines that do.
const [p0, p1] = P.P, [q0, q1] = P.Q, on = (x, a, b) => { const d = b.map((v, i) => v - a[i]), e = x.map((v, i) => v - a[i]); return Math.hypot(d[1] * e[2] - d[2] * e[1], d[2] * e[0] - d[0] * e[2], d[0] * e[1] - d[1] * e[0]) < 1e-9; };
for (const [a, b] of P.FOURS) { ok.ok(on(a, p0, p1)); ok.ok(on(b, q0, q1)); }
const plu = (a, b) => { const A = [...a, 1], B = [...b, 1], o = []; for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) o.push(A[i] * B[j] - A[j] * B[i]); return o; }; ok.equal(rank(P.FOURS.map(([a, b]) => plu(a, b))), 4);
// Three bars make layer 2 of the 3 by 3 box, and the towers of the larger boxes.
{ const h = Array(10).fill(0); for (const b of J(P.BARS)) for (let i = 0; i < 3; i++) h[b + i]++; ok.deepEqual(h, D[1][1]); for (const [k, l, s, L] of J(P.TOUR)) { ok.deepEqual(s, hist(shapes(k, l), k * l)); s.forEach((v, n) => ok.equal(v, (n ? 0 : 1) + sum(L.map(r => r[n])))); L.forEach((r, i) => ok.deepEqual(trim(r), trim(formula(k, l, i + 1)))); } }
};
