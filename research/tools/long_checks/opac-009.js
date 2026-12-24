// OPAC-009: the products as polynomials, clashes from White's definition, and the corners found by looking for mixtures.
module.exports = ({film, ok, J, sum}) => {
const P = film('opac-009-problem'), S = film('opac-009-solution');
const h = (l, i) => i < 0 ? 0 : i === 0 ? 1 : l[i] || 0, val = (l, m) => m.length < 2 ? h(l, m[0]) : h(l, m[0]) * h(l, m[1]) - h(l, m[0] + 1) * h(l, m[1] - 1), all = (l, A) => A.reduce((v, m) => v * val(l, m), 1);
for (const [m, v] of P.vals) ok.equal(v, val(J(P.PAS), m)); for (let k = 1; k < 4; k++) ok.ok(P.PAS[k] ** 2 >= P.PAS[k - 1] * P.PAS[k + 1]); ok.equal(P.DENT[2] ** 2 - P.DENT[1] * P.DENT[3], -16);
const inter = (x, y) => { const one = (l, m) => (l.length === 2 && m.length === 2 && l[0] > m[0] && m[0] >= l[1] && l[1] > m[1]) || (l.length === 2 && m.length === 1 && l[0] > l[1] && l[0] >= m[0] && m[0] >= l[1]) || (l.length === 1 && m.length === 1); return one(x, y) || one(y, x); };
const nest = A => { for (let i = 0; i < A.length; i++) for (let j = 0; j < i; j++) if (inter(A[i], A[j])) return false; return true; };
const gens = []; for (let a = 1; a <= 8; a++) { gens.push([a]); for (let b = 1; b <= a; b++) gens.push([a, b]); } const make = (n, from = 0) => n ? gens.flatMap((m, i) => i < from || sum(m) > n ? [] : make(n - sum(m), i).map(r => [m, ...r])) : [[]];
ok.deepEqual(J(P.COUNT), [1, 2, 3, 4, 5, 6, 7, 8].map(n => { const c = make(n); return [c.length, c.filter(nest).length]; })); ok.equal(P.FOUR.length, 11); for (const [A, y] of J(P.FOUR)) ok.equal(y, nest(A)); ok.deepEqual(P.COUNT[7].slice(), [102, 28]);
ok.deepEqual([[[6, 1], [4, 2]], [[5, 3], [4, 2]], [[6, 5], [3], [2, 1]], [[3, 1], [3, 1]], [[6, 1], [6, 1], [5, 4], [2, 2], [2, 2]], [[5, 1], [5, 1], [4, 3], [2, 2]]].map(nest), [true, false, true, true, true, true]);
// Rules, tried on many random lists: total 3, the six mixtures of total 4, and the swap of ends.
let seed = 7; const rnd = () => (seed = seed * 16807 % 2147483647) % 23 - 11; for (let q = 0; q < 200; q++) { const l = [1, ...Array.from({length: 9}, rnd)], s = (a, b) => val(l, b === undefined ? [a] : [a, b]);
  ok.equal(s(2) * s(1), s(3) + s(2, 1)); ok.equal(s(1) ** 3, s(3) + s(2, 1) + s(1) * s(1, 1)); ok.equal(s(4, 2) * s(3, 1), s(4, 4) * s(1, 1) + s(4, 1) * s(3, 2));
  const [a, b, c, d, e] = [s(4), s(3, 1), s(2, 2), s(2) * s(1, 1), s(1, 1) ** 2]; ok.equal(s(3) * s(1), a + b); ok.equal(s(2) ** 2, a + b + c); ok.equal(s(1) * s(2, 1), c + d - 0 * e); ok.equal(s(2) * s(1) ** 2, a + b + c + d); ok.equal(s(1) ** 2 * s(1, 1), d + e); ok.equal(s(1) ** 4, a + b + c + 2 * d + e); }
const F = J(S.FLAT); ok.deepEqual(F, [1, 4, 8, 16, 32, 32]); ok.ok(J(S.inside).every(v => v === 0)); for (const [m, v] of S.outside) { ok.equal(v, val([...F, 32], m)); ok.ok(v > 0); } ok.equal(S.IN[1], 0); ok.equal(S.OUT[1], 4096); ok.equal(val(F, [4, 1]), 96); ok.deepEqual([val(F, [4, 3]), val(F, [2, 1])], [256, 16]);
for (const [t, a, b] of S.NEAR) { const l = [1, 2 + t, 2 * (2 + t), 2 * (2 + t) * (2 - t)]; ok.ok(Math.abs(a - (4 * t * (2 + t)) ** 2) < 1e-9); ok.ok(Math.abs(b - 4 * t * (2 + t) * l[3]) < 1e-9); } ok.ok(S.NEAR[2][2] / S.NEAR[2][1] > 90);
for (const A of [S.DOT, S.RIVAL]) { ok.ok(nest(J(A))); ok.equal(sum(J(A).flat()), 15); } for (let x = 1; x < 6; x++) for (let y = x; y < 6; y++) { const n = A => J(A).filter(m => m.length === 2 && m[1] >= x && m[0] <= y).length; ok.ok(n(S.RIVAL) >= n(S.DOT)); }
ok.deepEqual([0, 1, 2, 3, 4].map(v => J(P.LAND).filter(x => x === v).length), J(P.PAS));
ok.deepEqual(J(S.ADD), [[5, 9, 12, 14, 15], [4, 8, 12, 14, 15]]);
};
