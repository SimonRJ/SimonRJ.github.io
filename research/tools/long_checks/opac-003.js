// OPAC-003: cranks counted one partition at a time; the runs found by dividing.
module.exports = ({film, ok, J, sum, mod, parts}) => {
const crank = l => { let w = 0, b = 0; for (const v of l) if (v === 1) w++; if (!w) return Math.max(...l); for (const v of l) if (v > w) b++; return b - w; }, M = n => { const t = {}; for (const p of parts(n)) t[crank(p)] = (t[crank(p)] || 0) + 1; return t; }, count = a => a.reduce((o, k) => (o[k] = (o[k] || 0) + 1, o), {});
const divide = (t, step, len, n) => { const r = {...t}, c = {}; for (let k = -n; k <= n; k++) { const v = r[k] || 0; if (v) { c[k] = v; for (let i = 0; i < len; i++) r[k + i * step] = (r[k + i * step] || 0) - v; } } ok.ok(Object.values(r).every(v => !v)); return c; };
const P = film('opac-003-problem'), S = film('opac-003-solution');
ok.deepEqual(J(P.NINE), M(9)); ok.deepEqual(J(P.F14), M(14)); ok.deepEqual(J(S.NINE), M(9)); ok.deepEqual(count(P.r9), divide(M(9), 2, 5, 9)); ok.deepEqual(count(P.r14), divide(M(14), 2, 5, 14)); ok.equal(P.r14.length, 27); ok.deepEqual(J(P.r9), [-9, -6, -5, -3, -2, 1]); ok.deepEqual(J(S.START), divide(M(9), 2, 5, 9));
ok.equal(crank(P.SHOW[0]), -2); ok.equal(P.SHOW[1], -2); ok.equal(crank([5, 4]), 5); ok.deepEqual(J(P.FOUR).map(x => crank(x[0])), [-4, -2, 0, 2, 4]); for (const [l, r, c] of P.SIX) { ok.equal(r, l[0] - l.length); ok.equal(c, crank(l)); }
const at = (k, h) => J(P.SIX).filter(x => mod(x[k], 11) === h).length; ok.deepEqual([1, 10].map(h => at(1, h)), [2, 2]); ok.deepEqual([4, 7].map(h => at(1, h)), [0, 0]); for (let h = 0; h < 11; h++) ok.equal(at(2, h), 1);
for (const n of [4, 9, 14, 19, 24]) { const t = M(n), b = r => sum(Object.keys(t).filter(m => mod(+m, 10) === r).map(m => t[m])); for (const p of [0, 1]) for (let h = 1; h < 5; h++) ok.equal(b(p + 2 * h), b(p)); divide(t, 2, 5, n); }
for (const n of [6, 17, 28]) ok.equal(parts(n).length, {6: 11, 17: 297, 28: 3718}[n]);
const C = [1, 1, 1, 1, 1], D = [1, -1, 1, -1, 1], q = Array(9).fill(0); C.forEach((a, i) => D.forEach((b, j) => { q[i + j] += a * b; })); ok.deepEqual(q, [1, 0, 1, 0, 1, 0, 1, 0, 1]);
ok.deepEqual(J(S.EULER), [0, 1, -1, 2, -2, 3, -3].map(i => i * (3 * i - 1) / 2).sort((a, b) => a - b)); for (let i = -20; i < 20; i++) ok.ok(mod(i * (3 * i - 1) / 2, 5) < 3); for (let j = 0; j < 40; j++) { const r = j * (j + 1) / 2 % 5; ok.ok([0, 1, 3].includes(r)); ok.equal(r === 3, j % 5 === 2); }
{ const p = [1]; for (let i = 1; i < 60; i++) p[i] = 0; for (let k = 1; k < 45; k++) for (let i = k; i < 60; i++) p[i] += p[i - k]; ok.equal(sum(Object.values(S.BIG)), p[44]); for (let m = 0; m <= 42; m++) ok.ok(S.BIG[m] >= S.BIG[m + 1]); ok.equal(S.BIG[44], 1); ok.equal(S.BIG[43], 0); }
// The rebuilt problem film: equal bowls, the parade of shapes, the four sizes for the comb.
for (const [m, n, p] of P.DEAL) { ok.equal(parts(n).length, p); ok.equal(p % m, 0); } for (const [l, c] of P.PARADE) { ok.equal(sum(l), 9); ok.equal(c, crank(l)); } for (const [n, r] of P.SIZES) ok.equal(5 * r, parts(n).length);
// The rebuilt solution film: the hill of the even cranks of 19 and the starts of its runs.
{ const t = M(19), e = {}; for (const [m, v] of Object.entries(t)) if (mod(+m, 2) === 0) e[m / 2] = v; ok.deepEqual(J(S.EVEN), e); for (let m = 0; m < 9; m++) ok.ok((e[m] || 0) >= (e[m + 1] || 0)); ok.deepEqual(count(J(S.E19)), divide(e, 1, 5, 9)); const b = count(J(S.E19)); for (const m of Object.keys(b)) ok.equal(b[m], b[-4 - m]); }
};
