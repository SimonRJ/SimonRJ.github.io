// Other-19: self-avoiding walks. Counts come from layers of (visited set, end point), merged by shape, not from the film’s own search.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-19-problem'), same = (a, b) => ok.deepEqual(J(a), J(b));
/* meet in the middle: join two half walks at the centre when they share only the centre */
const half = (n, next, start) => { let L = [[start]]; for (let i = 0; i < n; i++) L = L.flatMap(w => next(w[w.length - 1]).filter(p => !w.includes(p)).map(p => [...w, p])); return L; };
const sq = p => [p + 1, p - 1, p + 1000, p - 1000], C = span(9).map(n => half(n, sq, 0));
const join = (a, b) => { const A = C[a].map(w => w.slice(1)), B = C[b].map(w => new Set(w.slice(1))); let c = 0; A.forEach(w => B.forEach(v => { if (w.every(p => !v.has(p))) c++; })); return c; };
const known = [1, 4, 12, 36, 100, 284, 780, 2172, 5916, 16268, 44100, 120292, 324932, 881500, 2374444]; same(P.COUNTS, known); span(9).forEach(n => ok.equal(C[n].length, known[n])); ok.equal(join(4, 5), known[9]); ok.equal(join(5, 5), known[10]); ok.equal(join(5, 6), known[11]);
const code = w => J(w).map(([x, y]) => x - w[0][0] + 1000 * (y - w[0][1])), good = w => { const c = code(w); return new Set(c).size === c.length && c.every((p, i) => !i || sq(c[i - 1]).includes(p)); };
same([...J(P.FOUR)].map(w => String(code(w))).sort(), C[4].map(String).sort()); ok.equal(P.LOOPS.length, 8); same([...J(P.LOOPS)].map(w => String(code(w))).sort(), C[3].filter(w => sq(w[3]).includes(0)).map(String).sort()); ok.equal(36 * 3 - 8, 100);
[P.LONG, P.TRAP, P.OPEN, P.WHOLE, P.PARTA, P.PARTB, P.CHAIN].forEach(w => ok.ok(good(w))); ok.ok(!good(P.CLASH)); same(P.CLASH[5], [1, 0]); ok.ok(J(P.PARTA).some(p => p[0] === 1 && p[1] === 0)); ok.equal(P.WHOLE.length - 1, 8); ok.ok(good(J(P.WHOLE).slice(0, 5)) && good(J(P.WHOLE).slice(4)));
ok.ok(J(P.LONG).every(([x, y]) => x >= -2 && x <= 5 && y >= -3 && y <= 3)); [[P.TRAP, 0], [P.OPEN, 3]].forEach(([w, f]) => { const c = code(w); ok.equal(c.length, 14); ok.equal(sq(c[13]).filter(p => !c.includes(p)).length, f); ok.equal(P.free(w).length, f); });
/* the cutting rule, and the factor per step */
for (let m = 1; m < 14; m++) for (let n = 1; m + n < 15; n++) ok.ok(known[m + n] <= known[m] * known[n]); ok.equal(known[4] ** 2, 10000); for (let n = 2; n < 15; n++) { ok.ok(known[n] <= 3 * known[n - 1]); ok.ok(known[n] ** (1 / n) < known[n - 1] ** (1 / (n - 1)) && known[n] ** (1 / n) > P.MU); }
ok.ok(P.LOW < P.MU && P.MU < P.NEW && P.NEW < P.OLD); ok.ok(Math.abs(P.HONEY ** 2 - 2 - Math.sqrt(2)) < 1e-12); ok.equal(P.HONEY.toFixed(3), '1.848'); ok.equal(P.POWER, 11 / 32);
J(P.FACTOR).forEach((f, n) => { ok.ok(Math.abs(f * P.MU ** n / known[n] - 1) < 1e-9); if (n > 7) ok.ok(Math.abs(P.FIT * n ** (11 / 32) / f - 1) < .025); });
/* 79 steps */
const big = BigInt(P.STEPS79); ok.equal(P.STEPS79.length, 35); ok.ok(Number(big) > P.MU ** 79 && Number(big) / P.MU ** 79 / 79 ** (11 / 32) < 1.19 && Number(big) / P.MU ** 79 / 79 ** (11 / 32) > 1.17); ok.ok(Number(big / 10n ** 9n / 31557600n) > 1e17); ok.equal(big % 4n, 0n);
/* honeycomb: corners on a hexagon grid by real coordinates */
const xy = ([i, j]) => [i * Math.sqrt(3) / 2, 1.5 * j + ((i + j) % 2 === 0 ? .25 : -.25)], H = J(P.HEXWALK); ok.equal(new Set(H.map(String)).size, H.length); H.slice(1).forEach((p, i) => { const a = xy(p), b = xy(H[i]); ok.ok(Math.abs(Math.hypot(a[0] - b[0], a[1] - b[1]) - 1) < 1e-9); }); ok.ok(H.every(([i, j]) => Math.abs(i) <= 6 && j >= -3 && j <= 2));
};
