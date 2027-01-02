// Other-15: sets become numbers with one bit per point. A colouring is good when no set lies inside the red points or inside the blue points.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-15-problem'), same = (a, b) => ok.deepEqual(J(a), J(b)), bits = e => e.reduce((m, i) => m | 1 << i, 0), size = m => { let c = 0; while (m) { m &= m - 1; c++; } return c; }, works = (F, red, n) => F.every(e => e & red && e & ~red & (1 << n) - 1), can = (F, n) => span(1 << n).some(r => works(F, r, n)), all = (n, k) => span(1 << n).filter(m => size(m) === k);
const F = l => { const f = J(l).map(bits); ok.equal(new Set(f).size, f.length); return f; }, col = c => J(c).reduce((m, v, i) => m | v << i, 0);
/* pairs */
ok.ok(!can(F(P.TRI), 3)); ok.ok(can(F(P.PATH), 3)); ok.ok(can(F(P.TWO), 4)); ok.ok(works(F(P.PATH), 0b010, 3)); ok.ok(works(F(P.TWO), 0b0101, 4)); all(4, 2).forEach((a, i, l) => l.slice(0, i).forEach(b => ok.ok(can([a, b], 4))));
/* the pictures with sets of three */
ok.ok(works(F(P.FOUR), col(P.FINE), 6)); const FANO = F(P.FANO); ok.equal(FANO.length, 7); FANO.forEach((a, i) => { ok.equal(size(a), 3); FANO.slice(0, i).forEach(b => ok.equal(size(a & b), 1)); }); ok.ok(!can(FANO, 7)); ok.equal(P.FEW, 1); same(J(P.FANO).filter(e => !J(P.FOUR).map(S).includes(S(e))).length, 3);
/* six sets of three: on six points every choice of six sets can be coloured; with more points two points never meet and can be glued */
{ const T = all(6, 3), bad = span(64).map(r => { let lo = 0; T.forEach((e, i) => { if (!(e & r) || !(e & ~r & 63)) lo |= 1 << i; }); return lo; }); let n = 0; (function go(i, k, m) { if (k === 6) { n++; ok.ok(bad.some(b => !(b & m))); return; } for (; i < 20; i++) go(i + 1, k + 1, m | 1 << i); })(0, 0, 0); ok.equal(n, 38760); }
{ const six = F(P.SIX), met = new Set(); J(P.SIX).forEach(e => { ok.equal(e.length, 3); e.forEach(a => e.forEach(b => { if (a < b) met.add(a + ',' + b); })); }); ok.ok(met.size <= 18 && 7 * 6 / 2 === 21); ok.ok(!met.has('5,6')); same(P.GLUED, J(P.SIX).map(e => e.map(i => Math.min(i, 5)))); J(P.GLUED).forEach(e => ok.equal(new Set(e).size, 3)); ok.ok(works(six, col(P.OPENED), 7)); ok.equal(J(P.OPENED)[5], J(P.OPENED)[6]); ok.equal(new Set(J(P.SIX).flat()).size, 7); }
/* the careful way: for every order of the points no set is all red, and the picture shows a good colouring */
ok.ok(works(F(P.FOUR), col(P.CAREFUL), 6)); ok.ok(J(P.CAREFUL).includes(0)); { const go = (l, rest) => { if (!rest.length) { const c = col(P.greedy(P.FANO, l)); FANO.forEach(e => ok.ok(e & ~c & 127)); return; } rest.forEach((x, i) => go([...l, x], [...rest.slice(0, i), ...rest.slice(i + 1)])); }; go([], span(7)); }
/* all sets of three on five points, all sets of five on nine points */
same(F(P.TEN).sort((a, b) => a - b), all(5, 3)); ok.equal(P.TEN.length, 10); ok.ok(!can(all(5, 3), 5)); ok.equal(all(9, 5).length, 126); ok.ok(!can(all(9, 5), 9));
/* coins: chance of one colour, and 2^(n-1) is never above the known values */
ok.equal(span(32).filter(r => r === 0 || r === 31).length / 32, 1 / 16); same(P.KNOWN, [1, 3, 7, 23]); J(P.KNOWN).forEach((v, i) => ok.ok(v >= 2 ** i && v <= (i + 1) ** 2 * 2 ** (i + 1))); ok.ok(16 <= P.LOW && P.LOW < P.NEWLOW && P.NEWLOW < P.HIGH && P.HIGH < 126); same([P.LOW, P.NEWLOW, P.HIGH], [32, 35, 51]);
ok.equal(all(11, 5).length, P.SETS11); ok.equal(P.WAYS, Math.floor(sum(span(32).map(i => Math.log10((462 - i) / (i + 1))))) + 1);
/* three red and three blue: ten ways, and every set of three is one-coloured in exactly one of them */
{ const C = J(P.SPLITS).map(col); ok.equal(C.length, 10); C.forEach(c => ok.equal(size(c), 3)); ok.equal(new Set(C.flatMap(c => [c, 63 ^ c])).size, 20); all(6, 3).forEach(e => ok.equal(C.filter(c => !works([e], c, 6)).length, 1)); J(P.GLUED).forEach((e, i) => ok.ok(!works([bits(e)], C[P.KILLED[i]], 6))); ok.ok(C.filter(c => works(F(P.GLUED), c, 6)).length >= 4); }
};
