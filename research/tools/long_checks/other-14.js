// Other-14: sets are numbers with one bit per letter. The lottery is replayed with fractions, and every family from four letters is tested.
module.exports = ({film, ok, J, S, sum}) => {
const span = n => Array.from({length: n}, (_, i) => i), P = film('other-14-problem'), T = film('other-14-partial'), same = (a, b) => ok.deepEqual(J(a), J(b)), near = (a, b, e = 1e-12) => ok.ok(Math.abs(a - b) <= e, a + ' ' + b);
const bits = w => [...w].reduce((s, c) => s | 1 << 'abcdefgh'.indexOf(c), 0), closed = F => { const s = new Set(F); return F.every(a => F.every(b => s.has(a | b))); }, d = (F, i) => F.filter(a => a >> i & 1).length, B = F => { const b = J(F).map(bits); ok.equal(new Set(b).size, b.length); J(F).forEach(w => ok.equal(w, [...w].sort().join(''))); return b; };
/* the example families */
const FOUR = B(P.FOUR); ok.ok(closed(FOUR)); same([0, 1, 2].map(i => d(FOUR, i)), [2, 3, 2]); same(P.FOUR, T.FOUR); ok.equal(P.PAIRS.length, 6); J(P.PAIRS).forEach(([a, b]) => ok.equal(bits(P.join(a, b)), bits(a) | bits(b)));
const POWER = B(P.POWER); same(POWER.slice().sort(), span(8)); [0, 1, 2].forEach(i => ok.equal(d(POWER, i), 4)); span(4).forEach(j => ok.equal(POWER[j] | 1, POWER[j + 4]));
ok.ok(!closed(B(P.START))); { let F = B(P.START); J(P.GROW).forEach(([a, b]) => { ok.ok(F.includes(bits(a)) && F.includes(bits(b))); const u = bits(a) | bits(b); ok.ok(!F.includes(u)); F.push(u); }); ok.ok(closed(F)); ok.equal(F.length, 7); }
{ const F = B(P.ONE); ok.ok(closed(F) && F.includes(1)); F.filter(a => !(a & 1)).forEach(a => ok.ok(F.includes(a | 1))); ok.ok(2 * d(F, 0) >= F.length); same(F.filter(a => !(a & 1)), F.slice(0, 3)); ok.equal(F.length, 7); }
{ const F = B(P.TWO); ok.ok(closed(F) && F.includes(3)); const n = q => F.filter(a => (a & 3) === q).length; ok.ok(n(3) >= n(0)); same([n(0), n(1), n(2), n(3)], [3, 1, 1, 3]); ok.ok(d(F, 0) + d(F, 1) >= F.length); }
{ const F = B(P.NINETEEN); ok.equal(F.length, 19); ok.ok(closed(F)); same(span(8).map(i => d(F, i)), [9, 9, 9, 14, 14, 14, 17, 17]); const size = a => span(8).filter(i => a >> i & 1).length, m = F.filter(a => a).sort((a, b) => size(a) - size(b)); ok.equal(m[0], 7); ok.ok(size(m[1]) > 3); }
{ const F = B(P.RARE); ok.ok(closed(F)); same(span(8).map(i => d(F, i)), [2, 1, 1, 1, 1, 1, 1, 1]); ok.ok(sum(span(8).map(i => d(F, i))) / 8 < F.length / 2); }
/* every union-closed family from four letters, built by adding sets from the largest number down */
{ const bin = [0, 0, 0, 0, 0, 0], F = []; let total = 0; (function go(v) { if (v < 0) { if (!F.length || F.length === 1 && !F[0]) return; total++; const m = Math.max(...span(4).map(i => d(F, i))), n = F.length; ok.ok(2 * m >= n); bin[2 * m === n ? 0 : m === n ? 5 : 10 * m < 6 * n ? 1 : 10 * m < 7 * n ? 2 : 10 * m < 8 * n ? 3 : 4]++; if (m < n) ok.ok(10 * m < 9 * n); return; } go(v - 1); if (F.every(a => F.includes(a | v))) { F.push(v); go(v - 1); F.pop(); } })(15); ok.equal(total, 4958); same(bin, J(P.BARS).map(b => b[1])); ok.equal(P.ALL, total); }
/* the lottery */
const N = {}; FOUR.forEach(a => FOUR.forEach(b => { N[a | b] = (N[a | b] || 0) + 1; })); same(J(T.MIX), FOUR.map(a => N[a])); same(J(T.MIX), [1, 3, 3, 9]); const ent = l => { const t = sum(l); return Math.log2(t) - sum(l.map(n => n ? n * Math.log2(n) : 0)) / t; }; near(T.HA, 2); near(T.HU, ent([1, 3, 3, 9])); ok.equal(T.HU.toFixed(2), '1.62'); near(T.H([.5, .25, .25]), 1.5);
/* one letter */
span(99).map(i => (i + 1) / 100).forEach(p => { near(T.h(p), ent([p * 1e6, 1e6 - p * 1e6]), 1e-9); near(T.both(p), 1 - (1 - p) ** 2); ok.ok(p < T.EDGE ? T.h(T.both(p)) > T.h(p) : T.h(T.both(p)) < T.h(p)); });
near(T.EDGE ** 2 - 3 * T.EDGE + 1, 0); near(T.both(T.EDGE), 1 - T.EDGE); ok.equal(T.EDGE.toFixed(5), '0.38197'); near(1 / (1 - T.EDGE), (1 + Math.sqrt(5)) / 2); same(J(T.TRY).map((p, i) => Math.sign(+(T.h(T.both(p)) - T.h(p)).toFixed(9))), [1, 1, 0, -1]); ok.ok(T.NEWEST > .4042 && T.NEWEST < .4043); same(J(T.STEPS).map(x => x[0]), [.01, T.EDGE, 2807169 / 6944990, .5]);
/* letter by letter: the parts add up to 2, and the chances average to the share of the letter */
const part = J(T.TREE).map(row => sum(row.map(([, share, p]) => share * ent([p, 1 - p])))); [1, .5, .5].forEach((v, i) => near(part[i], v)); J(T.TREE).forEach((row, i) => { near(sum(row.map(r => r[1])), 1); near(sum(row.map(r => r[1] * r[2])), d(FOUR, i) / 4); });
// the key inequality of the paper, tested on a fine grid: with g = 0.618..., g·H(x²) is never below x·H(x) for x from g to 1
{ const g = 1 - T.EDGE; for (let i = 0; i <= 20000; i++) { const x = g + (1 - g) * i / 20000; ok.ok(g * T.h(x * x) - x * T.h(x) > -1e-12); } }
// and on random mixtures of two chances with average at most 0.38, the union is at least as surprising
for (let i = 1; i < 40; i++) for (let j = 0; j <= 40; j++) for (let k = 1; k < 20; k++) { const p = i / 40, q = j / 40, w = k / 20; if (w * p + (1 - w) * q > .38) continue; const u = (a, b) => T.h(a + b - a * b); ok.ok(w * w * u(p, p) + 2 * w * (1 - w) * u(p, q) + (1 - w) ** 2 * u(q, q) >= w * T.h(p) + (1 - w) * T.h(q) - 1e-12); }
/* the inequality for two values x and y: never negative on a fine grid, and zero at x = y = 0.618... */
near(T.G, 1 - T.EDGE); near(T.pair(T.G, T.G), 0, 1e-9); for (let i = 0; i <= 300; i++) for (let j = 0; j <= 300; j++) { const e = n => T.h(n), x = i / 300, y = j / 300, v = e(x * y) - (x * e(y) + y * e(x)) / (2 * T.G); ok.ok(v > -1e-9, x + ' ' + y); near(T.pair(x, y), v); }
};
