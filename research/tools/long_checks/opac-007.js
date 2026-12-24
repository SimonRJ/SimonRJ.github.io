// OPAC-007: every game shown is played again from its list of moves, and all small games are played in every possible way.
const {replay, pile, sorted, endings} = require('./opac-006.js');
module.exports = ({film, ok, J}) => {
const P = J({...film('opac-007-problem')}), S = J({...film('opac-007-solution')}), tri = n => n * (n + 1) / 2, count = (m, f) => { for (let p = -m; p <= m; p++) ok.equal(f[p] || 0, tri(m - Math.abs(p))); };
const [t6, one, two, sa, sb, big, mid] = P.games; ok.ok(!sorted(replay(ok, P.THREE).w)); for (const [G, m] of [[t6, 3], [one, 2], [two, 2], [mid, 3], [big, 4]]) { const {f, w} = replay(ok, G); count(m, f); ok.ok(sorted(w)); }
ok.deepEqual(one[4], [-2, -2, -1, -1, 1, 1, 2, 2]); ok.deepEqual(two[4], one[4]); ok.ok(!sorted(replay(ok, sa).w)); ok.ok(sorted(replay(ok, sb).w)); ok.equal(sa[3].length, 1); ok.equal(sb[3].length, 1);
for (const [n, e] of P.ENDS) ok.equal(endings(n, 4), e); ok.equal(endings(4, 2), 1); ok.equal(endings(6, 2), 1); ok.ok(endings(3, 2) > 1);
const [a, full, wait, sweep] = S.games; replay(ok, a); { const {f, w} = replay(ok, full); count(3, f); ok.ok(sorted(w)); } const x = replay(ok, wait), y = replay(ok, sweep); ok.deepEqual(pile(x.w), {'-2': 2, '-1': 2, 0: 4, 1: 2, 2: 2}); ok.deepEqual(sweep[2], x.w); ok.ok(!sorted(x.w)); ok.ok(sorted(y.w)); for (let g = 1; g <= 3; g++) for (const c of [2 * g - 2, 2 * g - 1]) ok.ok(x.w[c] <= g - 1);
{ const w = x.w.slice(); let i = 0; for (const m of sweep[3]) { ok.equal(w.filter(p => p === w[m[0] - 1]).length, 4); m.forEach((c, j) => { w[c - 1] += j < 2 ? -1 : 1; }); if (++i % 3 === 0) for (const c of [2 * i / 3 - 2, 2 * i / 3 - 1]) ok.equal(w[c], i / 3 - 4); } }
// The rebuilt solution film: the finale with 24 chips, and the two chips on the train at each stop.
{ const {f, w} = replay(ok, S.FINAL); count(6, f); ok.ok(sorted(w)); ok.equal(S.FINAL[3].length, 91); ok.deepEqual(S.CARRY.map(v => v.map(c => c + 1)), sweep[3].map(m => m.slice(0, 2))); [1, 2, 3].forEach(g => ok.deepEqual(S.CARRY[3 * g - 1], [2 * g - 2, 2 * g - 1])); }
};
