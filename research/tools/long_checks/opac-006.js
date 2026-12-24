// OPAC-006: every game shown is played again from its list of moves, and all small games are played in every possible way.
const replay = (ok, [n, need, start, moves, end]) => { const w = start.slice(), half = need >> 1, f = {}; for (const m of moves) { ok.equal(m.length, need); const p = w[m[0] - 1]; ok.ok(m.every((c, i) => w[c - 1] === p && (!i || c > m[i - 1]))); m.forEach((c, i) => { w[c - 1] += i < half ? -1 : i >= need - half ? 1 : 0; }); f[p] = (f[p] || 0) + 1; } ok.deepEqual(w, end); return {f, w}; };
const pile = w => w.reduce((o, p) => (o[p] = (o[p] || 0) + 1, o), {}), sorted = w => w.every((p, i) => !i || p >= w[i - 1]);
const endings = (n, need) => { const half = need >> 1, seen = new Set([Array(n).fill(0).join()]), todo = [...seen], ends = new Set(), pick = (a, k) => k ? a.flatMap((x, i) => pick(a.slice(i + 1), k - 1).map(r => [x, ...r])) : [[]]; while (todo.length) { const k = todo.pop(), w = k.split(',').map(Number); let moved = false; for (const p of new Set(w)) { const h = w.flatMap((q, i) => q === p ? [i] : []); if (h.length < need) continue; moved = true; for (const t of pick(h, need)) { const v = w.slice(); t.forEach((c, i) => { v[c] += i < half ? -1 : i >= need - half ? 1 : 0; }); const q = v.join(); if (!seen.has(q)) { seen.add(q); todo.push(q); } } } if (!moved) ends.add(k); } return ends.size; };
module.exports = ({film, ok, J}) => {
const P = J({...film('opac-006-problem')}), S = J({...film('opac-006-solution')}), [one, two, five, big] = P.games, square = (m, f) => { for (let p = -m; p <= m; p++) ok.equal(f[p] || 0, (m - Math.abs(p)) ** 2); };
for (const G of [one, two]) { const {f, w} = replay(ok, G); square(2, f); ok.ok(sorted(w)); ok.deepEqual(w, [-2, -1, -1, 0, 1, 1, 2]); } { const {w} = replay(ok, five); ok.ok(w[2] > w[3] && Object.values(pile(w)).every(v => v < 3)); } { const {f, w} = replay(ok, big); square(5, f); ok.ok(sorted(w)); ok.equal(big[3].length, 85); }
for (const [n, e] of P.ENDS) if (n < 9) ok.equal(endings(n, 3), e); ok.equal(endings(9, 3), P.ENDS.at(-1)[1]);
const [a, b, wait, sweep] = S.games; replay(ok, a); replay(ok, b); const x = replay(ok, wait), y = replay(ok, sweep); ok.deepEqual(pile(x.w), {'-2': 2, '-1': 2, 0: 3, 1: 2, 2: 2}); ok.deepEqual(sweep[2], x.w); ok.ok(!sorted(x.w)); ok.ok(sorted(y.w)); ok.deepEqual(S.ORDER, [0, -1, -2, 1, 0, -1, 2, 1, 0]); for (let p = -3; p <= 3; p++) ok.equal((x.f[p] || 0) + (y.f[p] || 0), (3 - Math.abs(p)) ** 2);
S.HOME.forEach((v, i) => ok.ok(v >= 1 + i)); ok.equal(S.HOME[2], 3);
// The rebuilt problem film: the tower of 31, the rainbows, and the map of every position.
for (const G of P.more) { const {f, w} = replay(ok, G); square((G[0] + 1) / 4, f); ok.ok(sorted(w)); } ok.equal(P.more[0][3].length, 344);
ok.deepEqual(P.web, [[1, 6, 3], [1, 15, 36, 10, 14, 3, 1]]);
};
Object.assign(module.exports, {replay, pile, sorted, endings});
