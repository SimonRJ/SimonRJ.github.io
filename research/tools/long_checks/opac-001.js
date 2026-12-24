// OPAC-001: ranks on a clock. Everything is worked out again here from the definitions.
module.exports = ({film, ok, J, S, sum, mod, parts}) => {
const rank = p => p[0] - p.length, flip = p => Array.from({length: p[0]}, (_, i) => p.filter(v => v > i).length);
{
  const L = film('opac-001-problem'); ok.deepEqual(J(L.P).slice(0, 20), Array.from({length: 20}, (_, n) => parts(n).length)); for (const [n, v] of [[4, 5], [9, 30], [14, 135], [19, 490], [5, 7], [12, 77]]) ok.equal(L.P[n], v);
  for (const [n, m, v] of [[4, 5, 1], [9, 5, 6], [14, 5, 27], [5, 7, 1]]) for (let h = 0; h < m; h++) ok.equal(parts(n).filter(p => mod(rank(p), m) === h).length, v);
  const c = [0, 0, 0, 0, 0, 0, 0]; [1, 1, 1, 1, 1].forEach((a, i) => [1, -1, 1].forEach((b, j) => c[i + j] += a * b)); ok.deepEqual(c.flatMap((v, i) => v ? [i - 3] : []), J(L.FOUR).map(rank).sort((a, b) => a - b));
}
{
  const L = J({...film('opac-001-solution')}), at = h => parts(9).filter(p => mod(rank(p), 5) === h).map(S).sort(); ok.deepEqual(L.A.map(S).sort(), at(0)); ok.deepEqual(L.B.map(S).sort(), at(1));
  ok.equal(new Set(L.WIRE.flat().map(S)).size, 30); ok.ok(L.WIRE.flat().every(([c, i]) => c < 6 && i < 5));
  ok.deepEqual(L.FIRST, {0: 0, 1: 4, 2: 2, 3: 5}); ok.deepEqual(L.PAIR, {0: 0, 1: 4, 2: 2, 3: 5, 4: 3, 5: 1}); ok.deepEqual(L.LATE.map(x => x.length), [3, 9]);     // Example 6.3 of the paper
  for (const [ring, m] of [[L.RING, 5], [L.SEVEN, 7], [L.STRIP, 5], ...L.CIRCLES.map(c => [c, 5])]) { ok.equal(ring.length, m); ring.forEach((p, i) => { ok.equal(sum(p), sum(ring[0])); ok.ok(p.every((v, k) => !k || v <= p[k - 1])); ok.equal(mod(rank(p), m), mod(rank(ring[0]) + i, m)); }); }
  ok.deepEqual(L.CIRCLES.flat().map(S).sort(), parts(9).map(S).sort()); const f = {}; L.CIRCLES.forEach(c => c.forEach((p, i) => f[S(p)] = c[(i + 1) % 5]));
  for (const p of parts(9)) { ok.equal(S(flip(f[S(flip(f[S(p)]))])), S(p)); ok.equal(rank(flip(p)), -rank(p)); } L.A.forEach((p, r) => ok.equal(S(f[S(p)]), S(L.B[L.PAIR[r]])));
  const B = {}; parts(9).filter(p => mod(rank(p), 5) === 1).forEach(p => { for (let w = 9; w >= p[0]; w--) B[w] = (B[w] || 0) + 1; }); ok.deepEqual([B[9], B[8], B[7]], [6, 6, 5]);
}
};
