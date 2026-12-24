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
{ // The rule of Li, Lin and Zang, worked out again from Sections 3 to 5 of arXiv:2612.39290v1.
  const L = J({...film('opac-001-solution')}), F = film('opac-001-solution'), at = (l, m) => mod(rank(l), m);
  const move = (l, s) => { const w = l[0] || 0; if (w - l.length >= s) { const q = l.slice(1); while (q.length < w - s - 1) q.push(0); return [q.map(v => v + 1), 1]; } const i = l.length + s - 2, q = l.filter(v => v > 1).map(v => v - 1); return [i ? [i, ...q] : q, -1]; };
  const U = (m, N, v, l, log) => { const k = (m - 1) / 2, A = k + 2, rep = x => mod(x + k, m) - k, g = (l, x) => 2 * ((l[0] || 0) - l.length) + x - 1, jx = (l, x) => mod(g(l, x) * (m + 1) / 2, m), wo = (l, x) => { const u = g(l, x) - 2 * jx(l, x); return u < 0 ? u + 2 * v : u; }; let x = rep(-4 * v), w, d = 0, z = []; if (jx(l, x) >= v) return null; w = wo(l, x);
    for (;;) { const s = (w + 1 - x) / 2 + 3 * d, [q, e] = move(l, s); log && log.push([l, e > 0 ? 1 : 0, x, w, d, [...z], s]); l = q; d += e; if (d) { x = 2 * A * d - x; continue; } const p = mod(w, m) ? w - 2 * v : w + 2 * v, G = g(l, x); if (p >= 0 ? p <= G : p > G) { w = p; continue; } if (!mod(x, m)) x = -x; else if (Math.abs(x) > k) { z.push(Math.abs(x)); x = rep(x); } else if (z.length) { const u = z.pop(); x = mod(u - x, m) ? -u : u; } else { ok.equal(sum(l), N); return l; } w = wo(l, x); } };
  const log = []; ok.deepEqual(U(7, 5, 3, [5], log), L.GOAL); ok.deepEqual(log, L.MACHINE); for (const [l, , , , , , s] of log) ok.deepEqual(J(F.theta(l, s)), move(l, s)[0]);
  const P = parts(9), bar = v => { const f = {}; P.forEach(l => { const q = U(5, 9, v, l); if (q) f[S(l)] = S(q); }); const im = new Set(Object.values(f)), o = {}; for (const a in f) if (!im.has(a)) { let y = f[a]; while (y in f) y = f[y]; o[a] = y; } return o; }, u1 = bar(1), of = Object.fromEntries(P.map(l => [S(l), l]));
  ok.equal(u1[S([7, 2])], S(L.THEIRS[1])); ok.equal(S(flip(of[u1[S(flip([7, 2]))]])), S(L.THEIRS[4])); L.THEIRS.forEach((l, i) => ok.equal(at(l, 5), i)); ok.deepEqual(flip(L.THEIRS[3]).length, 9);
  const mine = {}; L.CIRCLES.forEach(c => c.forEach((p, i) => mine[S(p)] = S(c[(i + 1) % 5]))); ok.equal(mine[S([6, 3])], S([5, 1, 1, 1, 1])); ok.equal(mine[S([5, 1, 1, 1, 1])], S([2, 2, 2, 1, 1, 1])); ok.equal(u1[S([5, 1, 1, 1, 1])], S([2, 2, 2, 1, 1, 1])); ok.equal(S(flip(of[u1[S(flip([5, 1, 1, 1, 1]))]])), S([6, 3]));
  L.RINGMATCH.forEach(([l], i) => { ok.equal(sum(l), 12); ok.equal(at(l, 7), i % 2 ? 3 : 0); }); ok.deepEqual(L.RINGMATCH.map(r => r[1]), [1, 2, 1, 0]);     // Figure 6.1 of the paper
  const crank = l => { const w = l.filter(v => v === 1).length; return w ? l.filter(v => v > w).length - w : l[0]; }; ok.deepEqual(L.CRANKS.map(S).sort(), parts(6).map(S).sort()); L.CRANKS.forEach((l, i) => { ok.equal(F.crank(l), crank(l)); ok.equal(mod(crank(l), 11), mod(2 * i, 11)); });
}
};
