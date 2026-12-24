// Stanley-01: face numbers of spheres. Worked out again from the definitions: faces from facets, h from the polynomial identity,
// the algebra of the octahedron and of its four-dimensional sister by plain linear algebra.
module.exports = ({film, ok, J, S, sum}) => {
const subsets = (a, k) => k ? a.flatMap((x, i) => subsets(a.slice(i + 1), k - 1).map(r => [x, ...r])) : [[]], C = (n, k) => k < 0 || k > n ? 0 : k ? C(n - 1, k - 1) * n / k : 1;
const faces = F => { const d = F[0].length; return Array.from({length: d + 1}, (_, k) => [...new Set(F.flatMap(f => subsets([...f].sort((a, b) => a < b ? -1 : 1), k)).map(S))].map(x => JSON.parse(x))); };
const hvec = f => { const d = f.length; let p = Array(d + 1).fill(0); [1, ...f].forEach((v, i) => { for (let j = 0; j <= d - i; j++) p[j] += v * C(d - i, j) * (-1) ** (d - i - j); }); return p.reverse(); };
const rank = M => { M = M.map(r => [...r]); let r = 0; for (let c = 0; c < (M[0] || []).length; c++) { const p = M.findIndex((x, i) => i >= r && Math.abs(x[c]) > 1e-9); if (p < 0) continue; [M[r], M[p]] = [M[p], M[r]]; M.forEach((x, i) => { if (i !== r) { const q = x[c] / M[r][c]; x.forEach((_, j) => x[j] -= q * M[r][j]); } }); r++; } return r; };
const sphere = (F, d) => { const R = {}; F.forEach(f => subsets([...f].sort(), d - 1).forEach(r => R[S(r)] = (R[S(r)] || 0) + 1)); ok.ok(Object.values(R).every(v => v === 2)); };
{
  const L = film('stanley-01-problem'), lists = J(L.LISTS);
  for (const [key, solid] of [['tetra', L.TETRA], ['octa', L.OCTAHEDRON], ['icosa', L.ICOSA]]) { const F = J(solid.faces); sphere(F, 3); const f = faces(F).map(x => x.length); ok.deepEqual(f.slice(1), lists[key]); const n = f[1]; ok.deepEqual([f[2], f[3]], [3 * n - 6, 2 * n - 4]); }
  const simplex = subsets([0, 1, 2, 3, 4], 4), cross = Array.from({length: 16}, (_, m) => [0, 1, 2, 3].map(i => 2 * i + (m >> i & 1))), b = J(L.BRUCKNER).map(w => [...w]);
  for (const [key, F] of [['simplex', simplex], ['cross', cross], ['bruckner', b]]) { sphere(F, 4); ok.deepEqual(faces(F).slice(1).map(x => x.length), lists[key]); }
  for (const v of '12345678') { const link = b.filter(f => f.includes(v)).map(f => f.filter(x => x !== v)); sphere(link, 3); const f = faces(link).map(x => x.length); ok.equal(f[1] - f[2] + f[3], 2); }     // around each corner of the Brückner sphere there is an ordinary sphere
  for (const k in lists) { const h = hvec(lists[k]); ok.deepEqual(J(L.H[k]), h); ok.deepEqual(h, [...h].reverse()); ok.deepEqual(J(L.G[k]), h.slice(0, Math.floor((h.length - 1) / 2) + 1).map((v, i, a) => i ? v - a[i - 1] : 1)); }
  ok.deepEqual(hvec([6, 12, 8]), [1, 3, 3, 1]); ok.deepEqual(hvec([8, 28, 40, 20]), [1, 4, 10, 4, 1]); ok.deepEqual(hvec([8, 24, 32, 16]), [1, 4, 6, 4, 1]); ok.deepEqual(hvec([12, 30, 20]), [1, 9, 9, 1]);
  [1, 6, 12, 8].forEach((v, i) => ok.deepEqual(J(L.EXPAND)[i].map(x => x ?? 0), [0, 1, 2, 3].map(c => { const n = 3 - i, e = 3 - c; return v * C(n, e) * (-1) ** (n - e) + 0; }).map(x => x === 0 ? 0 : x)));
  ok.equal(C(3, 2) + C(1, 1), 4); ok.equal(C(4, 3) + C(2, 2), 5); ok.deepEqual(J(L.SPHERES), [39, 37, 2]);
  // The largest tidy set with 3 letters and 4 products of two letters has 5 products of three letters.
  const two = subsets([0, 1, 2, 3, 4, 5], 4), Q = [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]].map(S), T3 = [0, 1, 2].flatMap(a => [0, 1, 2].flatMap(b => [0, 1, 2].filter(c => a <= b && b <= c).map(c => [a, b, c])));
  ok.equal(Math.max(...two.map(s => { const have = new Set(s.map(i => Q[i])); return T3.filter(([a, b, c]) => [[a, b], [a, c], [b, c]].every(p => have.has(S(p)))).length; })), 5);
}
{
  const L = film('stanley-01-solution'), P = J(L.P3), opp = (i, j) => P[i].every((v, k) => v === -P[j][k]); ok.deepEqual(J(L.EDGES).map(S).sort(), subsets([0, 1, 2, 3, 4, 5], 2).filter(([i, j]) => !opp(i, j)).map(S).sort());
  // Products of different letters only, because every square is 0. Multiplication by the chosen letters as a matrix.
  const level = (n, k) => subsets([...'abcd'].slice(0, n), k).map(x => x.join('')), M = (n, k, l) => level(n, k).map(w => level(n, k + 1).map(v => [...l].some(x => !w.includes(x) && [...w, x].sort().join('') === v) ? 1 : 0));
  ok.deepEqual(J(L.LAYERS), [['1'], level(3, 1), level(3, 2), level(3, 3)]); ok.deepEqual(J(L.FOUR), [['1'], level(4, 1), level(4, 2), level(4, 3), level(4, 4)]); ok.deepEqual(J(L.MAP), M(3, 1, 'abc'));
  ok.deepEqual(['a', 'ab', 'abc'].map(l => rank(M(3, 1, l))), [2, 2, 3]); ok.equal(rank(M(4, 1, 'abcd')), 4);
  const rel = M(4, 1, 'abcd'), ix = level(4, 2), bd = ix.indexOf('bd'), cd = ix.indexOf('cd'); ok.equal(rank([...rel, ix.map((_, i) => +(i === bd)), ix.map((_, i) => +(i === cd))]), 6);     // bd and cd stand for what is left
  // Sizes from the definition for the octahedron: all monomials on faces, modulo the three sums.
  for (const [k, want] of [[1, 3], [2, 3], [3, 1]]) { const mono = d => { const out = []; const go = (s, a) => { if (a.length === d) { const u = [...new Set(a)]; if (u.every((x, i) => u.slice(i + 1).every(y => !opp(x, y)))) out.push(a); return; } for (let i = s; i < 6; i++) go(i, [...a, i]); }; go(0, []); return out; }; const top = mono(k), at = new Map(top.map((m, i) => [S(m), i])); const R = mono(k - 1).flatMap(m => [0, 1, 2].map(t => { const r = Array(top.length).fill(0); P.forEach((p, v) => { const q = at.get(S([...m, v].sort((a, b) => a - b))); if (q !== undefined) r[q] += p[t]; }); return r; })); ok.equal(top.length - rank(R), want); }
  // The square: x2·x2 worked out by linear algebra from x1x2, x2x3, x3x4, x4x1 and the two sums.
  const det = (p, q) => p[0] * q[1] - p[1] * q[0]; for (const k of [0, .3, L.STOP, .8, 1]) { const Q = J(L.SQ); Q[2] = J(L.swing(k)); const val = -det(Q[0], Q[2]) / (det(Q[0], Q[1]) * det(Q[1], Q[2])); ok.ok(Math.abs(val - L.value(Q[2])) < 1e-9);
    const e12 = 1 / det(Q[0], Q[1]), e23 = 1 / det(Q[1], Q[2]); for (const t of [0, 1]) ok.ok(Math.abs(Q[0][t] * e12 + Q[1][t] * val + Q[2][t] * e23) < 1e-9); ok.equal(Math.abs(val) < 1e-9, k === L.STOP); for (let i = 0; i < 4; i++) ok.ok(det(Q[i], Q[(i + 1) % 4]) > 0); }
  ok.equal(sum([1, 3, 3, 1]), 8);
}
};
