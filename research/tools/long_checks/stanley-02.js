// Stanley-02: toric h-vectors. Worked out again from the face lattices themselves, and the totals on plane fans with exact polynomials.
module.exports = ({film, ok, J, S, sum}) => {
const mul = (p, q) => { const r = Array(p.length + q.length - 1).fill(0); p.forEach((a, i) => q.forEach((b, j) => r[i + j] += a * b)); return r; }, plus = (p, q) => Array.from({length: Math.max(p.length, q.length)}, (_, i) => (p[i] || 0) + (q[i] || 0)), pow = n => n ? mul(pow(n - 1), [-1, 1]) : [1];
// The definition on any face lattice. faces: list of corner sets of all proper faces, with their dimension.
const toric = (faces, d) => { let p = pow(d); for (const F of faces) p = plus(p, mul(g(F, faces), pow(d - 1 - F.dim))); return Array.from({length: d + 1}, (_, i) => p[d - i] || 0); };
const g = (F, faces) => { if (F.dim < 0) return [1]; const h = toric(faces.filter(G => G.dim < F.dim && G.set.every(v => F.set.includes(v))), F.dim); return h.slice(0, Math.floor(F.dim / 2) + 1).map((v, i) => i ? v - h[i - 1] : 1); };
const solid = s => { const E = new Set(s.faces.flatMap(f => f.map((v, i) => S([v, f[(i + 1) % f.length]].sort((a, b) => a - b))))); return [...s.points.map((_, i) => ({dim: 0, set: [i]})), ...[...E].map(e => ({dim: 1, set: JSON.parse(e)})), ...s.faces.map(f => ({dim: 2, set: f}))]; };
const cube = n => { const out = []; for (let m = 0; m < 3 ** n - 1 + 1; m++) { const w = Array.from({length: n}, (_, i) => Math.floor(m / 3 ** i) % 3), dim = w.filter(x => x === 2).length; if (dim === n) continue; out.push({dim, set: Array.from({length: 2 ** n}, (_, v) => v).filter(v => w.every((x, i) => x === 2 || (v >> i & 1) === x))}); } return out; };
const polygon = n => [...Array(n).keys()].flatMap(i => [{dim: 0, set: [i]}, {dim: 1, set: [i, (i + 1) % n]}]), count = (F, k) => F.filter(f => f.dim === k).length;
{
  const L = film('stanley-02-problem'), C3 = solid(L.CUBE), three = F => [0, 1, 2].map(k => count(F, k));
  ok.deepEqual(J(L.COUNTS), three(C3)); ok.deepEqual(J(L.COUNTS), [8, 12, 6]); ok.deepEqual(toric(C3, 3), J(L.H3)); ok.deepEqual(toric(cube(3), 3), [1, 5, 5, 1]);
  for (const [c, h] of J(L.solids)) ok.deepEqual(h, [1, c[0] - 3, c[0] - 3, 1]);
  [L.PYRAMID, L.PRISM, L.CUBE].forEach((s, i) => { const F = solid(s); ok.deepEqual(J(L.solids)[i], [three(F), toric(F, 3)]); ok.equal(count(F, 0) - count(F, 1) + count(F, 2), 2); s.faces.forEach(f => { const [a, b, c] = f.map(v => s.points[v]), u = b.map((x, k) => x - a[k]), w = c.map((x, k) => x - a[k]), n = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]], side = s.points.map(p => sum(p.map((x, k) => (x - a[k]) * n[k]))); f.forEach(v => ok.ok(Math.abs(side[v]) < 1e-9)); ok.ok(side.every(x => x < 1e-9) || side.every(x => x > -1e-9)); }); });
  ok.deepEqual([0, 1, 2, 3].map(k => count(cube(4), k)), J(L.CUBE4)); ok.deepEqual(toric(cube(4), 4), J(L.H4)); ok.deepEqual(J(L.H4), [1, 12, 14, 12, 1]);
  for (const [n, h, gp] of J(L.gons)) { ok.deepEqual(toric(polygon(n), 2), h); ok.deepEqual(gp, [1, n - 3]); }
  // The old trick, row by row, is the sum without the helpers.
  let p = pow(3); [8, 12, 6].forEach((v, k) => { p = plus(p, pow(2 - k).map(x => x * v)); }); ok.deepEqual(J(L.BAD), p.slice().reverse()); ok.deepEqual(J(L.BAD), [1, 5, -1, 1]);
  const rows = [pow(3), pow(2).map(x => 8 * x), pow(1).map(x => 12 * x), [6, 6]].map(q => [3, 2, 1, 0].map(i => q[i] ?? null)); ok.deepEqual(J(L.ROWS), rows);
  // Nine points, nine lines: every line has 3 or 4 of the points, and no triple in line is forgotten.
  const N = J(L.NINE), line = (a, b, c) => Math.abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-9, all = J(L.LINES); ok.equal(N.length, 9); ok.equal(all.length, 9); ok.ok(all.every(l => l.length === 3 || l.length === 4));
  for (let i = 0; i < 9; i++) for (let j = 0; j < i; j++) { ok.ok(Math.hypot(N[i][0] - N[j][0], N[i][1] - N[j][1]) > .1); for (let k = 0; k < j; k++) ok.equal(line(N[i], N[j], N[k]), all.some(l => [i, j, k].every(x => l.includes(x)))); }
  const cross = l => { const t = l.map(i => N[i]), d = [t[3][0] - t[0][0], t[3][1] - t[0][1]], q = t.map(v => v[0] * d[0] + v[1] * d[1]).sort((a, b) => a - b); return (q[2] - q[0]) * (q[3] - q[1]) / ((q[2] - q[1]) * (q[3] - q[0])); }, phi = (1 + Math.sqrt(5)) / 2;
  ok.ok(all.filter(l => l.length === 4).some(l => { const c = cross(l); return [phi, phi * phi, 2 * phi, 2 * phi - 1, phi + 2, 1 / phi + 1, 2 / phi].some(v => Math.abs(c - v) < 1e-9); }));     // a cross-ratio, which no straight-line change of the picture can alter
}
{
  const L = film('stanley-02-solution'); ok.deepEqual(toric(cube(3), 3), J(L.H3)); ok.deepEqual(toric(cube(4), 4), J(L.H4)); for (let r = 3; r < 9; r++) ok.deepEqual(toric(polygon(r), 2), J(L.flat(r)));
  // Four rays: quadratics a x2 + b xy + c y2 over xy with the sign of each quadrant, added up exactly.
  const quad = [[1, 1], [-1, 1], [-1, -1], [1, -1]], bowl = ([a, b]) => [a, b], fold = ([a, b]) => [a, -b], tot = (f, h) => { let t = [0, 0, 0]; quad.forEach(q => { const [a, b] = f(q), [c, d] = h(q), s = q[0] * q[1]; t = t.map((x, i) => x + s * [a * c, a * d + b * c, b * d][i]); }); ok.equal(t[0], 0); ok.equal(t[2], 0); return t[1]; };
  ok.deepEqual(J(L.TOTALS), [tot(bowl, bowl), tot(bowl, fold), tot(fold, fold)]); ok.deepEqual(J(L.TOTALS), [8, 0, -8]); ok.equal(8, 2 * 4);
  ok.equal(L.ADD, -1); const sq = J(L.SQUARE); ok.equal(sq[0] - sq[1] + sq[2] - sq[3], 4);     // a flat piece over a square would give 0
  // The form on roofs modulo boards, for many fans: one plus, r - 3 minuses, and the result does not depend on the test point.
  const signature = M => { M = M.map(r => [...r]); let p = 0, m = 0; const n = M.length; for (let k = 0; k < n; k++) { if (Math.abs(M[k][k]) < 1e-9) { const j = M.findIndex((r, i) => i > k && Math.abs(r[k]) > 1e-9); if (j < 0) return null; for (let t = 0; t < n; t++) M[k][t] += .37 * M[j][t]; for (let t = 0; t < n; t++) M[t][k] += .37 * M[t][j]; } M[k][k] > 0 ? p++ : m++; for (let i = k + 1; i < n; i++) { const q = M[i][k] / M[k][k]; for (let t = 0; t < n; t++) M[i][t] -= q * M[k][t]; } } return [p, m]; };
  let seed = 7; const rnd = () => (seed = seed * 16807 % 2147483647) / 2147483647;
  for (let r = 3; r < 9; r++) for (let t = 0; t < 20; t++) { const A = Array.from({length: r}, (_, i) => 2 * Math.PI * (i + .3 * rnd()) / r), R = A.map(a => [Math.cos(a) * (1 + rnd()), Math.sin(a) * (1 + rnd())]); const e = i => R.map((_, k) => +(k === i)); const turn = (p, q) => p[0] * q[1] - p[1] * q[0]; if (!R.every((p, i) => turn(p, R[(i + 1) % r]) > .02)) continue;
    const M = R.map((_, i) => R.map((_, j) => L.total(R, e(i), e(j)))); ok.ok(Math.abs(L.total(R, e(0), e(1)) - L.total(R, e(0), e(1), [-.9, .23])) < 1e-6);
    // Boards are 0 against everything; the first two rays are used to subtract a board.
    for (const c of [0, 1]) ok.ok(M.every(row => Math.abs(sum(row.map((v, i) => v * R[i][c]))) < 1e-6)); ok.deepEqual(signature(M.slice(2).map(x => x.slice(2))), J(L.signs(r))); }
}
};
