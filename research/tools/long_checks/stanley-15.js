// Stanley-15: Kazhdan-Lusztig polynomials worked out again from scratch, with whole numbers only (a + b·φ for the angle 36°), and the brick examples from the two rules for c and d.
module.exports = ({film, ok, J, S, sum}) => {
const add = (a, b, c = 1, up = 0) => { const r = [...a]; b.forEach((x, i) => { r[i + up] = (r[i + up] || 0) + c * x; }); for (let i = 0; i < r.length; i++) r[i] ||= 0; while (r.length && !r.at(-1)) r.pop(); return r; };
// A reflection group by what it does to the simple roots. cos[i][j] holds -2cos of the angle as [a, b] = a + b·φ; not symmetric for the angle 45°.
const world = cos => { const n = cos.length, mul = ([a, b], [c, d]) => [a * c + b * d, a * d + b * c + b * d], start = cos.map((_, i) => cos.map((_, j) => [+(i === j), 0]));
  // Right multiplication by s: the new image of root j is image(j) + cos[s][j]·image(s).
  const step = (A, s) => A.map((r, j) => r.map((v, x) => { const t = mul(cos[s][j], A[s][x]); return [v[0] - t[0], v[1] - t[1]]; })), at = new Map([[S(start), 0]]), all = [{A: start, w: ''}], next = [];
  for (let i = 0; i < all.length; i++) next.push(cos.map((_, s) => { const A = step(all[i].A, s), k = S(A); if (!at.has(k)) { at.set(k, all.length); all.push({A, w: all[i].w + s}); } return at.get(k); })); return {all, next, len: all.map(a => a.w.length), go: w => [...w].reduce((x, s) => next[x][s], 0)}; };
const two = [2, 0], none = [0, 0], one = [-1, 0], phi = [0, -1], line = (n, first = one, back = first) => Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => i === j ? two : Math.abs(i - j) > 1 ? none : i + j === 1 ? (i ? back : first) : one));
const up = (W, m, s) => { const r = new Map(); for (const [x, p] of m) { const y = W.next[x][s], d = W.len[y] > W.len[x] ? 0 : 1; for (const z of [x, y]) r.set(z, add(r.get(z) || [], p, 1, d)); } return r; };
const recipe = W => { const B = [new Map([[0, [1]]])]; W.all.forEach((a, y) => { if (!y) return; const s = +a.w.at(-1), m = up(W, B[W.next[y][s]], s); for (const x of [...m.keys()].filter(x => x !== y).sort((a, b) => W.len[b] - W.len[a])) { const d = W.len[y] - W.len[x], c = d % 2 ? 0 : m.get(x)[d / 2]; if (c) for (const [z, p] of B[x]) m.set(z, add(m.get(z) || [], p, -c, d / 2)); } B[y] = new Map([...m].filter(([, p]) => p.length)); }); return B; };
const L = film('stanley-15-problem'), idx = w => [...w].map(c => 'st'.indexOf(c)).join('');
{
  const W = world(line(2)), B = recipe(W), raw = [...'sts'].reduce((m, c) => up(W, m, 'st'.indexOf(c)), new Map([[0, [1]]])); ok.equal(W.all.length, 6); ok.equal(new Set(J(L.SIX).map(w => W.go(idx(w)))).size, 6); J(L.SIX).forEach(w => ok.equal(W.len[W.go(idx(w))], w.length)); ok.equal(W.go('010'), W.go('101'));
  for (const w of L.SIX) { const x = W.go(idx(w)); ok.deepEqual(raw.get(x), J(L.BEFORE[w])); ok.deepEqual(add(J(L.BEFORE[w]), J(L.TAKEN[w] || []), -1), J(L.AFTER[w])); ok.deepEqual(B[W.go('010')].get(x), J(L.AFTER[w])); }
  // The six orders: s swaps the first two places, t the last two.
  J(L.SIX).forEach((w, i) => { const a = [1, 2, 3]; for (const c of w) { const p = c === 's' ? 0 : 1; [a[p], a[p + 1]] = [a[p + 1], a[p]]; } ok.equal(a.join(''), L.SHUFFLES[i]); });
}
{
  const W = world(line(4 - 1)), B = recipe(W), name = x => { const a = [1, 2, 3, 4]; for (const c of W.all[x].w) [a[+c], a[+c + 1]] = [a[+c + 1], a[+c]]; return a.join(''); }, y = W.all.findIndex((_, i) => name(i) === L.TOP); ok.equal(W.all.length, 24);
  ok.deepEqual([...B[y].keys()].map(name).sort(), J(L.BELOW).sort()); ok.deepEqual([...B[y]].filter(([, p]) => S(p) === '[1,1]').map(([x]) => name(x)).sort(), J(L.GOLD).sort()); ok.deepEqual([...new Set(B.flatMap(m => [...m.values()].map(S)))].sort(), ['[1,1]', '[1]']);
}
{
  const W = [world(line(3)), world(line(4)), world(line(3, [-2, 0], one)), world(line(3, phi, phi))]; ok.deepEqual(W.map(w => w.all.length), [24, 120, 48, 120]);
  W.forEach((w, i) => { const B = recipe(w), P = B.flatMap(m => [...m.values()]); ok.ok(P.every(p => p.every(v => v >= 0 && Number.isInteger(v)))); ok.ok(P.some(p => S(p) === S(L.EXAMPLES[i][1])), L.EXAMPLES[i][0]); B.forEach((m, y) => m.forEach((p, x) => ok.ok(x === y ? S(p) === '[1]' : 2 * (p.length - 1) <= w.len[y] - w.len[x] - 1))); });
  // The spheres: as many rooms as the group has elements, and as many rooms of each length; the drawn mirrors are exactly those of the group.
  [['cube', 2, 9], ['ico', 3, 15]].forEach(([k, i, m]) => { const count = l => l.reduce((o, v) => { o[v] = (o[v] || 0) + 1; return o; }, {}); ok.equal(L.MIRRORS[k].length, m); ok.deepEqual(count(J(L.ROOMS[k])), count(W[i].len)); });
  // The solid for four things: 36 edges, each one exchange of neighbours.
  ok.equal(L.EDGES4.length, 36); for (const [a, b] of J(L.EDGES4)) { const d = [0, 1, 2, 3].filter(i => a[i] !== b[i]); ok.ok(d.length === 2 && d[1] === d[0] + 1 && a[d[0]] === b[d[1]] && a[d[1]] === b[d[0]]); }
  ok.equal(L.EDGES, 30); for (const m of [4, 5]) { let a = 0; for (let i = 0; i < 2 * m; i++) a += 180 / m; ok.equal(a, 360); }
}
{
  const F = film('stanley-15-solution'), choose = [1, 3, 3, 1]; ok.deepEqual(J(F.PRODUCT), choose); ok.deepEqual(J(F.PIECE), [0, 1, 2, 3].map(d => J(L.SIX).filter(w => w.length === d).length)); ok.deepEqual(J(F.REST), [0, 1, 1, 0]);
  // r·c = c·s(r) + r(s)·d and r·d = d·r. A linear r is given by its values at the two mirrors; what comes out on the right is set to 0.
  const roots = k => [[2, -k], [-k, 2]], turn = (r, s, k) => r.map((v, i) => v - r[s] * roots(k)[s][i]), step = (v, word, k, z) => { const o = {}; const put = (w, x) => { if (x) o[w] = (o[w] || 0) + x; }; for (const w in v) for (const [from, f] of [[0, 1], [1, z]]) { let r = [1, 1]; for (let i = from; i < 2; i++) if (w[i] === 'c') { put(w.slice(0, i) + 'd' + w.slice(i + 1), v[w] * f * r[word[i]]); r = turn(r, word[i], k); } } return o; };
  for (const w of ['cc', 'cd', 'dc', 'dd']) ok.deepEqual(step({[w]: 1}, [0, 1], 1, 0), J(F.UP[w])); ok.equal(step(step({cc: 1}, [0, 1], 1, 0), [0, 1], 1, 0).dd, F.BOTTOM); ok.equal(F.BOTTOM, 3); ok.deepEqual(step({dc: 1, cd: -1}, [0, 1], 1, 0), {dd: 0});
  for (const z of [0, .5, 1, 2, 3]) { ok.equal(step(step({cc: 1}, [0, 1], 1, z), [0, 1], 1, z).dd, F.good(z)); ok.equal(step(step({cc: 1}, [0, 0], 1, z), [0, 0], 1, z).dd || 0, F.bad(z)); ok.ok(F.good(z) > 0); }
  // The numbers on the middle floor: (u, L cc) must be the same as (L u, cc), and d·d gives 0 or, moved to the left, -k.
  const M = J(F.MID), pair = (a, b) => sum(Object.keys(a).flatMap(x => Object.keys(b).map(y => a[x] * b[y] * M[x][y]))); for (const w of ['cd', 'dc']) ok.equal(pair({[w]: 1}, J(F.UP.cc)), F.UP[w].dd); ok.equal(M.dc.dc, -1); ok.equal(pair(J(F.PRIM), J(F.PRIM)), F.SECOND); ok.equal(F.SECOND, -3);
  for (const [x, y] of [[.3, .9], [-.7, .2], [1, -1]]) { ok.ok(Math.abs(F.SYM(x, y) + F.ANTI(x, y) - F.F3(x, y)) < 1e-12); ok.ok(Math.abs(F.SYM(x, y) - F.SYM(y, x)) < 1e-12); ok.ok(Math.abs(F.ANTI(x, y) + F.ANTI(y, x)) < 1e-12); }
  // T on the two-dimensional module: the inverse used for the bar map.
  for (const q of [.5, 1, 3]) { const T = [[0, q], [1, q - 1]], I = [[(1 - q) / q, 1], [1 / q, 0]], m = (A, B) => A.map(r => B[0].map((_, j) => r[0] * B[0][j] + r[1] * B[1][j])); m(T, I).flat().forEach((v, i) => ok.ok(Math.abs(v - [1, 0, 0, 1][i]) < 1e-12)); I.flat().forEach((v, i) => ok.ok(Math.abs(v - (T.flat()[i] / q + [1, 0, 0, 1][i] * (1 / q - 1))) < 1e-12)); }
  ok.ok(Math.abs(2 * Math.cos(Math.PI / 3) - 1) < 1e-12); const N = [[5, 1, 2], [1, 4, 1], [2, 1, 6]]; ok.ok(N[0][0] > 0 && 5 * 4 - 1 > 0 && 5 * 23 - 1 * 4 + 2 * (1 - 8) > 0);
}
};
