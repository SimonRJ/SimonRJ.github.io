// Stanley-21: chromatic sums worked out by colouring everything, turned into the blocks e by counting 0-1 tables, and Hikita's game played with exact fractions.
module.exports = ({film, ok, J, S, sum}) => {
const range = n => Array.from({length: n}, (_, i) => i), gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a), fact = n => n < 2 ? 1 : n * fact(n - 1), parts = (n, m = n) => n ? range(Math.min(n, m)).flatMap(i => parts(n - Math.min(n, m) + i, Math.min(n, m) - i).map(p => [Math.min(n, m) - i, ...p])) : [[]];
// How often the product with powers m appears when e_l is multiplied out.
const memo = {}, tables = (l, m) => memo[l + '|' + m] ??= !l.length ? +m.every(x => !x) : (() => { let t = 0; const go = (i, left, mm) => { if (!left) t += tables(l.slice(1), mm); else if (i < mm.length) { go(i + 1, left, mm); if (mm[i]) go(i + 1, left - 1, mm.map((v, j) => v - (i === j))); } }; go(0, l[0], m); return t; })();
const colour = (n, E) => { const c = Array(n).fill(0), out = {}; const go = i => { if (i === n) { const a = range(n).map(v => c.filter(x => x === v).length); if (a.every((v, j) => !j || a[j - 1] >= v)) { const k = a.filter(Boolean); out[k] = (out[k] || 0) + 1; } return; } for (let x = 0; x < n; x++) if (!E.some(([a, b]) => Math.max(a, b) === i && c[Math.min(a, b)] === x)) { c[i] = x; go(i + 1); } }; go(0); return out; };
const weights = (n, E) => { const left = colour(n, E), P = parts(n), out = {}; for (const m of P) { const l = range(m[0]).map(i => m.filter(x => x > i).length), v = left[m] || 0; if (v) { out[l] = v; P.forEach(p => { left[p] = (left[p] || 0) - v * tables(l, p); }); } } ok.ok(Object.values(left).every(v => !v)); return out; };
const lines = list => list.flatMap((r, j) => range(j).filter(i => i >= r).map(i => [i, j])), same = (a, b) => ok.deepEqual(Object.fromEntries(Object.entries(J(a)).sort()), Object.fromEntries(Object.entries(J(b)).sort()));
const L = film('stanley-21-problem'), F = film('stanley-21-solution');
for (const [k, n] of [['PATH3', 3], ['TRIANGLE', 3], ['CLAW', 4], ['RING', 4], ['PATH4', 4]]) same(weights(n, J(L[k])), L.SUMS[k]);
{
  const T = J(L.TWELVE); ok.equal(T.length, 12); ok.equal(new Set(T.map(String)).size, 12); ok.ok(T.every(c => c[0] !== c[1] && c[1] !== c[2])); ok.equal(T.filter(c => new Set(c).size === 3).length, 6); ok.equal(L.mono([0, 1, 0]), 'x₁²x₂');
  const sticks = J(L.STICKS), over = sticks.flatMap((a, i) => sticks.flatMap((b, j) => i < j && b < a + L.LEN ? [[i, j]] : [])); ok.deepEqual(J(L.OVER), over); ok.deepEqual(over, [[0, 1], [1, 2], [2, 3]]);
  // Arrow pictures of four dots in a row, by their number of sinks.
  const sinks = {}; for (let m = 0; m < 8; m++) { const n = range(4).filter(i => (i === 0 || m >> (i - 1) & 1) && (i === 3 || !(m >> i & 1))).length; sinks[n] = (sinks[n] || 0) + 1; } same(sinks, L.SINKS); const W = weights(4, J(L.PATH4)); for (const j of [1, 2]) ok.equal(sum(Object.keys(W).filter(k => k.split(',').length === j).map(k => W[k])), sinks[j]);
  // Rule sets with 4 and 5 things and no 3 + 1: never a minus. With 3 + 1 you find one.
  for (const n of [4, 5]) { const pairs = range(n).flatMap(j => range(j).map(i => [i, j])); let bad = 0, seen = new Set(); for (let m = 0; m < 2 ** pairs.length; m++) { const lt = range(n).map(() => Array(n).fill(false)); pairs.forEach(([i, j], t) => { if (m >> t & 1) lt[i][j] = true; }); if (range(n).some(a => range(n).some(b => lt[a][b] && range(n).some(c => lt[b][c] && !lt[a][c])))) continue; const free = !range(n).some(a => range(n).some(b => lt[a][b] && range(n).some(c => lt[b][c] && range(n).some(d => d !== a && d !== b && d !== c && ![a, b, c].some(x => lt[x][d] || lt[d][x]))))), E = pairs.filter(([i, j]) => !lt[i][j]), neg = Object.values(weights(n, E)).some(v => v < 0); if (free) ok.ok(!neg); else bad += neg; } ok.ok(bad > 0); }
}
{
  // The game with exact fractions [top, bottom].
  const mul = ([a, b], [c, d]) => { const g = gcd(a * c, b * d) || 1, t = Math.sign(b * d) || 1; return [t * a * c / g, t * b * d / g]; }, add = ([a, b], [c, d]) => mul([a * d + b * c, b * d], [1, 1]);
  const game = list => { let all = new Map([[S([]), [1, 1]]]); list.forEach((r, i) => { const next = new Map(); for (const [k, p] of all) { const pile = JSON.parse(k), is = c => c === 0 || (c <= pile.length && pile[c - 1].length > 0 && pile[c - 1].at(-1) > r), w = [], b = []; for (let c = 1; c <= pile.length + 1; c++) { if (!is(c) && is(c - 1)) w.push(c); if (is(c) && !is(c - 1)) b.push(c); } let one = [0, 1]; for (const c of w) { let q = [1, 1]; b.forEach(x => { q = mul(q, [c - x, 1]); }); w.filter(x => x !== c).forEach(x => { q = mul(q, [1, c - x]); }); ok.ok(q[0] > 0); one = add(one, q); const P = pile.map(x => [...x]); while (P.length < c) P.push([]); P[c - 1].push(i + 1); const n = S(P); next.set(n, add(next.get(n) || [0, 1], mul(p, q))); } ok.deepEqual(one, [1, 1]); } all = next; }); return all; };
  const shape = P => range(Math.max(...P.map(c => c.length))).map(i => P.filter(c => c.length > i).length), result = list => { const o = {}; for (const [k, p] of game(list)) { const l = shape(JSON.parse(k)); o[l] = add(o[l] || [0, 1], mul(p, [l.reduce((a, x) => a * fact(x), 1), 1])); } return Object.fromEntries(Object.entries(o).map(([k, [a, b]]) => { ok.equal(b, 1); return [k, a]; })); };
  const lists = n => { let l = [[0]]; for (let j = 1; j < n; j++) l = l.flatMap(a => range(j + 1).filter(v => v >= a.at(-1)).map(v => [...a, v])); return l; };
  let count = 0; for (let n = 1; n <= 6; n++) for (const l of lists(n)) { count++; same(result(l), weights(n, lines(l))); } ok.equal(count, 1 + 2 + 5 + 14 + 42 + 132); ok.equal(count + 429, 625);
  for (const [list, ends] of [[J(F.THREE), J(F.ENDS3)], [J(F.FOUR), J(F.ENDS4)]]) { const g = game(list); ok.equal(ends.length, g.size); ends.forEach(({pile, p}) => { const [a, b] = g.get(S(pile)); ok.ok(Math.abs(p - a / b) < 1e-12); }); }
  const at = w => k => w[k] || 0, X = l => weights(3, lines(l)), mid = X(J(F.THREE)), le = X(J(F.LEFT)), ri = X(J(F.RIGHT)); for (const k of ['3', '2,1', '1,1,1']) ok.equal(2 * at(mid)(k), at(le)(k) + at(ri)(k));
  // The three pictures of talks really have these lists, with talks of length 64.
  J(F.MOVES).forEach(([t, n]) => ok.equal(t.map(b => t.filter(a => a + 64 <= b).length).join(', '), n));
  same(weights(4, J(L.RING)), F.MIX.RING); same(weights(4, lines([0, 0, 0, 0])), F.MIX.FULL); same(weights(4, lines([0, 0, 2, 2])), F.MIX.PAIRS); for (const k of ['4', '3,1', '2,2']) ok.equal(2 * at(J(F.MIX.RING))(k), at(J(F.MIX.FULL))(k) + at(J(F.MIX.PAIRS))(k));
  for (let n = 1; n <= 5; n++) for (const l of lists(n)) { const w = weights(n, lines(l)); let t = [0, 1]; for (const k in w) t = add(t, [w[k], k.split(',').map(Number).reduce((a, x) => a * fact(x), 1)]); ok.deepEqual(t, [1, 1]); }
}
{
  // The landscapes in space: letters of the colourings with three colours, and of the blocks.
  const all = (n, E, k) => { let L = [[]]; for (let i = 0; i < n; i++) L = L.flatMap(c => range(k).filter(x => !E.some(([a, b]) => Math.max(a, b) === i && c[Math.min(a, b)] === x)).map(x => [...c, x])); return L; }, P3 = all(3, J(L.PATH3), 3);
  for (let a = 0; a < 4; a++) for (let b = 0; a + b < 4; b++) { const e = [a, b, 3 - a - b], n = P3.filter(c => e.every((v, i) => c.filter(x => x === i).length === v)).length; ok.equal(L.PATHLAND(...e), n); ok.equal(L.prod([2, 1], e) + 3 * L.prod([3], e), n); for (const l of [[3], [2, 1], [1, 1, 1]]) { ok.equal(L.prod(l, e), tables(l, e)); ok.equal(F.prod(l, e), tables(l, e)); } }
  // The little table for the claw.
  ok.deepEqual([[4], [3, 1], [2, 2], [2, 1, 1]].map(l => [tables(l, [3, 1]), tables(l, [2, 2])]), [[0, 0], [0, 0], [0, 1], [1, 2]]); const CL = all(4, J(L.CLAW), 2); ok.equal(CL.filter(c => sum(c) === 1).length, 1); ok.equal(CL.filter(c => sum(c) === 2).length, 0);
  // All eight arrow pictures, their sinks; the ring is not a list of equal talks.
  const A = J(L.ARROWS); ok.equal(new Set(A.map(S)).size, 8); ok.ok(A.every(a => a.every((e, i) => S([...e].sort()) === S([i, i + 1])) && S([...L.sinksOf(a)]) === S(range(4).filter(v => a.every(e => e[0] !== v))))); ok.equal(A.filter(a => L.sinksOf(a).length === 1).length, 4);
  // The list 0,0,0,1 and the shares.
  const E = J(F.ENDSE).map(({pile, p}) => [S(pile), Math.round(p * 3)]); ok.deepEqual(E.sort(), [['[[1,4],[2],[3]]', 1], ['[[1],[2],[3],[4]]', 2]].sort()); same(weights(4, lines([0, 0, 0, 1])), {'4': 16, '3,1': 2}); ok.ok(F.SHARES.every(([, , l]) => Math.abs(sum(l.map(([a, b]) => a / b)) - 1) < 1e-12));
  // With q (count the lines that go up): (1 + q + q^2) e3 + q e2 e1 for three dots in a row.
  for (const e of [[1, 1, 1], [2, 1, 0], [1, 2, 0], [0, 1, 2]]) { const w = [0, 0, 0]; P3.filter(c => e.every((v, i) => c.filter(x => x === i).length === v)).forEach(c => w[(c[0] < c[1]) + (c[1] < c[2])]++); ok.deepEqual(w, [0, 1, 2].map(k => tables([3], e) + (k === 1) * tables([2, 1], e))); }
}
};
