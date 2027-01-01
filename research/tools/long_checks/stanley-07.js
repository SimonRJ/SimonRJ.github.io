// Stanley-07: the cd-index. Chains counted in the net itself, the cd-expression found by comparing ab-words, and Karu's recipe carried out separately.
module.exports = ({film, ok, J, S, sum}) => {
const cubeNet = n => { const L = Array.from({length: n + 1}, () => []); for (let m = 0; m < 3 ** n; m++) { const w = Array.from({length: n}, (_, i) => Math.floor(m / 3 ** i) % 3), dim = w.filter(x => x === 2).length; if (dim < n) L[dim + 1].push(Array.from({length: 2 ** n}, (_, v) => v).filter(v => w.every((x, i) => x === 2 || (v >> i & 1) === x))); } L[0] = [[]]; return L; };
const gon = n => [[[]], [...Array(n).keys()].map(i => [i]), [...Array(n).keys()].map(i => [i, (i + 1) % n])], sub = (a, b) => a.every(v => b.includes(v));
const flag = (L, set) => { let w = [[null, 1]]; let level = 0, from = [[[], 1]]; for (const k of set) { from = L[k].map(f => [f, sum(from.filter(([e]) => sub(e, f)).map(x => x[1]))]); } return sum(from.map(x => x[1])); };
const sets = n => Array.from({length: 2 ** n}, (_, m) => [...Array(n).keys()].filter(i => m >> i & 1).map(i => i + 1)), beta = (L, n) => Object.fromEntries(sets(n).map(T => [Array.from({length: n}, (_, i) => T.includes(i + 1) ? 'b' : 'a').join(''), sum(sets(n).filter(s => sub(s, T)).map(s => (-1) ** (T.length - s.length) * flag(L, s)))]));
const words = n => n < 0 ? [] : n ? [...words(n - 1).map(w => w + 'c'), ...words(n - 2).map(w => w + 'd')] : [''], expand = w => [...w].reduce((out, x) => out.flatMap(o => (x === 'c' ? ['a', 'b'] : ['ab', 'ba']).map(y => o + y)), ['']);
const cd = (L, n) => { const b = {...beta(L, n)}, out = {}; const W = words(n);     // peel: solve the linear equations by elimination
  const rows = Object.keys(b).map(k => [...W.map(w => expand(w).filter(x => x === k).length), b[k]]); let r = 0; const piv = []; for (let c = 0; c < W.length; c++) { const p = rows.findIndex((x, i) => i >= r && Math.abs(x[c]) > 1e-9); ok.ok(p >= 0); [rows[r], rows[p]] = [rows[p], rows[r]]; const q = rows[r][c]; rows[r] = rows[r].map(x => x / q); rows.forEach((x, i) => { if (i !== r && x[c]) { const f = x[c]; rows[i] = x.map((v, j) => v - f * rows[r][j]); } }); piv.push(c); r++; } ok.ok(rows.slice(r).every(x => Math.abs(x.at(-1)) < 1e-9)); W.forEach((w, i) => { out[w] = Math.round(rows[i].at(-1)); ok.ok(Math.abs(rows[i].at(-1) - out[w]) < 1e-9); }); return out; };
// Karu's recipe, written once more: a table is a list of levels.
const peel = (L, w) => { let t = L.map(l => l.map(() => 1)); for (const x of [...w].reverse()) { t = t.slice(0, -1); if (x === 'd') { const m = t.length - 1; t = t.map((l, k) => l.map((v, i) => { let e = 0; for (let j = k; j <= m; j++) t[j].forEach((u, q) => { if (sub(L[k][i], L[j][q])) e += (-1) ** (m - j) * u; }); return e - v; })); ok.ok(t.at(-1).every(v => v === 0)); t = t.slice(0, -1); } } return t[0][0]; };
{
  const L = film('stanley-07-problem'), N = cubeNet(3), A = J(L.SETS); ok.equal(A.length, 8); ok.deepEqual(J(L.F), A.map(s => flag(N, s))); ok.deepEqual(J(L.F), [1, 8, 12, 6, 24, 24, 24, 48]);
  const b = beta(N, 3), key = T => [1, 2, 3].map(i => T.includes(i) ? 'b' : 'a').join(''); ok.deepEqual(J(L.H), A.map(T => b[key(T)])); A.forEach(T => ok.equal(b[key(T)], b[key([1, 2, 3].filter(i => !T.includes(i)))]));
  ok.deepEqual(cd(N, 3), J(L.CD)); ok.deepEqual(J(L.CD), {ccc: 1, dc: 6, cd: 4}); ok.deepEqual(cd(cubeNet(4), 4), J(L.FOUR));
  for (let n = 3; n < 9; n++) { const G = gon(n); ok.deepEqual(J(L.gonF(n)), [[], [1], [2], [1, 2]].map(s => flag(G, s))); ok.deepEqual(cd(G, 2), {cc: 1, d: n - 2}); ok.equal(L.gonD(n), n - 2); ok.deepEqual(J(L.gonH(n)), [1, n - 1, n - 1, 1]); }
  // every solid in the film: levels from its list of faces, Euler, and the cd-index from its flags
  J(L.SOLIDS).forEach(([name, nv, nw, v, w, faces]) => { const E = [...new Set(faces.flatMap(f => f.map((a, i) => [a, f[(i + 1) % f.length]].sort((x, y) => x - y).join())))].map(e => e.split(',').map(Number)); ok.ok(nv === v && nw === w && v - E.length + w === 2, name); ok.deepEqual(cd([[[]], [...Array(v).keys()].map(i => [i]), E, faces], 3), {ccc: 1, dc: v - 2, cd: w - 2}); });
  // two separate small spheres of dimension 3: Eulerian, but the number before dd is -4
  const tower = j => [1, 2, 3, 4].map(l => [0, 1].map(i => [...Array(2 * l - 2).keys()].map(x => x + 10 * j).concat(10 * j + 2 * l - 2 + i))), T1 = tower(0), T2 = tower(1), two = [[[]], ...T1.map((x, l) => [...x, ...T2[l]])], one = [[[]], ...T1]; ok.equal(cd(two, 4).dd, -4); ok.equal(cd(one, 4).dd, 0); ok.deepEqual(J(L.TWICE), {f1: flag(two, [1]), f3: flag(two, [3]), f13: flag(two, [1, 3])}); ok.equal(L.dd(8, 4, 4), -4);
  { const all = [[-1, []], ...two.slice(1).flatMap((l, i) => l.map(x => [i, x])), [4, null]]; all.forEach(([r, a]) => all.forEach(([q, b]) => { if (q > r && (b === null || sub(a, b)) && a) ok.equal(sum(all.filter(([p, x]) => x === null ? b === null : sub(a, x) && (b === null || sub(x, b))).map(([p]) => (-1) ** (p + 4))), 0); })); }
  // The ball made of two halves: every part of a lower level lies in every part of a higher one.
  const f = s => 2 ** s.length, h = T => sum(sets(3).filter(s => sub(s, T)).map(s => (-1) ** (T.length - s.length) * f(s))); ok.ok(sets(3).every(T => h(T) === 1)); ok.equal(expand('ccc').length, 8);
}
{
  const L = film('stanley-07-solution'), N = J(L.CUBENET); ok.deepEqual(N.map(l => l.length), [1, 8, 12, 6]); for (const [w, v] of Object.entries(cd(cubeNet(3), 3))) { ok.equal(peel(cubeNet(3), w), v); ok.equal(L.READ[w], v); }
  for (const [w, v] of Object.entries(cd(cubeNet(4), 4))) ok.equal(peel(cubeNet(4), w), v); for (let n = 3; n < 8; n++) ok.equal(peel(gon(n), 'd'), n - 2); ok.equal(L.FIVE, 3);
  const C = J(L.CDW); ok.deepEqual(C[1][1], Array(8).fill(1)); ok.equal(12 - 8 + 1, 5); ok.equal(C[1][0][0], 4); ok.equal(J(L.DC).at(-1)[0][0], 6);
  { const S4 = [...Array(6).keys()].map(k => [...Array(32).keys()].filter(m => m.toString(2).split('1').length - 1 === k).map(m => [0, 1, 2, 3, 4].filter(i => m >> i & 1))).slice(0, 5); ok.deepEqual([flag(S4, [1, 3]), flag(S4, [1]), flag(S4, [3]), cd(S4, 4).dd], [30, 5, 10, 4]); }
  const e = J(L.EDGE), d = J(L.DIFF); ok.ok(e.every((v, i) => v !== e[(i + 1) % 5])); ok.equal(sum(d), 0); ok.ok(d.every(v => v)); ok.deepEqual(d, [-2, 1, -1, 1, 1]);
  const Q = cubeNet(4); ok.equal(flag(Q, [1]), 16); ok.equal(flag(Q, [3]), 24); ok.equal(flag(Q, [1, 3]), 96); ok.equal(L.QUAD, 20); ok.equal(cd(Q, 4).dd, 20); ok.equal(L.dd(flag(Q, [1, 3]), 16, 24), 20);
}
};
