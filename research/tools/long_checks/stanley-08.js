/* Builds every shape from cubes on a grid, counts its cells, and follows the definition of the list. */
module.exports = ({film, ok: assert, sum}) => {
  const ok = (v, m) => assert.ok(v, m), J = JSON.stringify, S = n => Array.from({length: n}, (_, i) => i), p = film('stanley-08-problem');
  // a cell: for each direction where it starts and whether it is 0 or 1 long
  const dim = c => sum(c.map(v => v[1])), below = c => c.reduce((a, [x, l]) => a.flatMap(b => (l ? [[x, 1], [x, 0], [x + 1, 0]] : [[x, 0]]).map(t => [...b, t])), [[]]), closure = L => [...new Map(L.flatMap(below).map(c => [J(c), c])).values()];
  const solidCube = q => q.map(x => [x, 1]), skin = L => { const n = new Map(); L.forEach(q => below(q).filter(c => dim(c) === dim(q) - 1).forEach(c => n.set(J(c), (n.get(J(c)) || 0) + 1))); return closure([...n].filter(e => e[1] === 1).map(e => JSON.parse(e[0]))); };
  const mul = (a, b) => { const r = Array(a.length + b.length - 1).fill(0); a.forEach((x, i) => b.forEach((y, j) => { r[i + j] += x * y; })); return r; }, power = (b, n) => S(n).reduce(a => mul(a, b), [1]), add = (a, b) => S(Math.max(a.length, b.length)).map(i => (a[i] || 0) + (b[i] || 0));
  const inside = (v, c) => v.every(([x], i) => c[i][1] ? x === c[i][0] || x === c[i][0] + 1 : x === c[i][0]);
  const study = X => { const d = Math.max(...X.map(dim)) + 1, f = S(d).map(i => X.filter(c => dim(c) === i).length), chi = sum(f.map((n, i) => (-1) ** i * n)) - 1; let H = [0]; X.filter(c => !dim(c)).forEach(v => { const near = X.filter(c => inside(v, c)); S(d).forEach(i => { H = add(H, mul([...S(i).map(() => 0), near.filter(c => dim(c) === i).length], power([1, -1], d - 1 - i))); }); }); const top = [2 ** (d - 1), ...S(d).map(i => H[i]), (-2) ** (d - 1) * chi], h = []; top.forEach((v, i) => h.push(v - (h[i - 1] || 0))); ok(Math.abs(h.pop()) < 1e-9, 'dividing by 1 + x leaves nothing'); return {d, f, H, h, end: top.at(-1)}; };
  const same = (X, L, name) => { const r = study(X); ok(J(r.H) === J(L.mid) && J(r.h) === J(L.out) && r.end === L.run.at(-1) && L.rest === 0, name + ' ' + J(r)); ok(r.h[1] === r.f[0] - 2 ** (r.d - 1), 'h1'); return r; };
  const cube = same(skin([solidCube([0, 0, 0])]), p.LISTS.cube, 'cube'), two = same(skin([[0, 0, 0], [1, 0, 0]].map(solidCube)), p.LISTS.two, 'two cubes'); ok(J(cube.f) === J(p.COUNTS.cube) && J(two.f) === J(p.COUNTS.two) && p.faces === 10, 'counts');
  same(closure([[0, 0], [1, 0], [0, 1], [1, 1]].map(solidCube)), p.LISTS.sheet, 'sheet'); same(closure([[0, 0], [1, 1]].map(solidCube)), p.LISTS.touch, 'touching squares'); ok(p.LISTS.touch.out[2] === -1, 'a minus');
  const high = same(skin([solidCube([0, 0, 0, 0])]), p.LISTS.high, 'four-dimensional cube'), high2 = same(skin([[0, 0, 0, 0], [1, 0, 0, 0]].map(solidCube)), p.LISTS.highTwo, 'two of them'); ok(high.f[3] === 8 && high2.d === 4, '8 solid cubes'); ok(J(high2.h) === '[8,16,16,16,8]' && 32 - 24 + 8 === high2.h[2], 'the formula shown');
  [cube, two, high, high2].forEach(r => ok(J(r.h) === J([...r.h].reverse()) && S(Math.floor(r.d / 2)).every(i => r.h[i] <= r.h[i + 1]), 'same from both ends, up to the middle'));
  // more shapes: any connected heap of cubes grown one at a time that stays a ball gives a skin like a sphere
  [[[0, 0, 0], [1, 0, 0], [1, 1, 0]], [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]], S(8).map(m => [m & 1, m >> 1 & 1, m >> 2])].forEach(L => { const r = study(skin(L.map(solidCube))); ok(r.h.every(v => v >= 0) && r.h[1] >= r.h[0] && J(r.h) === J([...r.h].reverse()), 'more skins'); });
  // the octahedron
  { const f = [1, 6, 12, 8]; let h = [0]; f.forEach((n, i) => { h = add(h, mul([...S(i).map(() => 0), n], power([1, -1], 3 - i))); }); ok(J(h) === J(p.OCT) && J(p.OCT) === '[1,3,3,1]' && J(p.COUNTS.octa) === '[6,12,8]', 'octahedron'); }
};
