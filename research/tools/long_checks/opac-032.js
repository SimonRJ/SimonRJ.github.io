// OPAC-032: fences, trees, the hexagon and its counts, the flipped network, and the sizes of the three algebras, from the definitions.
module.exports = ({film, ok, S, sum}) => {
const P = film('opac-032-problem'), T = (n, c) => ok.ok(c, n), span = n => [...Array(n).keys()], near = x => Math.abs(x) < 1e-9;
const subsets = n => span(2 ** n).map(m => span(n).filter(i => m >> i & 1));
const rankOf = M => { M = M.map(r => r.slice()); let r = 0; for (let c = 0; c < (M[0] || []).length; c++) { const p = M.findIndex((v, i) => i >= r && Math.abs(v[c]) > 1e-8); if (p < 0) continue; [M[r], M[p]] = [M[p], M[r]]; for (let i = r + 1; i < M.length; i++) { const f = M[i][c] / M[r][c]; for (let j = c; j < M[r].length; j++) M[i][j] -= f * M[r][j]; } r++; } return r; };
const exps = (n, d) => n === 1 ? [[d]] : span(d + 1).flatMap(a => exps(n - 1, d - a).map(r => [a, ...r])), fact = n => n < 2 ? 1 : n * fact(n - 1);
const d = (E, I) => E.filter(([a, b]) => I.includes(a) !== I.includes(b)).length;
// Size of the algebra in each degree: all monomials minus the span of (sum of x_i in I)^(d_I + k) times monomials.
function sizes(n, E, k) { const out = []; for (let D = 0; ; D++) { const M = exps(n, D), at = new Map(M.map((e, i) => [S(e), i])), rows = []; for (const J of subsets(n)) { if (!J.length) continue; const I = J.map(i => i + 1), p = d(E, I) + k; if (p > D) continue; for (const m of exps(n, D - p)) { const row = Array(M.length).fill(0); for (const e of exps(J.length, p)) { const v = m.slice(); J.forEach((j, q) => { v[j] += e[q]; }); row[at.get(S(v))] += fact(p) / e.reduce((a, b) => a * fact(b), 1); } rows.push(row); } } const v = M.length - (rows.length ? rankOf(rows) : 0); if (!v) return out; out.push(v); } }
const parts = (n, E) => { const c = span(n); E.forEach(([a, b]) => { const x = c[a], y = c[b]; c.forEach((v, i) => { if (v === x) c[i] = y; }); }); return new Set(c).size; }, free = (n, E, J) => parts(n, J.map(i => E[i])) === n - J.length;
const forests = (n, E) => subsets(E.length).filter(J => free(n, E, J)), trees = (n, E) => forests(n, E).filter(J => J.length === n - 1).length;
T('fences', P.FENCES.length === 3 && P.FENCES.every(([I, v]) => v === d(P.TRI, I) && v === 2));
T('triangle', S(sizes(2, P.TRI, 0)) === '[1,2]' && S(sizes(2, P.TRI, 1)) === '[1,2,3,1]' && S(sizes(2, P.TRI, -1)) === '[1]' && forests(3, P.TRI).length === 7 && trees(3, P.TRI) === 3);
T('a tail vanishes', S(sizes(3, P.LEAF, 0)) === S(sizes(2, P.TRI, 0)));
T('trees', P.TREES[0] === 3 && P.TREES[1] === P.TREES[2] && P.TREES[1] === trees(4, P.TW1) && trees(4, P.TW2) === P.TREES[1]);
T('central size is the number of trees', [[3, P.TRI], [4, P.LEAF], [4, P.TW1], [4, P.TW2], [5, P.G1], [5, P.G2]].every(([n, E]) => sum(sizes(n - 1, E, 0)) === trees(n, E)));
const loops = (n, E) => S(forests(n, E)); T('the flip keeps every loop, link for link', loops(4, P.TW1) === loops(4, P.TW2)); const deg = E => S(span(4).map(i => E.flat().filter(v => v === i).length).sort()); T('but the network is another one', deg(P.TW1) !== deg(P.TW2));
T('two tails', loops(5, P.G1) === loops(5, P.G2) && S(sizes(4, P.G1, 1)) === S(sizes(4, P.G2, 1)));
// The hexagon: all sums of the three sticks, its grid points, its area and the point inside.
const H = P.HEX, area = Math.abs(H.reduce((a, p, i) => { const q = H[(i + 1) % H.length]; return a + p[0] * q[1] - p[1] * q[0]; }, 0)) / 2; T('hexagon', H.length === 6 && near(area - 3));
const side = p => H.map((a, i) => { const b = H[(i + 1) % 6]; return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0]); }), all = span(7).flatMap(a => span(7).map(b => [a - 3, b - 3])), inn = all.filter(p => side(p).every(v => v >= 0)); T('grid points', inn.length === 7 && S(inn.map(S).sort()) === S(P.SEVEN.map(p => S([...p])).sort()) && S(inn.filter(p => side(p).every(v => v > 0))) === '[[1,0]]');
T('three diamonds', P.TILES.length === 3 && P.TILES.every(t => near(Math.abs(t.reduce((a, p, i) => { const q = t[(i + 1) % 4]; return a + p[0] * q[1] - p[1] * q[0]; }, 0)) / 2 - 1) && t.every(p => side(p).every(v => v >= 0))));
// In the external algebra x1^2 x2 = -x1 x2^2, so (a x1 + b x2)^3 = 3ab(a - b) x1^2 x2.
T('compass', span(48).every(i => { const t = 2 * Math.PI * i / 48, a = Math.cos(t), b = Math.sin(t); return near(P.cube(t) - 3 * a * b * (a - b)) && near(P.cube(t)) === [0, 6, 12].includes(i % 24); }));
T('cycles have the internal algebra 1', P.ONES.every((E, i) => E.length === i + 3 && S(sizes(i + 2, E, -1)) === '[1]'));
};
