longFilms.add('stanley-03-partial', K => {
const {span, sum, go, mix, choose, project, solid, CUBE, OCTAHEDRON, HUES, C, on, shape} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pi = Math.PI, whole = f => [...f, 1], COUNT = {square: [4, 4], hexagon: [6, 6], cube: [8, 12, 6], octa: [6, 12, 8], ico: [12, 30, 20], prism: [12, 18, 8], wedge: [6, 9, 5], pyramid: [5, 8, 5]}, FLOOR = span(6).map(i => 3 ** (i + 1));
const HEXP = {points: [1, -1].flatMap(y => span(6).map(i => [Math.cos(pi * i / 3), y * .8, Math.sin(pi * i / 3)])), faces: [span(6), span(6).map(i => i + 6), ...span(6).map(i => [i, (i + 1) % 6, (i + 1) % 6 + 6, i + 6])]};
const WEDGE = {points: [-1, 1].flatMap(x => [[x, -.7, -.9], [x, -.7, .9], [x, .8, 0]]), faces: [[0, 1, 2], [3, 4, 5], [0, 1, 4, 3], [1, 2, 5, 4], [0, 2, 5, 3]]}, PYR = {points: [[-1, -.6, -1], [1, -.6, -1], [1, -.6, 1], [-1, -.6, 1], [0, .9, 0]], faces: [[0, 1, 2, 3], [0, 1, 4], [1, 2, 4], [2, 3, 4], [3, 0, 4]]};
const PH = (1 + Math.sqrt(5)) / 2, ICOP = [[0, 1, PH], [0, 1, -PH], [0, -1, PH], [0, -1, -PH], [1, PH, 0], [1, -PH, 0], [-1, PH, 0], [-1, -PH, 0], [PH, 0, 1], [PH, 0, -1], [-PH, 0, 1], [-PH, 0, -1]], far = (a, b) => sum(a.map((v, i) => (v - b[i]) ** 2)), ICO = {points: ICOP.map(p => p.map(v => v / 1.9)), faces: choose(span(12), 3).filter(([a, b, c]) => [[a, b], [a, c], [b, c]].every(([i, j]) => Math.abs(far(ICOP[i], ICOP[j]) - 4) < 1e-6))};
// If all sides are triangles: how many corners decide everything. And the numbers h that Stanley uses.
const TRI = [6, 8, 10, 12].map(n => [n, 3 * n - 6, 2 * n - 4]), H = f => { const F = [1, f[0], f[1], f[2]]; return span(4).map(k => span(k + 1).reduce((t, i) => t + (-1) ** (k - i) * [1, 1, 2, 6][3 - i] / ([1, 1, 2, 6][k - i] * [1, 1, 2, 6][3 - k]) * F[i], 0)); }, HO = H(COUNT.octa), HI = H(COUNT.ico);
const LINE = span(8).map(i => 18 + 2 * i).map(n => [n, 3.5 * n - 3]), WEAK = span(8).map(i => (3 * Math.sqrt(3) * pi) ** ((i + 1) / 4)), HANNER4 = [[16, 32, 24, 8], [8, 24, 32, 16], [10, 28, 30, 12], [12, 30, 28, 10]];
// The cube with its corners cut to the middles of the edges: mirrors in all three directions. A mark in the middle of every piece.
const CUB = [[0, 1], [0, 2], [1, 2]].flatMap(([a, b]) => [1, -1].flatMap(x => [1, -1].map(y => { const p = [0, 0, 0]; p[a] = x; p[b] = y; return p; }))), CEDGE = choose(CUB, 2).filter(([a, b]) => far(a, b) === 2), avg = P => P[0].map((_, i) => sum(P.map(p => p[i])) / P.length), CSQ = [0, 1, 2].flatMap(a => [1, -1].map(v => CUB.filter(p => p[a] === v))), CTR = span(8).map(m => CUB.filter(p => p.every((v, i) => v * (m >> i & 1 ? 1 : -1) >= 0))), MARKS = [...CUB, ...CEDGE.map(avg), ...CSQ.map(avg), ...CTR.map(avg), [0, 0, 0]], zone = p => p.map(v => Math.abs(v) < 1e-9 ? 0 : Math.sign(v)), ZONES = span(27).map(i => [i % 3 - 1, Math.floor(i / 3) % 3 - 1, Math.floor(i / 9) - 1]);
const flat = (g, P, y, cx, cy, u, turn, hue, dots = 5) => { const Q = P.map(([x, z]) => { const p = project([x, y, z], turn); return [cx + p[0] * u, cy + p[1] * u]; }); g.area(Q, ...hue, 3.4); Q.forEach(p => g.disc(...p, dots, C.gold, C.brown, 2)); return Q; }, at3 = (p, cx, cy, u, turn) => { const q = project(p, turn); return [cx + q[0] * u, cy + q[1] * u]; }, HEX = span(6).map(i => [Math.cos(pi * i / 3), Math.sin(pi * i / 3)]);
return {name: 'The floor of three to the d: the partial solution', poster: 40, logic: {COUNT, FLOOR, TRI, HO, HI, LINE, WEAK, HANNER4, MARKS, ICO: ICO.points, ICOF: ICO.faces, SOLIDS: [[HEXP, 'prism'], [WEDGE, 'wedge'], [PYR, 'pyramid']]}, scenes: [
  /* 1 */ [23, 'What is settled', (g, s) => {
    FLOOR.forEach((v, i) => { const x = 26 + i * 99, h = 34 + i * 33, y = 272, k = go(s, .8 + i * 1.1, 1.8 + i * 1.1), hue = i < 4 ? HUES[0] : i === 4 ? HUES[1] : HUES[4]; g.box(x, y - h * k, 90, h * k, ...hue, 5, 3); g.fade(k, () => { g.text(x + 45, y - h - 15, v, 22, C.ink, 'center', 700); g.text(x + 45, y + 15, 'd = ' + (i + 1), 17, C.soft); if (i < 4) g.tick(x + 45, y - h + 16, 8); else g.text(x + 45, y - h + 18, i === 4 ? '✓ ?' : '?', 20, i === 4 ? C.brown : C.red, 'center', 700); }); }); { const n = Math.min(6, Math.floor((s - .8) / 1.1) + 1), i = s < 8 ? Math.max(0, n - 1) : Math.floor(s / 1.3) % 6, h = 34 + i * 33; g.glow(1, 23 + i * 99, 269 - h, 96, h + 4, s, i === 5 ? C.red : C.rust); }
    g.say(on(s, .2), 320, 28, 'Every shape that passes the flip: at least $3^d$ pieces?', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2), 180, 96, 'Count corners, edges, sides … and the inside.', {w: 330, tone: 'blue', size: 17.5});
    g.say(on(s, 7.6), 320, 322, '**Proved** up to dimension $4$, for every such shape.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 11.4), 320, 364, 'Dimension $5$: two proofs of $2026$, not checked by a referee yet.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15.4), 320, 406, 'From dimension $6$ on: proved only for special families.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 2 */ [26, 'Three dimensions', (g, s) => {
    const turn = s * .25, a = go(s, 5, 7.4), cx = 176, u = 86, cy = 182; if (a < .02) solid(g, HEXP, cx, cy, u, turn, {dots: 5}); else { [-1, 0, 1].forEach(j => { flat(g, HEX, 0, cx, cy - j * mix(62, 84, a), u, turn, HUES[[1, 2, 1][j + 1]], 5); }); span(6).forEach(i => { const p = at3([HEX[i][0], 0, HEX[i][1]], cx, cy, u, turn); if (a < 1) g.fade(1 - a, () => g.line([[p[0], cy - 70 + p[1] - cy], [p[0], cy + 70 + p[1] - cy]], C.line, 2)); }); } if (s < 5) { const p = at3([HEX[Math.floor(s) % 6][0], .8, HEX[Math.floor(s) % 6][1]], cx, cy, u, turn); g.halo(1, ...p, 9, s); } else { const j = Math.floor(s / 1.3) % 3; g.text(332, [96, 180, 264][j], ['top', 'middle', 'bottom'][j], 18, C.rust, 'center', 700); const p = at3([HEX[Math.floor(s * 2) % 6][0], 0, HEX[Math.floor(s * 2) % 6][1]], cx, cy + (j - 1) * 84, u, turn); g.halo(1, ...p, 9, s); }
    g.say(on(s, .2), 320, 28, 'Dimension three: cut it like a cake.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6, 12.7), 500, 99, 'Pick a side with at least $4$ corners. The flip puts the same one opposite.', {w: 230, tone: 'gold', size: 17.5});
    g.say(on(s, 7.6), 500, 202, 'Now cut through the middle. The cut is a flat shape that passes the flip too.', {w: 230, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 500, 87, 'So each slice has at least $9$ pieces.', {w: 230, tone: 'green', size: 17.5});
    g.say(on(s, 16.4), 320, 336, 'No piece is counted twice: $9+9+9=27$. Done!', {w: 600, tone: 'gold', size: 18.5});
    g.say(on(s, 20.4), 320, 392, 'An edge that you cut gives a corner of the slice, a cut side gives an edge.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 3 */ [23, 'Three dimensions', (g, s) => {
    const i = Math.min(3, Math.floor(s / 4.4) % 4), T = TRI[i], turn = s * .4; solid(g, i === 0 ? OCTAHEDRON : ICO, 130, 172, i === 0 ? 96 : 92, turn, {fill: C.sky, edge: C.blue, dots: 6}); TRI.forEach((t, j) => { const x = 290 + j * 84, h = (sum(t) + 1) * 2.4, k = go(s, .8 + j * .6, 1.6 + j * .6); if (j === 1 || j === 2) null; g.box(x, 268 - h * k, 58, h * k, ...HUES[j ? 2 : 1], 4, 2.6); g.fade(k, () => { g.text(x + 29, 268 - h - 14, sum(t) + 1, 20, C.ink, 'center', 700); g.text(x + 29, 286, t[0], 18, C.soft); }); }); g.line([[270, 268 - 27 * 2.4], [620, 268 - 27 * 2.4]], C.red, 3, [8, 6]); g.line([[270, 269], [620, 269]], C.ink, 2.4); g.glow(1, 287 + [0, 3][i ? 1 : 0] * 84, 104, 64, 164, s); { const q = at3((i ? ICO : OCTAHEDRON).points[Math.floor(s * 1.6) % (i ? 12 : 6)], 130, 172, i ? 92 : 96, turn); g.halo(1, ...q, 10, s); }
    g.say(on(s, .2), 320, 28, 'And if there are only triangles?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8), 400, 66, 'Then the number of corners decides everything.', {w: 440, tone: 'blue', size: 17.5});
    g.say(on(s, 6), 320, 320, '$n$ corners: $3n-6$ edges, $2n-4$ sides, in total $6n-9$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 11), 320, 363, 'The flip needs at least $6$ corners, and $6\\cdot6-9=27$.', {w: 600, tone: 'green', size: 18});
    g.say(on(s, 16), 320, 406, 'So in three dimensions nothing is left to check.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 4 */ [26, 'A family in every dimension', (g, s) => {
    const L = [HO, HI], j = s < 9 ? 0 : 1, W = [8, 4, 2, 1]; solid(g, j ? ICO : OCTAHEDRON, 110, 158, j ? 82 : 86, s * .4, {fill: C.sky, edge: C.blue, dots: 5}); L[j].forEach((v, i) => { const x = 238 + i * 96, k = go(s, (j ? 9.2 : 1.2) + i * .8, (j ? 10 : 2) + i * .8); span(v).forEach(q => { if (k > q / v) g.box(x, 200 - (q + 1) * 14, 60, 11, ...HUES[q < HO[i] ? 1 : 2], 3, 2); }); g.fade(k, () => { g.text(x + 30, 188 - v * 14, v, 21, C.ink, 'center', 700); g.text(x + 30, 216, '× ' + W[i], 19, C.rust); g.text(x + 30, 240, v * W[i], 21, C.deep, 'center', 700); }); if (i) g.text(x - 18, 240, '+', 20, C.soft); }); g.text(612, 240, '= ' + (sum(L[j].map((v, i) => v * W[i]))), 21, C.deep, 'center', 700); { const i = Math.floor(s / .9) % 4; g.glow(1, 236 + i * 96, 177 - L[j][i] * 14, 64, 74 + L[j][i] * 14, s); }
    g.say(on(s, .2), 320, 28, 'The triangle case works in **every** dimension.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 5.4), 320, 286, 'Hidden numbers: the octahedron has $1,3,3,1$, from Pascal’s triangle.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 10.4), 320, 330, 'A shape with $20$ triangles has $1,9,9,1$. The gold floor is still inside.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16.6), 320, 388, '**Richard Stanley**, $1987$: the flip always forces at least Pascal’s numbers.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 5 */ [24, 'Four dimensions', (g, s) => {
    const t = s * .35; solid(g, WEDGE, 160, 160, 72, t, {fill: C.mint, dots: 6}); solid(g, PYR, 470, 164, 74, -t, {fill: C.lilac, edge: C.plum, dots: 6}); const k = Math.min(21, Math.floor(go(s, 4, 8) * 21)), m = Math.min(19, Math.floor(go(s, 8, 12) * 19)); g.text(160, 266, k + ' pieces', 22, C.deep, 'center', 700); g.text(470, 266, m + ' pieces', 22, C.plum, 'center', 700); { const L = s % 6 < 3, P = L ? WEDGE : PYR, i = Math.floor(s * 1.4) % P.points.length, q = L ? at3(P.points[i], 160, 160, 72, t) : at3(P.points[i], 470, 164, 74, -t); g.halo(1, ...q, 11, s); }
    g.say(on(s, .2), 320, 28, 'In dimension four the cake trick fails.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 380, 60, 'Its outside is made of solid cells. Does one have $27$ pieces?', {w: 610, tone: 'bare', size: 17});
    g.say(on(s, 9.6), 320, 316, 'One shape has only cells with $21$ or $19$ pieces.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14.6), 320, 360, 'Both are below $27$. So three slices may give less than $81$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 19), 320, 404, 'You need another idea.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 6 */ [26, 'Four dimensions', (g, s) => {
    const w = Math.sin(s * 1.6) * 30, A = [[70, 230], [190, 230], [190 + w, 116], [70 + w, 116]], B = [[290, 230], [410, 230], [410, 116], [290, 116]], E = [[0, 1], [1, 2], [2, 3], [3, 0]]; E.forEach(([a, b]) => g.line([A[a], A[b]], C.red, 8)); A.forEach(p => g.disc(...p, 10, C.paper, C.red, 3)); [...E, [0, 2]].forEach(([a, b]) => g.line([B[a], B[b]], a === 0 && b === 2 ? C.gold : C.teal, 8)); B.forEach(p => g.disc(...p, 10, C.paper, C.teal, 3)); g.halo(1, ...A[2 + Math.floor(s) % 2], 14, s, C.red); g.cross(130, 264, 9); g.tick(350, 262, 10); solid(g, OCTAHEDRON, 540, 174, 78, s * .3, {fill: C.mint, dots: 6}); if (s > 7) g.halo(1, ...at3(OCTAHEDRON.points[Math.floor(s) % 6], 540, 174, 78, s * .3), 10, s);
    g.say(on(s, .2), 320, 28, 'The new idea: build the shape from **rods**.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 130, 72, 'Four rods wobble.', {w: 220, tone: 'red', size: 17.5});
    g.say(on(s, 4), 370, 76, 'One more: it stands firm.', {w: 250, tone: 'green', size: 17.5});
    g.say(on(s, 7.6), 320, 304, 'A frame that can’t bend needs enough rods. So a shape must have many edges.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 13.6), 320, 358, 'The flip makes even more of them necessary.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18), 320, 403, '**Raman Sanyal**, **Axel Werner** and **Günter Ziegler** do it in dimension $4$.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 7 */ [26, 'Four dimensions', (g, s) => {
    const X = n => 80 + (n - 18) * 34, Y = v => 268 - (v - 50) * 3.15, k = go(s, 1, 4), n = s < 9 ? mix(18, 24, go(s, 4, 8.4)) : 24 + 8 * bob(s - 9, 6); [60, 81, 100].forEach(v => { g.line([[70, Y(v)], [600, Y(v)]], v === 81 ? C.red : C.faint, v === 81 ? 4 : 1.6); g.text(44, Y(v), v, 18, v === 81 ? C.red : C.soft, 'center', v === 81 ? 700 : 500); }); g.grow([[X(18), Y(60)], [X(32), Y(109)]], k, C.teal, 6); span(8).forEach(i => g.text(X(18 + 2 * i), 286, 18 + 2 * i, 16, C.soft)); if (s > 8.4) { g.box(X(24), 66, 600 - X(24), 202, C.mint, null, 0); g.grow([[X(24), Y(81)], [X(32), Y(109)]], 1, C.teal, 6); g.line([[X(24), 66], [X(24), 268]], C.brown, 3, [7, 6]); g.line([[70, Y(81)], [600, Y(81)]], C.red, 4); } ball(g, [X(n), Y(3.5 * n - 3)], 11, HUES[1]); g.halo(1, X(n), Y(3.5 * n - 3), 16, s); g.text(X(n) - 4, Y(3.5 * n - 3) - 30, Math.floor(3.5 * n - 3), 20, C.ink, 'center', 700);
    g.say(on(s, .2), 320, 28, 'Add the number of corners and the number of cells.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 317, 'The rods give: total $\\;\\ge\\;3.5\\,\\times$ sum $\\,-\\;3$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 362, 'From $24$ on you are safe: $3.5\\cdot24-3=81$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 15), 320, 403, 'The four-dimensional cube has $16$ corners and $8$ cells: exactly $24$.', {w: 600, tone: 'gold', size: 17});
  }],
  /* 8 */ [25, 'Four dimensions', (g, s) => {
    const t = s * .4, a = go(s, 3, 6), T = [[-.87, -.5], [.87, -.5], [0, 1]], up3 = T.map(([x, z]) => [x, .75, z]), lo3 = T.map(([x, z]) => [-x, -.75, -z]), cx = 176, cy = 160, u = 86, R = p => at3(p, cx, cy, u, t); const U = up3.map(R), D = lo3.map(R); g.area(D, ...HUES[2], 4); if (a > 0) up3.forEach((p, i) => lo3.forEach((q, j) => { if (i !== j) g.grow([U[i], D[j]], a, C.line, 4); })); g.area(U, C.gold, C.brown, 4); [...U, ...D].forEach((p, i) => g.disc(...p, 7, i < 3 ? C.gold : C.sky, i < 3 ? C.brown : C.blue, 2.6)); { const i = Math.floor(s / 1.2) % 3, k = lap(s, 0, 1.2); g.line([U[i], D[i]], C.rust, 2.6, [6, 6]); ball(g, [mix(U[i][0], D[i][0], k), mix(U[i][1], D[i][1], k)], 7, HUES[4]); g.halo(1, ...D[i], 10, s); }
    g.say(on(s, .2), 320, 28, 'Below $24$ there are only **twisted prisms**.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 498, 92, 'Take a shape at the top, and its flipped copy at the bottom.', {w: 240, tone: 'gold', size: 17.5});
    g.say(on(s, 6), 498, 190, 'Stretch a skin around both. In $3$D, two triangles give the octahedron.', {w: 240, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 298, 'In dimension $4$ the top is a solid with only $5$ corners. There are just two kinds of those.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 354, 'One kind has so many cells that the sum is at least $24$ after all.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 20), 320, 398, 'So only one kind is left: a pyramid on a four-sided base.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 9 */ [25, 'Four dimensions', (g, s) => {
    const t = .5 + s * .3, cx = 170, cy = 168, u = 104, h = go(s, 5, 7), sq = [[1, 0], [0, 1], [-1, 0], [0, -1]].map(([x, z]) => at3([x, 0, z], cx, cy, u, t)), N = [cx, cy - 104 * h], Z = [cx, cy + 104 * h]; if (h > 0) sq.forEach(p => g.line([Z, p], C.blue, 3)); g.area(sq, ...HUES[1], 4); if (h > 0) { sq.forEach(p => g.line([N, p], C.blue, 3)); g.disc(...N, 8, C.sky, C.blue, 3); g.disc(...Z, 8, C.sky, C.blue, 3); } sq.forEach(p => g.disc(...p, 7, C.gold, C.brown, 3)); if (s > 8) { const i = Math.floor(s / 1.8) % 4, ph = Math.floor(s / .6) % 3, a = sq[i], b = sq[(i + 1) % 4], q = ph ? ph === 1 ? N : Z : null; if (q) g.area([a, b, q], HUES[4][0], C.red, 4); else g.line([a, b], C.red, 8); g.halo(1, (a[0] + b[0]) / 2, (a[1] + b[1]) / 2, 11, s); }
    g.say(on(s, .2), 320, 28, 'A double pyramid multiplies by three.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 496, 116, 'Start with a flat square: $9$ pieces. Add a tip above and a tip below.', {w: 240, tone: 'gold', size: 17.5});
    g.say(on(s, 8.4), 496, 225, 'Every edge now gives three: itself, a triangle up and a triangle down.', {w: 240, tone: 'red', size: 17.5});
    g.say(on(s, 13), 348, 292, 'The same for every piece: $3\\cdot9=27$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 16.6), 320, 348, 'The last shapes in dimension $4$ are double pyramids over a solid that passes the flip: $3\\cdot27=81$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 21), 320, 403, 'So dimension $4$ is complete. A preprint of $2007$, in a journal in $2009$.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 10 */ [26, 'Mirrors in every dimension', (g, s) => {
    const t = .35 + s * .16, cx = 200, cy = 172, u = 92, n = Math.floor(s / .7) % 27, Z = ZONES[n], done = s < 20 ? Math.min(27, Math.floor(s / .7) + 1) : 27; const P = CUB.map(p => at3(p, cx, cy, u, t)); CEDGE.forEach(([a, b]) => g.line([at3(a, cx, cy, u, t), at3(b, cx, cy, u, t)], C.line, 3)); [0, 1, 2].forEach(a => { const e = [0, 0, 0]; e[a] = 1.35; g.line([at3(e, cx, cy, u, t), at3(e.map(v => -v), cx, cy, u, t)], C.faint, 2); }); MARKS.map(p => [p, project(p, t)[2] || 0]).forEach(([p]) => { const z = zone(p), i = ZONES.findIndex(q => q.join() === z.join()), k = z.filter(v => v).length; if (i < done) g.disc(...at3(p, cx, cy, u, t), 5.5, ...HUES[[4, 1, 0, 2][k]], 2); }); MARKS.filter(p => zone(p).join() === Z.join()).forEach(p => g.halo(1, ...at3(p, cx, cy, u, t), 9, s)); ZONES.forEach((z, i) => { const k = z.filter(v => v).length; g.box(420 + i % 9 * 21, 226 + Math.floor(i / 9) * 21, 18, 18, ...(i < done ? HUES[[4, 1, 0, 2][k]] : [C.paper, C.line]), 3, 1.8); });
    g.say(on(s, .2), 320, 28, 'A second family: a mirror in **every** direction', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6, 8.7), 510, 110, 'Put a mark in the middle of every piece. The three mirrors cut space into $27$ zones.', {w: 230, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 510, 87, 'Each zone gets at least one mark.', {w: 230, tone: 'gold', size: 17.5});
    g.say(on(s, 14), 320, 326, 'So there are at least $27$ pieces, and in dimension $d$ at least $3^d$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 19), 320, 382, '**Gregory Chambers** and **Elia Portnoy**, a preprint of $2022$, in a journal since $2026$.', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 11 */ [25, 'Dimension five', (g, s) => {
    const h = mix(168, 14, go(s, 7, 11)), y = 250; span(Math.max(3, Math.floor(h / 4))).forEach(i => g.box(64 + 3 * Math.sin(i * 2.1), y - (i + 1) * 4, 130, 3.4, i % 2 ? C.paper : C.mint, C.line, 1, .8)); g.text(130, y + 18, s < 9 ? 'nearly 400 pages' : 'a short proof', 18, C.brown); const V = [['corners', 32], ['edges', 80], ['', 80], ['', 40], ['cells', 10]], bal = 3 * Math.sin(s * 1.3); [80, 40].forEach((v, i) => { const x = 300 + i * 100, yy = 240; g.box(x, yy - v * 1.5, 70, v * 1.5, ...HUES[i ? 2 : 1], 4, 2.6); g.text(x + 35, yy - v * 1.5 - 14, v, 20, C.ink, 'center', 700); g.text(x + 35, yy + 17, ['edges', 'dimension 3'][i], 16, C.soft); }); g.text(388, 200, '+', 26, C.rust); g.text(484, 200, '=', 26, C.rust); g.text(544, 200, 120, 38, C.deep, 'center', 700); if (s > 12) g.glow(1, 506, 174, 76, 50, s); else g.glow(1, 60, y - h - 4, 138, h + 6, s);
    g.say(on(s, .2), 320, 28, 'Dimension five: proofs that wait for a referee', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8), 412, 68, 'October $2026$: **Kenta Kitamura** has a long proof.', {w: 440, tone: 'blue', size: 17.5});
    g.say(on(s, 5.6), 320, 310, 'December $2026$: **Jesús De Loera** and six others turn a proof of an AI agent into a short one.', {w: 620, tone: 'gold', size: 17.5});
    g.say(on(s, 12.4), 320, 366, 'You only need: edges plus three-dimensional pieces are at least $120$.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 403, 'Both were tested with **Lean**, but no referee has read them yet.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 12 */ [25, 'What is left', (g, s) => {
    const X = d => 40 + d * 68, Y = v => 286 - Math.log(v) * 24; g.grow(span(8).map(i => [X(i + 1), Y(3 ** (i + 1))]), go(s, .8, 3.6), C.red, 6); g.grow(WEAK.map((v, i) => [X(i + 1), Y(v)]), go(s, 4, 7), C.teal, 6); span(8).forEach(i => g.text(X(i + 1), 304, i + 1, 17, C.soft)); if (s > 7.4) { const i = Math.floor(s / 1.6) % 5 + 3, a = [X(i + 1), Y(WEAK[i])], b = [X(i + 1), Y(3 ** (i + 1))]; g.span(1, a, b); ball(g, [a[0], mix(a[1], b[1], bob(s, 1.6))], 7, HUES[1]); g.text(a[0], a[1] + 20, Math.floor(WEAK[i]), 18, C.deep, 'center', 700); g.text(b[0], b[1] - 18, 3 ** (i + 1), 18, C.red, 'center', 700); }
    g.say(on(s, .2), 320, 28, 'What is proved for **all** shapes in all dimensions?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3.4), 196, 72, 'red: the wish, $3^d$', {w: 260, tone: 'red', size: 17.5});
    g.say(on(s, 6.4), 196, 114, 'green: proved, over $2.01^d$', {w: 270, tone: 'green', size: 17.5});
    g.say(on(s, 11), 320, 341, 'In dimension $6$ that is $65$ instead of $729$. A big gap!', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 16), 320, 386, '**Andriy Bondarenko** and **Daria Poliakova**, preprint, December $2026$', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 13 */ [24, 'What is left', (g, s) => {
    const T = ['three slices', 'rods', 'dimension 5', 'mirrors'], E = [250, 330, 410, 590]; T.forEach((t, i) => { const y = 78 + i * 45, k = go(s, .8 + i * 2.4, 2.4 + i * 2.4), x1 = E[i]; g.text(70, y, t, 17, C.ink); g.box(136, y - 13, 470, 26, C.paper, C.line, 6, 1.8); g.box(136, y - 13, (x1 - 136) * k, 26, ...HUES[i === 3 ? 2 : i === 2 ? 1 : 0], 6, 2.4); if (k === 1 && i < 3) g.box(x1, y - 19, 8, 38, C.red, C.red, 2, 1); if (k === 1) ball(g, [mix(146, x1 - 10, lap(s, i * .4, 2.6)), y], 7, HUES[4]); }); { const i = Math.floor(s / 2.4) % 4; g.glow(1, 20, 78 + i * 45 - 20, 592, 40, s, i === 3 ? C.blue : C.rust); }
    g.say(on(s, .2), 320, 28, 'How far does each idea reach?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.4), 320, 273, 'Slices stop at dimension $3$. The rods settle dimension $4$.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 8), 320, 317, 'The proof for five uses special facts about four-dimensional cells.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 12.4), 320, 361, 'Mirrors work everywhere, if the shape **has** them.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 18), 320, 400, 'For all other shapes from dimension $6$ on, a new idea is needed.', {w: 600, tone: 'bare', size: 17});
  }],
  /* 14 */ [20, 'What is left', (g, s) => {
    solid(g, CUBE, 96, 156, 43, s * .4, {dots: 4}); solid(g, ICO, 250, 156, 58, s * .4, {fill: C.sky, edge: C.blue, dots: 4}); CEDGE.forEach(([a, b]) => g.line([at3(a, 404, 156, 54, s * .3), at3(b, 404, 156, 54, s * .3)], C.brown, 3)); CUB.forEach(p => g.disc(...at3(p, 404, 156, 54, s * .3), 4, C.gold, C.brown, 2)); g.disc(550, 156, 56, null, C.red, 3); g.text(550, 158, '?', 50, C.red, 'center', 700); ['dimension ≤ 4', 'all triangles', 'all mirrors', 'the rest'].forEach((t, i) => g.text([96, 250, 404, 550][i], 240, t, 17, i === 3 ? C.red : C.deep)); { const i = Math.floor(s / 1.6) % 4, x = [96, 250, 404, 550][i]; g.halo(1, x, 156, 66, s, i === 3 ? C.red : C.rust); const a = s * 4; ball(g, [x + 68 * Math.cos(a), 156 + 68 * Math.sin(a)], 6, HUES[4]); }
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 250, 288, '**Solved:** never fewer than $3^d$ pieces', {w: 430, tone: 'green', size: 17.5});
    g.say(on(s, 6.6), 550, 288, '**Open**', {w: 150, tone: 'red', size: 17.5});
    g.say(on(s, 10), 320, 350, 'Dimension $5$ is waiting for a referee. From $6$ on, no one can rule out a shape with fewer pieces.', {w: 600, tone: 'gold', size: 18});
  }],
]};
});
