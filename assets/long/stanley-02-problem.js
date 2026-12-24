longFilms.add('stanley-02-problem', K => {
const {span, sum, C, go, mix, on, spot, card, chip, years, project, solid, tower, drawTower, times, CUBE, HUES, minus} = K;
/* ---- shapes, each given by its faces; every number below is worked out from them ---- */
const PYRAMID = {points: [[-1, -.6, -1], [1, -.6, -1], [1, -.6, 1], [-1, -.6, 1], [0, 1, 0]], faces: [[0, 1, 2, 3], [0, 1, 4], [1, 2, 4], [2, 3, 4], [3, 0, 4]]};
const PRISM = {points: [0, 1].flatMap(h => span(3).map(i => [1.1 * Math.sin(2 * Math.PI * i / 3), h * 1.7 - .85, 1.1 * Math.cos(2 * Math.PI * i / 3)])), faces: [[0, 1, 2], [3, 4, 5], [0, 1, 4, 3], [1, 2, 5, 4], [2, 0, 3, 5]]};
const count = S => [S.points.length, new Set(S.faces.flatMap(f => f.map((v, i) => [v, f[(i + 1) % f.length]].sort((a, b) => a - b).join()))).size, S.faces.length];
const power = n => span(n).reduce(p => times(p, [-1, 1]), [1]), add = (p, q, k = 1) => span(Math.max(p.length, q.length)).map(i => (p[i] || 0) + k * (q[i] || 0));
const steps = h => span(Math.floor((h.length - 1) / 2) + 1).map(i => i ? h[i] - h[i - 1] : 1), poly = n => [1, n - 2, 1], gPoly = n => steps(poly(n));
// The toric list of a solid with given faces, and of the four-dimensional cube with its 8 cubes.
const toric = S => { const [v, e] = count(S); let p = add(add(power(3), power(2), v), power(1), e); S.faces.forEach(f => { p = add(p, gPoly(f.length)); }); return p; }, CUBE4 = [16, 32, 24, 8], toric4 = [[1, 4], [CUBE4[0], 3], [CUBE4[1], 2]].reduce((p, [k, n]) => add(p, power(n), k), []);
const H3 = toric(CUBE), H4 = add(add(toric4, times(power(1), gPoly(4)), CUBE4[2]), steps(H3), CUBE4[3]), COUNTS = count(CUBE), BAD = tower(COUNTS).at(-1);
const ROWS = [[1, -3, 3, -1], [null, 8, -16, 8], [null, null, 12, -12], [null, null, 6, 6]], YEARS = ['1960s', '1987', '1999', '2001'];
/* ---- the nine points and nine lines of Perles, from a regular pentagon ---- */
const T = 2 * Math.PI, OUT = span(5).map(i => [Math.sin(T * i / 5), Math.cos(T * i / 5)]), r = Math.cos(T / 5) / Math.cos(T / 10), INN = span(5).map(i => [-r * Math.sin(T * i / 5), -r * Math.cos(T * i / 5)]);
const NINE = [...OUT.slice(1), ...INN.slice(1), [0, 0]], LINES = [], on3 = (a, b, c) => Math.abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-9;
NINE.forEach((a, i) => NINE.forEach((b, j) => { if (j > i) { const all = span(9).filter(k => k === i || k === j || on3(a, b, NINE[k])); if (all.length > 2 && all[0] === i && all[1] === j) LINES.push(all); } }));
const hill = (g, list, x, y, step, z, {k = () => 1, look = () => HUES[0], size = 21} = {}) => list.forEach((v, i) => g.fade(k(i), () => { span(v).forEach(j => g.box(x + i * step - step * .4, y - (j + 1) * z, step * .8, z - 1.2, ...look(i, j), 3)); g.text(x + i * step, y + 17, minus(v), size); }));
const gon = (g, n, x, y, R, f = C.mint, e = C.teal, dots = 6) => { const P = span(n).map(i => { const a = T * (i + (n % 2 ? 0 : .5)) / n; return [x + R * Math.sin(a), y - R * Math.cos(a)]; }); g.area(P, f, e, 4); if (dots) P.forEach(p => g.disc(...p, dots, C.paper, e, 2.4)); return P; };
return {name: 'One hill for every solid: the problem', poster: 108, logic: {CUBE, PYRAMID, PRISM, COUNTS, BAD, H3, CUBE4, H4, ROWS, NINE, LINES, solids: [PYRAMID, PRISM, CUBE].map(S => [count(S), toric(S)]), gons: [3, 4, 5, 6].map(n => [n, poly(n), gPoly(n)])}, scenes: [
  /* 1 */ [16, 'Not only triangles', (g, s) => {
    solid(g, CUBE, 172, 222, 92, .5 + s * .3, {dots: 8});
    g.say(on(s, .3), 320, 40, 'Pick up a cube. Its sides are **squares**.', {tone: 'big', size: 23, w: 580});
    [['8 corners', 2.6], ['12 edges', 4.4], ['6 squares', 6.2]].forEach(([t, a], i) => g.say(on(s, a), 490, 118 + i * 56, '**' + t + '**', {size: 23}));
    g.say(on(s, 9), 490, 330, 'In Stanley-01 every side was a triangle. A small trick turned the counts into a tidy list. Does it still work?', {w: 262, tone: 'gold'});
  }],
  /* 2 */ [22, 'Not only triangles', (g, s) => {
    const when = (i, j) => i < 4 && (j === 0 || j === i) ? .8 + (j ? .5 + i * .3 : 0) : 5 + [0, 0, 0, 1.8, 4.6][i] + (i === 2 ? 0 : (j || 0) * .9);
    drawTower(g, COUNTS, 190, 86, {dx: 74, dy: 66, size: 24, k: (i, j) => go(s, when(i, j), when(i, j) + .4)});
    g.say(on(s, .3), 320, 32, 'The trick: subtract, row by row.', {tone: 'bare', size: 21, w: 560});
    g.say(on(s, 1.2), 505, 100, '1s down the left side. The counts $8,12,6$ down the right side.', {w: 236}); g.say(on(s, 5), 505, 192, 'Inside: the number **up right minus the number up left**.', {w: 236, tone: 'blue'});
    g.halo(on(s, 12.6), 190 , 86 + 4 * 66, 25, s, C.red); g.say(on(s, 12.6), 505, 294, 'The last row has a **minus one**. A count can’t be negative!', {w: 236, tone: 'red', to: [222, 348], bend: 12});
    g.say(on(s, 17), 505, 384, 'And $1,5,-1,1$ has no mirror.', {w: 262, tone: 'red', size: 18});
  }],
  /* 3 */ [21, 'Not only triangles', (g, s) => {
    g.say(on(s, .3), 320, 36, 'What went wrong? The trick treats every side like a triangle.', {tone: 'bare', size: 20.5, w: 610});
    [3, 4, 5, 6].forEach((n, i) => { const x = 92 + i * 152, a = 2 + i * 2.2; g.fade(on(s, a), () => { const P = gon(g, n, x, 146, 58, ...(n > 3 && s > a + .7 ? HUES[0] : HUES[0])); span(n - 3).forEach(q => g.fade(on(s, a + .7 + q * .3), () => g.disc(...P[q + 1], 10, C.gold, C.brown, 3))); }); g.say(on(s, a + .4), x, 236, i ? '$' + n + '-3=' + (n - 3) + '$ extra' : 'no extra corner', {tone: 'bare', size: 18, w: 150}); });
    g.say(on(s, 11.6), 320, 298, 'A side with $n$ corners has $n-3$ corners more than a triangle.', {w: 580, size: 19.5, tone: 'gold'});
    g.say(on(s, 15.6), 320, 370, 'Richard **Stanley** repaired the trick: each side brings along a small formula that remembers its extra corners.', {w: 560, size: 19, tone: 'green'});
  }],
  /* 4 */ [28, 'Stanley’s repair', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Give each face $F$ a helper formula, $g_F$.', {tone: 'bare', size: 21, w: 580});
    [['corner', '$g=1$'], ['edge', '$g=1$'], ['triangle', '$g=1$'], ['square', '$g=1+x$'], ['pentagon', '$g=1+2x$']].forEach(([t, f], i) => { const x = 70 + i * 125, a = 1.4 + i * 1.1; g.fade(on(s, a), () => { if (!i) g.disc(x, 94, 9, C.mint, C.teal, 3); else if (i === 1) { g.line([[x - 28, 94], [x + 28, 94]], C.teal, 5); [-28, 28].forEach(d => g.disc(x + d, 94, 6, C.paper, C.teal, 2.4)); } else gon(g, i + 1, x, 96, 27, C.mint, C.teal, 4); }); g.say(on(s, a + .2), x, 146, f, {size: 18.5, w: 200 + i, tone: i > 2 ? 'gold' : ''}); });
    g.say(on(s, 7), 320, 192, 'The 1 is for the shape. Each $x$ is for one extra corner.', {tone: 'bare', size: 18.5, w: 560});
    g.say(on(s, 10), 320, 254, '$\\displaystyle\\sum_{k} h_k\\,x^{d-k}=\\sum_{F} g_F\\,(x-1)^{\\,d-1-\\dim F}$', {size: 23, tone: 'green', w: 540});
    g.say(on(s, 13), 150, 340, '$\\sum_F$ adds over **all faces**: the empty face, corners, edges, sides.', {w: 262, to: [318, 278], bend: -8}); g.say(on(s, 17.6), 478, 340, '$\\dim F$ is the dimension: 0 for a corner, 1 for an edge, 2 for a side.', {w: 280, to: [452, 268], bend: 8, tone: 'blue'});
    g.say(on(s, 22), 320, 406, '$d$ is the dimension of the whole shape. A cube has $d=3$.', {w: 580, tone: 'bare', size: 18});
  }],
  /* 5 */ [25, 'Stanley’s repair', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Try it on the cube.', {tone: 'big', size: 22, w: 500});
    const X = [318, 404, 490, 576], LAB = ['empty face: $(x-1)^3$', '8 corners: $8(x-1)^2$', '12 edges: $12(x-1)$', '6 squares: $6(1+x)$'];
    ['x³', 'x²', 'x', '1'].forEach((t, j) => g.fade(on(s, 1), () => g.text(X[j], 80, t, 20, C.soft)));
    ROWS.forEach((q, i) => { const a = 1.6 + i * 2.6, y = 118 + i * 44; if (i === 3) g.fade(on(s, a), () => g.box(30, y - 20, 586, 40, C.sand, C.rust, 8, 1.8)); g.say(on(s, a), 152, y, LAB[i], {tone: 'bare', size: 18.5, w: 280}); q.forEach((v, j) => v !== null && g.fade(on(s, a + .6 + j * .15), () => g.text(X[j], y, (v > 0 && i + j ? '+' : '') + minus(v), 21, v < 0 ? C.red : C.deep))); });
    g.fade(on(s, 12.4), () => g.line([[36, 278], [610, 278]], C.line, 2.5)); H3.forEach((v, j) => { g.glow(on(s, 12.8 + j, 13.7 + j, .3), X[j] - 27, 98, 54, 172, s); g.fade(on(s, 13 + j), () => card(g, X[j], 308, 44, v, C.gold, C.brown, C.ink, 25)); }); g.say(on(s, 12.4), 152, 308, 'Add each column.', {tone: 'bare', size: 18.5});
    g.say(on(s, 17.6), 320, 370, '$(1,5,5,1)$: **the minus is gone, and the mirror is back.** This is the **toric h-vector** of the cube.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 6 */ [21, 'Always a hill?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Every solid now gets a tidy list.', {tone: 'bare', size: 21, w: 560});
    [[PYRAMID, 'pyramid', 62], [PRISM, 'prism', 58], [CUBE, 'cube', 50]].forEach(([S, name, u], i) => { const x = 112 + i * 208, a = 1 + i * 2.4, [v] = count(S), h = toric(S); g.fade(on(s, a), () => solid(g, S, x, 126, u, .5 + s * .35, {dots: 5})); g.fade(on(s, a + .5), () => g.text(x, 216, v + ' corners', 18, C.soft)); g.say(on(s, a + 1), x, 252, '$(' + h.join(',') + ')$', {size: 20, tone: 'gold'}); });
    g.say(on(s, 9), 320, 312, 'With $v$ corners you always get $(1,\\,v-3,\\,v-3,\\,1)$.', {w: 580, size: 21, tone: 'green'});
    g.say(on(s, 13.4), 320, 382, 'Then the solid’s own helper is made of the steps up:\n$g=1+(v-4)\\,x$. It is ready for shapes one dimension higher.', {w: 590, size: 18.5, tone: 'blue'});
  }],
  /* 7 */ [21, 'Always a hill?', (g, s) => {
    const P = span(16).map(m => { const c = [0, 1, 2, 3].map(b => (m >> b & 1) * 2 - 1), k = c[3] > 0 ? 1 : .5, q = project([c[0] * k, c[1] * k, c[2] * k], .45 + s * .2, .38); return [148 + q[0] * 74, 196 + q[1] * 74]; });
    g.say(on(s, .3), 320, 32, 'The four-dimensional cube, with 16 corners and 8 cubes as sides:', {tone: 'bare', size: 18.5, w: 632});
    g.fade(on(s, .8), () => { span(16).forEach(m => [1, 2, 4, 8].forEach(b => { if (!(m & b)) g.line([P[m], P[m | b]], b === 8 ? C.line : m & 8 ? C.teal : C.blue, b === 8 ? 2 : 3.2); })); P.forEach(p => g.disc(...p, 5, C.paper, C.teal, 2.2)); }); g.say(on(s, 1.6), 148, 334, 'its shadow in our space', {tone: 'bare', size: 17, w: 260});
    hill(g, H4, 334, 330, 62, 17.5, {k: i => on(s, 3.6 + i * .7), look: (i, j) => i && i < 3 && j >= H4[i - 1] ? HUES[1] : HUES[0]});
    g.hop([306, 292], [428, 74], 26, go(s, 9, 10.4), C.rust, 4); g.say(on(s, 9), 562, 92, 'Up, then down.', {w: 180, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 396, 'The mirror rule always holds: $\\ h_i=h_{d-i}$. **But is there always a hill?**', {w: 600, size: 19, tone: 'green'});
  }],
  /* 8 */ [22, 'Whole numbers and geometry', (g, s) => {
    const z = 27, G = (a, b) => [36 + a * z, 330 - b * z], Q = [[1, 1], [5, 0], [8, 3], [6, 7], [2, 6]]; g.fade(on(s, .8), () => span(10).forEach(a => span(9).forEach(b => g.disc(...G(a, b), 2.6, C.line))));
    const pts = Q.map(q => G(...q)); g.grow([...pts, pts[0]], go(s, 1.4, 3.4), C.teal, 5); pts.forEach((p, i) => g.fade(on(s, 1.6 + i * .3), () => g.disc(...p, 8, C.gold, C.brown, 2.6)));
    g.say(on(s, .3), 320, 34, 'Suppose all corners sit on a grid of whole numbers.', {tone: 'bare', size: 21, w: 590});
    g.say(on(s, 4), 482, 104, 'Then geometers can build a curved space from it, a **toric variety** $X_P$.', {w: 280}); g.say(on(s, 8), 482, 204, 'This space has layers, called $IH^{2i}(X_P)$. Their sizes are the numbers $h_i$.', {w: 290, tone: 'blue'});
    g.say(on(s, 12.6), 482, 304, 'Known theorems about curved spaces say: the layers grow up to the middle.', {w: 286, tone: 'green'}); g.say(on(s, 17), 320, 396, 'So on whole numbers, there is always a hill.', {w: 540, size: 20.5, tone: 'gold'});
  }],
  /* 9 */ [20, 'Whole numbers and geometry', (g, s) => {
    const z = 40, at = (a, b) => [36 + a * z, 330 - b * z], k = go(s, 5, 7), A = [[.55, 1.2], [5.35, .45], [3.3, 5.7]], B = A.map(p => p.map(Math.round)), M = A.map((p, i) => at(mix(p[0], B[i][0], k), mix(p[1], B[i][1], k)));
    g.fade(on(s, .6), () => span(7).forEach(a => span(7).forEach(b => g.disc(...at(a, b), 3.2, C.line)))); g.fade(on(s, 1), () => { if (k > 0) g.line([...A.map(p => at(...p)), at(...A[0])], C.line, 2.5, [6, 7]); g.area(M, C.mint, C.teal, 4.5); M.forEach(p => g.disc(...p, 9, C.gold, C.brown, 2.8)); });
    g.say(on(s, .3), 320, 34, 'Are whole numbers a problem? Not when every side is a triangle.', {tone: 'bare', size: 20, w: 620});
    g.say(on(s, 4.4), 472, 124, 'Nudge the corners a tiny bit, onto a fine grid. Every triangle stays a triangle.', {w: 296, tone: 'green'}); g.say(on(s, 9.6), 472, 216, 'But push one corner of a square and it **breaks**: four points stop being flat.', {w: 296, tone: 'red'});
    g.fade(on(s, 10), () => { const q = go(s, 11, 12.6), S4 = [[400, 352], [480, 368], [548, 334], [468, 318 - 26 * q]]; g.area([S4[0], S4[1], S4[3]], C.mint, C.teal, 4); g.area([S4[1], S4[2], S4[3]], q ? C.sand : C.mint, C.teal, 4); if (!q) g.area(S4, C.mint, C.teal, 4); S4.forEach((p, i) => g.disc(...p, 7, i === 3 ? C.gold : C.paper, i === 3 ? C.brown : C.teal, 2.5)); });
    g.say(on(s, 14.4), 320, 400, 'So shapes with bigger sides may have no whole-number twin.', {w: 610, size: 19, tone: 'gold'});
  }],
  /* 10 */ [27, 'Whole numbers and geometry', (g, s) => {
    const at = i => [172 + NINE[i][0] * 138, 216 - NINE[i][1] * 138], far = l => { const [a, b] = [NINE[l[0]], NINE[l.at(-1)]].map(p => p); const all = l.map(i => NINE[i]), d = [b[0] - a[0], b[1] - a[1]], t = all.map(p => p[0] * d[0] + p[1] * d[1]), lo = all[t.indexOf(Math.min(...t))], hi = all[t.indexOf(Math.max(...t))], e = [(hi[0] - lo[0]) * .06, (hi[1] - lo[1]) * .06]; return [[172 + (lo[0] - e[0]) * 138, 216 - (lo[1] - e[1]) * 138], [172 + (hi[0] + e[0]) * 138, 216 - (hi[1] + e[1]) * 138]]; };
    g.say(on(s, .3), 320, 32, 'But some pictures don’t fit on **any** grid.', {tone: 'bare', size: 21, w: 560}); const hot = s > 9 && s < 17 ? Math.floor((s - 9) / .9) % 9 : -1;
    LINES.forEach((l, i) => g.grow(far(l), go(s, 3.4 + i * .4, 4.2 + i * .4), i === hot ? C.rust : C.line, i === hot ? 6 : 3.4)); NINE.forEach((_, i) => g.fade(on(s, 1 + i * .2), () => g.disc(...at(i), 9, hot >= 0 && LINES[hot].includes(i) ? C.gold : C.mint, hot >= 0 && LINES[hot].includes(i) ? C.brown : C.teal, 3)));
    g.say(on(s, 1), 490, 88, 'Micha **Perles** found this one in the 1960s: 9 points and 9 lines.', {w: 292, size: 18}); g.say(on(s, 9), 490, 188, 'Each line runs through 3 or 4 of the points. Move the points as you like, but keep the lines straight.', {w: 286, tone: 'blue'});
    g.say(on(s, 16), 490, 300, 'It always hides the number $\\varphi=\\frac{1+\\sqrt5}{2}$. That is not a fraction.', {w: 276, tone: 'gold'}); g.say(on(s, 21), 320, 400, 'On a grid, everything is a fraction. So this picture can’t sit on one.', {w: 622, size: 18, tone: 'red'});
  }],
  /* 11 */ [20, 'Whole numbers and geometry', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 40, 'Perles hid his nine points inside a shape that bulges out everywhere.', {tone: 'bare', size: 19.5, w: 620});
    const ring = span(12).map(i => spot(140, 196, 92, i, 12)); g.fade(on(s, 2.4), () => { span(12).forEach(i => span(i).forEach(j => { if ((i * 7 + j * 5) % 4) g.line([ring[i], ring[j]], C.line, 1.5); })); ring.forEach(p => g.disc(...p, 9, C.mint, C.teal, 2.6)); }); g.say(on(s, 2.8), 140, 318, 'only a sketch', {tone: 'bare', size: 16.5});
    g.say(on(s, 2.8), 446, 118, 'It lives in **8 dimensions** and has only **12 corners**.', {w: 330, size: 20}); g.say(on(s, 7), 446, 204, 'It can’t be built with whole-number corners. No curved space, so no proof of a hill.', {w: 330, tone: 'red'});
    g.say(on(s, 12.4), 446, 300, 'In dimension 3 this never happens. From dimension 4 on, it does.', {w: 330, tone: 'gold'});
  }],
  /* 12 */ [20, 'Stanley’s question', (g, s) => {
    years(g, on(s, .2), YEARS, s < 12.6 ? 1 : 2);
    g.say(on(s, .3), 320, 44, 'Stanley introduced these lists in 1987. He asked about **all** shapes that bulge.', {w: 580, size: 20, tone: 'bare'});
    g.say(on(s, 4), 320, 116, 'Let $P$ be any convex polytope of dimension $d$.', {w: 560, size: 20, tone: 'blue'});
    g.say(on(s, 7), 320, 182, 'Is $\\ h_0\\le h_1\\le\\cdots\\le h_{\\lfloor d/2\\rfloor}\\ $ true?', {w: 560, size: 24, tone: 'gold'}); g.say(on(s, 10), 320, 248, 'Or at least $\\ h_i\\ge 0\\ $ for every $i$?', {w: 560, size: 24, tone: 'gold'});
    g.say(on(s, 13), 320, 326, 'In 1999 it became Problem 2 of his list. “Convex” means: no dents, it bulges out everywhere.', {w: 540, size: 18.5});
  }],
  /* 13 */ [24, 'Stanley’s question', (g, s) => {
    const L = [[[176, 352]], span(4).map(i => [56 + i * 80, 268]), span(4).map(i => [56 + i * 80, 176]), [[176, 92]]]; g.say(on(s, .3), 320, 32, 'He even asked about shapes that nobody can build.', {tone: 'bare', size: 21, w: 560});
    const J = []; span(4).forEach(i => { J.push([L[0][0], L[1][i]], [L[2][i], L[3][0]], [L[1][i], L[2][i]], [L[1][(i + 1) % 4], L[2][i]]); }); g.fade(on(s, 3), () => J.forEach(([a, b]) => g.line([a, b], C.line, 3))); L.forEach((q, k) => q.forEach((p, i) => g.fade(on(s, 1.4 + k * .5), () => { if (k === 0) chip(g, ...p, 15, '∅', ...HUES[2]); else if (k === 1) chip(g, ...p, 15, i + 1, ...HUES[0]); else if (k === 2) { g.box(p[0] - 24, p[1] - 15, 48, 30, C.paper, C.teal, 8, 2.4); g.text(...p, [i + 1, (i + 1) % 4 + 1].join('–'), 17); } else { g.box(p[0] - 42, p[1] - 17, 84, 34, C.gold, C.brown, 8, 2.4); g.text(...p, 'square', 18); } })));
    g.say(on(s, 2), 490, 92, 'This net shows a square. A line means “is part of”.', {w: 270}); g.say(on(s, 7), 490, 180, 'The recipe for $h$ needs only the net, not the shape.', {w: 270, tone: 'blue'});
    g.say(on(s, 11.4), 490, 282, 'Some nets look right from close up, but belong to no polytope. They are called **Gorenstein* lattices**.', {w: 276}); g.say(on(s, 17), 490, 382, 'Do their numbers make a hill too?', {w: 270, tone: 'gold', size: 19});
  }],
  /* 14 */ [18, 'Stanley’s question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    hill(g, H4, 60, 268, 50, 13.5, {k: i => on(s, .6 + i * .2), look: (i, j) => i && i < 3 && j >= H4[i - 1] ? HUES[1] : HUES[0], size: 20});
    g.say(on(s, 2.2), 474, 96, 'Corners on whole numbers: **a hill, always**', {w: 300, tone: 'green'}); g.say(on(s, 4.8), 474, 172, 'All other convex shapes: **?**', {w: 300, tone: 'gold'}); g.say(on(s, 7.2), 474, 238, 'Nets without a shape: **?**', {w: 300, tone: 'gold'});
    g.say(on(s, 10), 320, 356, '**Kalle Karu** settled the second line in 2001. The third is still open. **The next film shows his idea.**', {w: 520, size: 20, tone: 'green'});
  }]
]};
});
