longFilms.add('stanley-02-solution', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, minus} = K;
/* ---- lists: 1, r − 2, 1 for a polygon; the cube; the four-dimensional cube ---- */
const flat = r => [1, r - 2, 1], H3 = [1, 5, 5, 1], H4 = [1, 12, 14, 12, 1], T = 2 * Math.PI, ring = (n, a0 = 0) => span(n).map(i => [Math.sin(T * i / n + a0), -Math.cos(T * i / n + a0)]), FIVE = ring(5), FOUR = ring(4, .42);
/* ---- the total of a function that is quadratic on every slice: the fractions f / Phi added up. Rays go round once. ---- */
const det = (p, q) => p[0] * q[1] - p[1] * q[0], coords = (x, p, q) => [det(x, q) / det(p, q), det(p, x) / det(p, q)];
const total = (R, f, h, x = [.37, .81]) => sum(R.map((p, i) => { const j = (i + 1) % R.length, q = R[j], [a, b] = coords(x, p, q); return (a * f[i] + b * f[j]) * (a * h[i] + b * h[j]) / (Math.abs(det(p, q)) * a * b); }));
const CROSS = [[1, 0], [0, 1], [-1, 0], [0, -1]], ONE = [1, 1, 1, 1], ALT = [1, -1, 1, -1], TOTALS = [total(CROSS, ONE, ONE), total(CROSS, ONE, ALT), total(CROSS, ALT, ALT)].map(v => Math.round(v * 1e6) / 1e6 + 0);
const signs = r => [1, r - 3], BLOW = [[1, 0], [1, 1], [0, 1], [-1, -1]], NEW = [0, 1, 0, 0];
/* ---- pictures ---- */
// A roof: heights over the rays, a flat piece over each slice.
const roof = (g, cx, cy, u, P, h, {H = 60, k = 1, fold = 1, look = () => [C.mint, C.teal], tilt = .46, tag = null, base = 1} = {}) => { const at = (p, z = 0) => [cx + p[0] * u, cy + p[1] * u * tilt - z * H], n = P.length; if (base) g.fade(.8, () => { g.line([...P, P[0]].map(p => at(p)), C.line, 2.5); P.forEach(p => g.line([at([0, 0]), at(p)], C.line, 2)); });
  g.fade(k, () => { const O = at([0, 0]); span(n).sort((a, b) => P[a][1] + P[(a + 1) % n][1] - P[b][1] - P[(b + 1) % n][1]).forEach(i => { const j = (i + 1) % n; g.fade(.9, () => g.area([O, at(P[i], h[i]), at(P[j], h[j])], ...look(i), 2.6)); }); P.forEach((p, i) => { g.line([at(p), at(p, h[i])], C.rust, 3, [4, 4]); if (fold) g.line([O, at(p, h[i])], C.teal, 3.4); g.disc(...at(p, h[i]), 6.5, C.gold, C.brown, 2.4); if (tag) { const q = at(p, h[i]); g.text(q[0] + (p[0] > .2 ? 18 : p[0] < -.2 ? -18 : 0), q[1] - (h[i] < 0 ? -20 : Math.abs(p[0]) > .2 ? 8 : 18), tag(i), 18, C.brown); } }); g.disc(...O, 5, C.deep); }); return at; };
const fan = (g, cx, cy, u, P, k = 1, c = C.teal, w = 3.6) => P.forEach(p => k > 0 && g.arrow([cx, cy], [cx + p[0] * u * k, cy + p[1] * u * k], c, w));
const hill = (g, list, x, y, step, z, {k = () => 1, size = 20, mid = (list.length - 1) / 2} = {}) => list.forEach((v, i) => g.fade(k(i), () => { span(v).forEach(j => g.box(x + i * step - step * .4, y - (j + 1) * z, step * .8, z - 1.2, ...HUES[i && i <= mid && j >= list[i - 1] ? 1 : 0], 3)); g.text(x + i * step, y + 17, v, size); }));
const pm = (g, x, y, v, r = 15) => chip(g, x, y, r, v > 0 ? '+' : '−', ...HUES[v > 0 ? 1 : 2]);
return {name: 'One hill for every solid: the solution', poster: 60, logic: {flat, H3, H4, CROSS, ONE, ALT, TOTALS, total, signs, BLOW, NEW, FIVE, ADD: Math.round(total(BLOW, NEW, NEW) * 1e6) / 1e6, SQUARE: [1, -1, 1, -1]}, scenes: [
  /* 1 */ [17, 'The answer', (g, s) => {
    years(g, on(s, .2), ['1987', '1999', '2001', '2004'], 2);
    g.say(on(s, .3), 320, 44, 'In December 2001 **Kalle Karu** proved it for **every** convex polytope, with whole-number corners or without.', {w: 590, size: 20, tone: 'bare'});
    hill(g, H4, 52, 316, 52, 13.6, {k: i => on(s, 1.4 + i * .3)});
    g.say(on(s, 4), 466, 130, 'There is always a hill:\n$h_0\\le h_1\\le\\cdots\\le h_{\\lfloor d/2\\rfloor}$', {w: 300, tone: 'green', size: 19.5});
    g.say(on(s, 7.4), 466, 216, 'Without whole numbers there is no curved space. So he left the space out.', {w: 300}); g.say(on(s, 11.4), 466, 308, 'He worked with **functions** on the shape instead.', {w: 300, tone: 'gold'});
  }],
  /* 2 */ [19, 'Roofs over a shape', (g, s) => {
    const cx = 172, cy = 220, u = 108; if (s > 7) FIVE.forEach((p, i) => { const q = FIVE[(i + 1) % 5]; g.fade(on(s, 7 + i * .4) * .75, () => g.area([[cx, cy], [cx + p[0] * 158, cy + p[1] * 158], [cx + q[0] * 158, cy + q[1] * 158]], HUES[i % 5][0], C.paper, 1)); });
    g.fade(on(s, .6), () => { g.grow([...FIVE, FIVE[0]].map(p => [cx + p[0] * u, cy + p[1] * u]), go(s, .6, 2.2), C.teal, 5); }); fan(g, cx, cy, 152, FIVE, go(s, 4, 5.6), C.rust); FIVE.forEach(p => g.fade(on(s, 1.6), () => g.disc(cx + p[0] * u, cy + p[1] * u, 7, C.paper, C.teal, 2.6))); g.fade(on(s, 2.8), () => g.disc(cx, cy, 7, C.deep));
    g.say(on(s, .3), 494, 66, 'Start small: a flat shape with $r=5$ corners.', {w: 256}); g.say(on(s, 2.8), 494, 146, 'Put a point inside. Send a **ray** through every corner.', {w: 256, tone: 'gold'});
    g.say(on(s, 7), 494, 236, 'The rays cut the plane into slices. All together they are called a **fan**, $\\Sigma$.', {w: 256, tone: 'blue'}); g.say(on(s, 12), 494, 344, 'In higher dimensions there is one cone over every side. No whole numbers needed.', {w: 262, tone: 'green'});
  }],
  /* 3 */ [21, 'Roofs over a shape', (g, s) => {
    const want = [.8, .3, 1.15, .55, 1.3], h = want.map((v, i) => s < 11 ? v * go(s, 3 + i * 1.3, 4 + i * 1.3) : v + .35 * Math.sin((s - 11) * 1.3 + i * 2) * go(s, 11, 12));
    roof(g, 170, 262, 126, FIVE, h, {k: on(s, 2), H: 82});
    g.say(on(s, .3), 320, 32, 'Now put a roof over the fan: one flat piece over each slice.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 3), 492, 112, 'Choose a height at every ray. In the middle the height is 0.', {w: 260, tone: 'gold'}); g.say(on(s, 9.4), 492, 206, 'That fixes the whole roof. Each piece is **linear**: flat, but tilted.', {w: 260, tone: 'blue'});
    g.say(on(s, 14.4), 492, 304, 'So $r$ rays give $r$ free numbers.', {w: 260, tone: 'green'});
  }],
  /* 4 */ [23, 'Roofs over a shape', (g, s) => {
    const a = .75 * Math.cos(s * .7), b = .6 * Math.sin(s * .7); roof(g, 164, 246, 118, FIVE, FIVE.map(p => a * p[0] - b * p[1]), {k: on(s, .8), H: 80, fold: 0, look: () => [C.sand, C.sand]});
    g.say(on(s, .3), 320, 32, 'Some roofs have no fold at all. They are one tilted board.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 3), 492, 104, 'Boards tell us nothing about the shape. So **boards count as 0**.', {w: 266, tone: 'red'}); g.say(on(s, 7.4), 492, 194, 'A board can tilt in 2 directions. So 2 of the $r$ numbers go away.', {w: 266, tone: 'blue'});
    g.say(on(s, 12), 492, 280, 'What is left has size $h_1=r-2$.', {w: 266, tone: 'gold'}); g.say(on(s, 16), 320, 386, 'For our 5 corners: $\\ (1,\\,5-2,\\,1)=(1,3,1)$. That is its toric list!', {w: 570, size: 20, tone: 'green'});
  }],
  /* 5 */ [27, 'Repairing the square', (g, s) => {
    const q = go(s, 8.6, 11), h = ALT.map(v => v * q); g.say(on(s, .3), 320, 32, 'One dimension up, a square side makes trouble.', {tone: 'bare', size: 20.5, w: 600});
    const at = (p, z = 0) => [160 + p[0] * 128, 228 + p[1] * 54 - z * 56]; g.fade(on(s, 1), () => { g.line([...FOUR, FOUR[0]].map(p => at(p)), C.line, 3.5); if (s < 15.6) g.area(FOUR.map((p, i) => at(p, h[i])), C.mint, C.teal, 3.5); else [2, 3, 1, 0].sort((a, b) => FOUR[a][1] + FOUR[(a + 1) % 4][1] - FOUR[b][1] - FOUR[(b + 1) % 4][1]).forEach(i => { const j = (i + 1) % 4; g.fade(.92, () => g.area([at([0, 0]), at(FOUR[i], h[i]), at(FOUR[j], h[j])], HUES[i % 2][0], C.teal, 3)); }); FOUR.forEach((p, i) => { g.line([at(p), at(p, h[i])], C.rust, 3, [4, 4]); g.disc(...at(p, h[i]), 8, C.gold, C.brown, 2.6); if (q > .6) g.text(at(p, h[i])[0], at(p, h[i])[1] + (h[i] > 0 ? -20 : 20), h[i] > 0 ? '+1' : '−1', 20, C.brown); }); if (s > 15.6) g.disc(...at([0, 0]), 8, C.sand, C.rust, 3); });
    g.say(on(s, 1.6), 492, 86, 'Over a triangle: 3 free heights.', {w: 276}); g.say(on(s, 5), 492, 162, 'A square has 4 corners. A flat piece knows only 3 numbers.', {w: 276, tone: 'red', size: 18});
    g.say(on(s, 9), 492, 240, 'Heights $+1,-1,+1,-1$ can never be flat.', {w: 270, tone: 'gold'}); g.say(on(s, 15.6), 492, 320, 'So **one extra roof** is allowed: folded at a new ray in the middle.', {w: 270, tone: 'green'});
    g.say(on(s, 21), 320, 402, 'A side with $n$ corners gets $n-3$ extras, just like $g=1+(n-3)\\,x$.', {w: 624, size: 18, tone: 'blue'});
  }],
  /* 6 */ [20, 'Repairing the square', (g, s) => {
    const X = i => 62 + i * 92, Y = (i, j) => 212 + (j - (H3[i] - 1) / 2) * 46; H3.forEach((v, i) => { span(v).forEach(j => g.fade(on(s, 1.4 + i * 1.5 + j * .15), () => g.box(X(i) - 26, Y(i, j) - 18, 52, 36, ...HUES[i], 8, 2.4))); g.say(on(s, 1.4 + i * 1.5), X(i), 62, '$H_' + i + '$', {tone: 'bare', size: 21}); g.fade(on(s, 7.6), () => g.text(X(i), 354, v, 27, C.deep)); });
    g.say(on(s, .3), 508, 64, 'Now multiply roofs, and sort the results into layers.', {w: 240}); g.say(on(s, 3.6), 508, 158, 'Layer $H_k$ holds the products of degree $k$. Boards still count as 0.', {w: 240, tone: 'blue'});
    g.glow(on(s, 7.6), 30, 334, 340, 42, s); g.say(on(s, 7.6), 508, 260, 'For the cube the sizes are $1,5,5,1$.', {w: 240, tone: 'gold'}); g.say(on(s, 11.6), 508, 350, 'In general, $\\dim H_k=h_k$. The layers count Stanley’s list.', {w: 240, tone: 'green'});
    g.say(on(s, 16), 200, 402, 'Karu could build on this known fact.', {tone: 'bare', size: 17.5, w: 380});
  }],
  /* 7 */ [22, 'The sign rule', (g, s) => {
    const k = go(s, 1, 2.6); roof(g, 150, 250, 112, FIVE, FIVE.map(() => 1.3 * k), {H: 80, tag: k > .9 ? () => '1' : null});
    g.say(on(s, .3), 320, 32, 'One roof is special. It has height 1 all the way round the shape.', {tone: 'bare', size: 20, w: 620});
    g.say(on(s, 3), 486, 92, 'Call it $\\ell$. It is a bowl.', {w: 280, tone: 'gold', to: [238, 160], bend: -12}); g.say(on(s, 6), 486, 168, 'The shape bulges out, so $\\ell$ bends **upwards** at every ray.', {w: 280, tone: 'blue'});
    g.say(on(s, 10), 486, 250, 'Multiply by $\\ell$ and you go up one layer: $\\ H_k\\to H_{k+1}$.', {w: 280}); g.say(on(s, 14.4), 320, 366, '**If nothing gets lost** on the way to the middle, every layer fits inside the next one. Then $h_k\\le h_{k+1}$, and that is the hill.', {w: 590, size: 19.5, tone: 'green'});
  }],
  /* 8 */ [26, 'The sign rule', (g, s) => {
    const cx = 146, cy = 212, u = 104, Q = [['x+y', 1, -1, 1], ['y-x', -1, -1, -1], ['-x-y', -1, 1, 1], ['x-y', 1, 1, -1]]; g.fade(on(s, .6), () => { Q.forEach(([, a, b], i) => g.box(a > 0 ? cx : cx - u, b > 0 ? cy : cy - u, u, u, HUES[i][0], C.paper, 2, 1)); g.area([[cx + 74, cy], [cx, cy - 74], [cx - 74, cy], [cx, cy + 74]], null, C.teal, 4); fan(g, cx, cy, u + 10, CROSS, 1, C.rust); });
    Q.forEach(([t, a, b], i) => g.fade(on(s, 3.4 + i * .5), () => g.text(cx + a * 66, cy + b * 82, minus(t.replace(/-/g, ' − ').replace('+', ' + ').trim()), 17.5)));
    g.say(on(s, .3), 320, 32, 'Is anything ever lost? Karu tests it with a number.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2), 474, 88, 'A small shape with 4 rays, and its bowl $\\ell$.', {w: 310}); g.say(on(s, 6), 474, 170, '$\\displaystyle\\langle f\\rangle=\\sum_{\\sigma}\\frac{f_\\sigma}{\\Phi_\\sigma}$', {w: 300, size: 22, tone: 'gold'});
    g.say(on(s, 8.4, 19.6), 474, 268, 'Add one fraction for every slice $\\sigma$. On top is the formula of $f$ there. Below, $\\Phi_\\sigma$ is 0 on both edges: here $\\pm xy$.', {w: 318, size: 17.5, tone: 'blue'});
    g.say(on(s, 15), 320, 372, '$\\langle\\ell^2\\rangle=\\dfrac{(x+y)^2}{xy}-\\dfrac{(y-x)^2}{xy}+\\dfrac{(x+y)^2}{xy}-\\dfrac{(x-y)^2}{xy}=8$', {w: 610, size: 20, tone: 'green'});
    g.say(on(s, 20.2), 474, 268, 'All the letters cancel. A plain number is left: 8. It is twice the area of the square, 4.', {w: 300, tone: 'red'});
  }],
  /* 9 */ [21, 'The sign rule', (g, s) => {
    const D = [[0, -1], [1, 0], [0, 1], [-1, 0]].map(p => [p[0] * .92 + p[1] * .3, p[1] * .92 - p[0] * .3]); roof(g, 146, 196, 116, D, ALT.map(v => -v * go(s, 1, 2.6)), {H: 48, tag: s > 2.8 ? i => ALT[i] > 0 ? '−1' : '+1' : null, look: i => [HUES[i % 2 ? 0 : 3][0], C.teal]});
    g.say(on(s, .3), 320, 32, 'Take another roof: $f=|x|-|y|$, up at two rays, down at two.', {tone: 'bare', size: 19.5, w: 620});
    g.say(on(s, 3.6), 480, 98, 'Together with the bowl: $\\ \\langle\\ell\\cdot f\\rangle=0$.', {w: 300}); g.say(on(s, 6.4), 480, 166, 'Then $f$ is called **primitive**. It is new in its layer.', {w: 300, tone: 'blue'});
    g.say(on(s, 10), 480, 238, 'With itself: $\\ \\langle f\\cdot f\\rangle=-8$.', {w: 300, tone: 'red', size: 19.5});
    g.say(on(s, 13), 320, 368, '**The sign rule.** For every primitive $f\\neq0$ in layer $k$:\n$(-1)^k\\,\\langle\\ell^{\\,d-2k}f^2\\rangle>0$. The number is **never 0**.', {w: 580, size: 20, tone: 'gold'});
  }],
  /* 10 */ [18, 'The sign rule', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Why is this enough? Suppose something did get lost.', {tone: 'bare', size: 20.5, w: 600});
    [['Lost on the way:', '$\\ell^{\\,d-2k}f=0$', ''], ['So $f$ is primitive, and its number is', '$\\langle\\ell^{\\,d-2k}f^2\\rangle=0$', 'blue'], ['But the sign rule says:', 'never 0, unless $f=0$', 'red']].forEach(([a, b, t], i) => { const y = 108 + i * 84; g.say(on(s, 1.4 + i * 3.6), 178, y, a, {tone: 'bare', w: 300, size: 18.5}); g.say(on(s, 2.2 + i * 3.6), 462, y, b, {tone: t, w: 310, size: 20}); if (i) g.arrow([462, y - 60], [462, y - 60 + 34 * go(s, 1.2 + i * 3.6, 1.9 + i * 3.6)], C.rust, 3.6); });
    g.say(on(s, 13), 320, 366, 'So only $f=0$ is ever lost. **The sign rule gives the hill.**', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 11 */ [24, 'The proof in the plane', (g, s) => {
    const w = go(s, 4, 15), P = span(6).map(i => { const a = T * i / 6 + .32 * w * Math.sin(s * 1.1 + i * 2.1); return [Math.sin(a), -Math.cos(a)]; }); fan(g, 150, 214, 118, P, go(s, .6, 1.6)); g.disc(150, 214, 6, C.deep);
    g.say(on(s, .3), 320, 32, 'In the plane, layer 1 is the only one that matters.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2), 480, 84, 'Its signs for $r=6$ rays:', {tone: 'bare', size: 18.5}); [1, -1, -1, -1].forEach((v, i) => g.fade(on(s, 2.4 + i * .3), () => pm(g, 414 + i * 44, 124, v, 17)));
    g.say(on(s, 4.4), 480, 192, 'Slide the rays slowly. All the numbers change slowly too.', {w: 296, tone: 'blue'}); g.say(on(s, 9), 480, 282, 'A sign could only flip by passing through 0. A short calculation shows that **0 never happens**.', {w: 296, tone: 'gold'});
    g.say(on(s, 16), 320, 386, 'So the signs depend only on how many rays there are:\none plus, and $r-3$ minuses.', {w: 540, size: 19, tone: 'green'});
  }],
  /* 12 */ [22, 'The proof in the plane', (g, s) => {
    const n = s < 9 ? 3 : s < 11.5 ? 4 : s < 14 ? 5 : 6, ALL = [0, 1 / 3, 2 / 3, .5, .15, .82], P = ALL.slice(0, n).map(a => [Math.sin(T * a), -Math.cos(T * a)]); P.forEach((p, i) => { const k = i < 3 ? 1 : go(s, 9 + (i - 3) * 2.5, 9.7 + (i - 3) * 2.5); g.arrow([140, 220], [140 + p[0] * 112 * k, 220 + p[1] * 112 * k], i > 2 ? C.gold : C.teal, i > 2 ? 5 : 4); }); g.disc(140, 220, 6, C.deep);
    g.say(on(s, .3), 320, 32, 'And why exactly these signs? Add one ray at a time.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 1.4), 470, 92, 'With 3 rays there is only the bowl. $\\langle\\ell^2\\rangle$ is twice an area, so it is **plus**.', {w: 320, tone: 'gold'});
    g.say(on(s, 6.4), 470, 194, 'A new ray adds one new roof $\\lambda$: height 1 there and 0 at all the others. $\\langle\\lambda^2\\rangle$ is always **minus**.', {w: 320, tone: 'red'});
    [1, -1, -1, -1].slice(0, n - 2).forEach((v, i) => g.fade(i ? on(s, 9 + (i - 1) * 2.5) : on(s, 2), () => pm(g, 400 + i * 48, 282, v, 18)));
    g.say(on(s, 14.6), 320, 380, 'The old roofs don’t mix with $\\lambda$: they have no fold there. **In the plane, the sign rule is proved.**', {w: 580, size: 19, tone: 'green'});
  }],
  /* 13 */ [21, 'Every dimension', (g, s) => {
    const sq = (cx, cy, u) => ring(4, T / 8).map(p => [cx + p[0] * u, cy + p[1] * u]), A = sq(112, 190, 78), B = sq(314, 190, 78), tri = [[540, 116], [600, 244], [480, 244]];
    g.fade(on(s, .8), () => { g.area(tri, C.mint, C.teal, 4.5); tri.forEach(p => g.disc(...p, 7, C.paper, C.teal, 2.5)); }); g.fade(on(s, 6), () => { g.area(A, C.sand, C.rust, 4.5); A.forEach(p => g.disc(...p, 7, C.paper, C.rust, 2.5)); }); g.fade(on(s, 9.4), () => { g.arrow([184, 190], [184 + 60 * go(s, 9.4, 10.2), 190], C.rust, 4); g.area(B, C.mint, C.teal, 4.5); B.forEach(p => { g.line([[314, 190], [mix(314, p[0], go(s, 10, 11)), mix(190, p[1], go(s, 10, 11))]], C.rust, 3.5); g.disc(...p, 7, C.paper, C.teal, 2.5); }); g.disc(314, 190, 8, C.gold, C.brown, 2.8); });
    g.say(on(s, .3), 320, 34, 'In higher dimensions there are two kinds of sides.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 1.6), 526, 300, 'Every side like a triangle? **Peter McMullen** had already proved the sign rule.', {w: 216, tone: 'green', size: 17.5}); g.say(on(s, 6), 112, 294, 'Bigger sides, like a square? Not known yet.', {w: 200, tone: 'red', size: 17.5}); g.say(on(s, 10), 314, 294, 'Cut them up, with a new ray in the middle.', {w: 190, tone: 'gold', size: 17.5});
    g.say(on(s, 14.6), 320, 396, 'Cut until all sides are like triangles. Then go **backwards**, cut by cut.', {w: 626, size: 18, tone: 'blue'});
  }],
  /* 14 */ [24, 'Every dimension', (g, s) => {
    const k = go(s, 5, 7), P = [[60, 306], [60, 178], [150, 100], [246, 150], [262, 306]], cut = [[111, 134], [198, 125]], big = [P[0], P[1], cut[0], cut[1], P[3], P[4]], cap = [cut[0], P[2], cut[1]].map(([x, y]) => [x + 12 * k, y - 26 * k]);
    g.fade(on(s, .6), () => { g.area(big, C.mint, C.teal, 4.5); g.area(cap, C.gold, C.brown, 4.5); if (k === 0) { g.area(P, C.mint, C.teal, 4.5); g.line(cut, C.rust, 4 * go(s, 2.6, 3.4), [8, 7]); } });
    g.say(on(s, .3), 320, 32, 'One step backwards, seen as a cut through a solid.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2.6), 472, 92, 'A new ray means a new side. It cuts a small piece off the shape.', {w: 316, tone: 'gold'});
    g.say(on(s, 7), 472, 196, 'Karu shows that the numbers add up like areas:\n**whole = cut shape + piece**', {w: 316, tone: 'blue', size: 19}); g.say(on(s, 12.6), 472, 296, 'If both parts have the right sign, their sum has it too.', {w: 316, tone: 'green'});
    g.say(on(s, 17), 320, 384, 'And the small piece? It looks like something from **lower dimensions**, where the rule was proved just before. This is called induction.', {w: 610, size: 18.5});
  }],
  /* 15 */ [17, 'Every dimension', (g, s) => {
    const t = ['triangle-like sides: known', 'undo the last cut', 'undo the next cut', '…', 'your polytope']; t.forEach((w, i) => { const a = 1 + i * 1.5, y = 332 - i * 62; g.fade(on(s, a), () => { g.box(32 + i * 14, y - 21, 270, 42, i === 4 ? C.gold : i ? C.mint : C.lilac || C.sand, i === 4 ? C.brown : C.teal, 9, 2.8); g.text(167 + i * 14, y, w, 18.5, C.ink); }); if (i) { const q = go(s, a - .5, a); if (q > 0) g.arrow([167 + i * 14, y + 41], [167 + i * 14, y + 41 - 19 * q], C.rust, 3.4); } });
    g.say(on(s, .3), 494, 76, 'The whole proof is a ladder.', {w: 260}); g.say(on(s, 3), 494, 164, 'On every rung the sign rule still holds.', {w: 260, tone: 'blue'}); g.say(on(s, 8.4), 494, 262, 'Sign rule, so nothing is lost. Nothing lost, so **a hill**.', {w: 260, tone: 'green'}); g.say(on(s, 12.4), 494, 360, 'And no corner ever had to be a whole number.', {w: 260, tone: 'gold'});
  }],
  /* 16 */ [21, 'What is sure, what is open', (g, s) => {
    g.say(on(s, .2), 320, 32, 'Where it stands', {tone: 'big', size: 23, w: 500});
    g.fade(on(s, 1), () => g.tick(56, 98, 13)); g.say(on(s, 1), 346, 98, 'Every convex polytope has a hill. Checked by referees and printed in a journal in 2004.', {w: 520, tone: 'green'});
    g.fade(on(s, 5.6), () => g.text(56, 188, '?', 34, C.rust)); g.say(on(s, 5.6), 346, 188, 'Nets without a shape, the **Gorenstein* lattices**: Stanley’s second question is still open.', {w: 520, tone: 'gold'});
    g.fade(on(s, 10), () => g.text(56, 278, '?', 34, C.rust)); g.say(on(s, 10), 346, 278, 'Exactly **which** lists can appear? For triangle-like sides we know. For all polytopes, nobody knows yet.', {w: 520, tone: 'gold'});
    g.say(on(s, 15), 320, 376, 'Karu took away the space and kept the algebra. The hill stayed.', {w: 560, size: 20, tone: 'blue'});
  }]
]};
});
