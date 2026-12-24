longFilms.add('stanley-01-solution', K => {
const {span, sum, C, go, mix, on, spot, card, chip, years, project, OCTAHEDRON, HUES, times} = K;
/* ---- the octahedron: corners a, a′, b, b′, c, c′ at (±1, 0, 0), (0, ±1, 0), (0, 0, ±1) ---- */
const NAME = ['a', 'a′', 'b', 'b′', 'c', 'c′'], P3 = OCTAHEDRON.points, isFace = f => new Set(f.map(i => i >> 1)).size === new Set(f).size;
const EDGES = span(6).flatMap(i => span(i).filter(j => isFace([i, j])).map(j => [j, i])), LAYERS = [['1'], ['a', 'b', 'c'], ['ab', 'ac', 'bc'], ['abc']];
// Multiplying by l = a + b + c: every letter times a letter it does not contain. Squares are 0.
const mult = (w, l = ['a', 'b', 'c']) => l.filter(x => !w.includes(x)).map(x => [...(w === '1' ? '' : w), x].sort().join('')), MAP = LAYERS[1].map(w => LAYERS[2].map(v => mult(w).includes(v) ? 1 : 0));
const FOUR = [['1'], ['a', 'b', 'c', 'd'], ['ab', 'ac', 'ad', 'bc', 'bd', 'cd'], ['abc', 'abd', 'acd', 'bcd'], ['abcd']];
// Mixes of some corners only, and what they lose in layer 1.
const PART = [['a', '$a\\cdot a=0$', 'a'], ['a+b', '$(a+b)(a-b)=0$', 'a − b'], ['a+b+c', 'nothing is lost', '']];
// The square 1234: the value of x₂² depends on the points 1, 2, 3. One common factor is left out.
const det = (p, q) => p[0] * q[1] - p[1] * q[0], SQ = [[1.5, -.35], [.55, 1.05], [-1.2, .28], [-.4, -1.05]], swing = k => { const a = mix(-.62, .75, k), r = 1.23; return [-r * Math.cos(a), r * Math.sin(a)]; }, STOP = (Math.atan2(.35, 1.5) + .62) / 1.37, value = p => -det(SQ[0], p) / (det(SQ[0], SQ[1]) * det(SQ[1], p));
const oct = (g, cx, cy, u, turn, {name = 1, r = 16, edge = () => [C.teal, 3.5], dot = () => HUES[0], tri = null} = {}) => { const P = P3.map(p => project(p, turn)), at = i => [cx + P[i][0] * u, cy + P[i][1] * u]; if (tri) g.fade(tri[1], () => g.area(tri[0].map(at), C.gold, C.brown, 3)); [...EDGES].sort((a, b) => P[a[0]][2] + P[a[1]][2] - P[b[0]][2] - P[b[1]][2]).forEach(e => { const far = P[e[0]][2] + P[e[1]][2] < -.5, [c, w] = edge(e); g.fade(far && c === C.teal ? .35 : 1, () => g.line([at(e[0]), at(e[1])], c, w)); }); span(6).sort((a, b) => P[a][2] - P[b][2]).forEach(i => chip(g, ...at(i), r, name ? NAME[i] : '', ...dot(i))); return at; };
/* ---- the layers as cards ---- */
const X = k => 52 + k * 108, Y = (k, i, n) => 208 + (i - (n - 1) / 2) * 84, place = w => { const k = w === '1' ? 0 : w.length, row = LAYERS[k]; return [X(k), Y(k, row.indexOf(w), row.length)]; };
const layers = (g, k, look = () => HUES[0]) => LAYERS.forEach((row, d) => row.forEach(w => g.fade(k(d), () => card(g, ...place(w), 50, w, ...look(w), C.ink, 22)))), arrows = (g, k, from, to, colour = C.rust, w = 4) => { const [p, q] = [place(from), place(to)]; if (k > 0) g.arrow([p[0] + 28, p[1] + (q[1] - p[1]) * .1], [mix(p[0] + 34, q[0] - 29, k), mix(p[1] + (q[1] - p[1]) * .1, q[1] - (q[1] - p[1]) * .1, k)], colour, w); };
const heads = (g, k) => LAYERS.forEach((row, d) => { g.say(k(d), X(d), 52, '$A^' + d + '$', {tone: 'bare', size: 21}); g.fade(k(d), () => g.text(X(d), 372, row.length, 27, C.deep)); });
return {name: 'Counting the faces of a sphere: the solution', poster: 118, logic: {NAME, P3, EDGES, LAYERS, MAP, FOUR, SQ, value, swing, STOP}, scenes: [
  /* 1 */ [15, 'The answer', (g, s) => {
    years(g, on(s, .2), ['1971', '1980', '2018', '2021', '2023'], 2);
    g.say(on(s, .3), 320, 46, 'In December 2018 **Karim Adiprasito** gave a proof that works for every triangulated sphere.', {w: 580, size: 20, tone: 'bare'});
    [1, 4, 10, 4, 1].forEach((v, i) => g.fade(on(s, 1.6 + i * .25), () => { span(v).forEach(j => g.box(40 + i * 50, 300 - j * 17, 42, 15.5, ...HUES[i && i < 3 && j >= [0, 1, 4][i] ? 1 : 0], 3)); g.text(61 + i * 50, 334, v, 21); }));
    g.say(on(s, 4), 460, 136, 'The hill climbs to its middle:\n$h_0\\le h_1\\le\\cdots\\le h_{\\lfloor d/2\\rfloor}$', {w: 320, tone: 'green', size: 19.5}); g.say(on(s, 7), 460, 222, 'Its steps are never too steep: $(g_0,g_1,\\dots)$ is an M-vector.', {w: 320, tone: 'green', size: 19.5});
    g.say(on(s, 10.6), 460, 308, 'The idea: turn the shape into **algebra**, and climb inside the algebra.', {w: 300, tone: 'gold'});
  }],
  /* 2 */ [24, 'A shape becomes algebra', (g, s) => {
    const lit = s > 7.6 && s < 11 ? [0, 2] : null, tri = s > 11 && s < 14.4 ? [[0, 2, 4], on(s, 11, 14)] : null, no = s > 14.4;
    const at = oct(g, 176, 222, 128, .55, {edge: ([i, j]) => lit && lit.includes(i) && lit.includes(j) ? [C.rust, 7] : [C.teal, 3.5], dot: i => (lit && lit.includes(i)) || (tri && tri[0].includes(i)) ? HUES[1] : no && i < 2 ? HUES[4] : HUES[0], tri, r: 18});
    if (no) g.fade(on(s, 14.4), () => g.line([[mix(at(0)[0], at(1)[0], .13), mix(at(0)[1], at(1)[1], .13)], [mix(at(0)[0], at(1)[0], .87), mix(at(0)[1], at(1)[1], .87)]], C.red, 3.5, [7, 8]));
    g.say(on(s, .3), 320, 36, 'Give every corner a letter, and multiply letters.', {tone: 'bare', size: 21, w: 580});
    g.say(on(s, 1.6, 7.4), 508, 110, 'Opposite corners get $a$ and $a^\\prime$, $b$ and $b^\\prime$, $c$ and $c^\\prime$.', {w: 240}); g.say(on(s, 7.8), 508, 110, '$a$ and $b$ share an edge, so $a\\cdot b$ stays.', {w: 240, tone: 'green'});
    g.say(on(s, 11), 508, 186, '$a,b,c$ form a triangle, so $a\\cdot b\\cdot c$ stays.', {w: 240, tone: 'green'}); g.say(on(s, 14.4), 508, 268, '$a$ and $a^\\prime$ share no face. So we set $a\\cdot a^\\prime=0$.', {w: 240, tone: 'red'});
    g.say(on(s, 18.6), 320, 396, '**One rule:** a product is 0 unless its corners form a face. This is the **face ring** of $\\Delta$.', {w: 580, tone: 'gold', size: 19});
  }],
  /* 3 */ [24, 'A shape becomes algebra', (g, s) => {
    const k = go(s, 12, 13.4), at = oct(g, 176, 196, 104, .55, {name: 0, r: 17, dot: i => HUES[k > .5 ? [0, 2, 3][i >> 1] : 0]}); span(6).forEach(i => g.text(...at(i), k > .5 ? NAME[i][0] : NAME[i], 19));
    g.say(on(s, .3), 320, 30, 'That is still too much. Now give every corner a place in space.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2.6), 508, 90, '$a$ sits at $(1,0,0)$,\n$a^\\prime$ sits at $(-1,0,0)$.', {w: 244, size: 18});
    g.say(on(s, 6), 506, 180, 'One sum for each direction:\n$\\theta_1=a-a^\\prime$\n$\\theta_2=b-b^\\prime$, $\\theta_3=c-c^\\prime$', {w: 262, tone: 'blue', size: 18});
    g.say(on(s, 10.4), 508, 282, 'Set these sums to 0. Then $a^\\prime=a$, $b^\\prime=b$, $c^\\prime=c$.', {w: 244, tone: 'gold'});
    g.say(on(s, 15), 320, 366, 'But $a\\cdot a^\\prime$ was 0. So now $a\\cdot a=0$, and also $b\\cdot b=0$ and $c\\cdot c=0$.', {w: 590, tone: 'green', size: 19}); g.say(on(s, 19.4), 320, 414, 'Only three letters are left, and no letter can be used twice.', {w: 600, tone: 'bare', size: 18});
  }],
  /* 4 */ [22, 'A shape becomes algebra', (g, s) => {
    const k = d => on(s, 1 + d * 1.8); layers(g, k); heads(g, k);
    g.say(on(s, .3), 520, 60, 'What is left? Sort the products by length.', {w: 220}); g.say(on(s, 4.6), 520, 150, 'The layer $A^k$ holds the products of $k$ letters.', {w: 220, tone: 'blue'});
    g.glow(on(s, 9.6), 24, 350, 380, 44, s); g.say(on(s, 9.6), 520, 246, 'The sizes are $1,3,3,1$. That is the **h-vector**!', {w: 220, tone: 'gold'});
    g.say(on(s, 14), 520, 350, 'It works for **every** triangulated sphere: \n$\\dim A^k(\\Delta)=h_k$.', {w: 226, tone: 'green'});
  }],
  /* 5 */ [16, 'A shape becomes algebra', (g, s) => {
    const i = Math.min(2, Math.max(0, Math.floor((s - 3) / 2.2))), pair = [['a', 'bc'], ['b', 'ac'], ['c', 'ab']][i], lit = s > 3 ? pair : [];
    if (s > 3) g.hop([place(pair[0])[0] + 27, place(pair[0])[1]], [place(pair[1])[0] - 27, place(pair[1])[1]], 0, go(s, 3 + i * 2.2, 3.8 + i * 2.2), C.rust, 3.5);
    layers(g, () => 1, w => lit.includes(w) ? HUES[1] : HUES[s > 3 && w === 'abc' ? 2 : 0]); heads(g, () => 1);
    g.say(on(s, .3), 520, 72, 'The mirror lives here too. Every product has a **partner**.', {w: 220}); pair.length && span(3).forEach(j => g.say(on(s, 3 + j * 2.2, j < 2 ? 5 + j * 2.2 : undefined, .3), 520, 164, '$' + ['a\\cdot bc', 'b\\cdot ac', 'c\\cdot ab'][j] + '=abc$', {size: 23, tone: 'gold'}));
    g.say(on(s, 10.4), 520, 262, 'Together they reach the top, and the top isn’t 0. So layers $k$ and $d-k$ have the same size.', {w: 226, tone: 'green'});
  }],
  /* 6 */ [23, 'The key map', (g, s) => {
    const L = [['a', 'ab', 'ac'], ['b', 'ab', 'bc'], ['c', 'ac', 'bc']], hue = [C.rust, C.blue, C.plum]; L.forEach(([w, ...to], i) => to.forEach((v, j) => arrows(g, go(s, 7 + i * 3 + j * .5, 7.9 + i * 3 + j * .5), w, v, hue[i])));
    layers(g, () => 1, w => s > 7 && s < 16 && w === ['a', 'b', 'c'][Math.min(2, Math.floor((s - 7) / 3))] ? HUES[1] : HUES[0]); heads(g, () => 1);
    g.say(on(s, .3), 520, 66, 'How do we climb from one layer to the next? **Multiply.**', {w: 220}); g.say(on(s, 3), 520, 164, 'Use the mix of all letters:\n$\\ell=a+b+c$', {w: 220, tone: 'gold', size: 19});
    g.say(on(s, 7, 10, .3), 520, 256, '$a\\cdot\\ell=a\\cdot a+ab+ac$\n$=ab+ac$', {w: 230, size: 19}); g.say(on(s, 10.3, 13, .3), 520, 256, '$b\\cdot\\ell=ab+bc$', {w: 230, size: 20}); g.say(on(s, 13.3, 16.4, .3), 520, 256, '$c\\cdot\\ell=ac+bc$', {w: 230, size: 20});
    g.say(on(s, 17), 520, 268, 'Each letter lands on a different sum. **Could something get lost on the way?**', {w: 224, tone: 'red'});
  }],
  /* 7 */ [23, 'The key map', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Suppose some mix of $a,b,c$ is sent to 0.', {tone: 'bare', size: 21, w: 580});
    g.say(on(s, 2.2), 320, 90, '$(\\alpha a+\\beta b+\\gamma c)\\cdot\\ell=(\\alpha+\\beta)\\,ab+(\\alpha+\\gamma)\\,ac+(\\beta+\\gamma)\\,bc$', {w: 600, size: 20, tone: 'blue'});
    g.say(on(s, 3), 122, 154, '$\\alpha,\\beta,\\gamma$ are plain numbers', {w: 220, tone: 'bare', size: 17.5, to: [150, 112]});
    [['ab', '\\beta=-\\alpha'], ['ac', '\\gamma=-\\alpha'], ['bc', '\\beta+\\gamma=-2\\alpha=0']].forEach(([t, f], i) => { const y = 206 + i * 54, a = 6 + i * 2.2; g.fade(on(s, a), () => { card(g, 86, y, 44, t, ...HUES[0], C.ink, 20); g.arrow([116, y], [158, y], C.rust, 4); }); g.say(on(s, a), 262, y, '$' + f + '$', {size: 20, w: 240}); });
    g.say(on(s, 6), 506, 192, 'Each product must vanish by itself.', {w: 230}); g.say(on(s, 12.4), 506, 278, 'So $\\alpha=\\beta=\\gamma=0$. **Nothing gets lost.**', {w: 230, tone: 'green', size: 19.5});
    g.say(on(s, 16), 320, 386, 'If nothing gets lost, the next layer has room for all of this one. So $h_k\\le h_{k+1}$. **That is the climb!**', {w: 580, size: 19.5, tone: 'gold'});
  }],
  /* 8 */ [23, 'The key map', (g, s) => {
    const X4 = k => 40 + k * 80, at = w => { const k = w === '1' ? 0 : w.length, r = FOUR[k]; return [X4(k), 206 + (r.indexOf(w) - (r.length - 1) / 2) * 50]; };
    FOUR[1].forEach((w, i) => mult(w, ['a', 'b', 'c', 'd']).forEach(v => g.grow([at(w), at(v)], go(s, 3 + i * .4, 4.4 + i * .4), HUES[i + 1][1], 2.6))); const gone = ['ab', 'ac', 'ad', 'bc'], left = go(s, 12.4, 13.4);
    FOUR.forEach((r, k) => r.forEach(w => { const spare = k === 2 && !gone.includes(w); g.fade(on(s, .4 + k * .4), () => card(g, ...at(w), 40, w, ...(spare && left > .5 ? HUES[1] : HUES[0]), C.ink, w.length > 3 ? 15 : 18)); })); FOUR.forEach((r, k) => g.fade(on(s, .4 + k * .4), () => g.text(X4(k), 388, r.length, 25, C.deep)));
    g.say(on(s, .3), 200, 26, 'One dimension higher: four letters', {tone: 'bare', size: 19, w: 380});
    g.say(on(s, 3), 516, 54, 'Four letters climb into six pairs, with no loss.', {w: 240}); g.say(on(s, 8), 516, 150, 'Now set $\\ell$ to 0 as well. Everything that came from below disappears.', {w: 240, tone: 'blue'});
    g.say(on(s, 12.4), 516, 252, 'What is left has size $6-4=2$. That is the step $g_2$.', {w: 226, tone: 'gold'}); g.say(on(s, 16.6), 516, 360, 'So the steps count products of letters. Macaulay’s limit makes them an **M-vector**.', {w: 240, tone: 'green'});
  }],
  /* 9 */ [22, 'Finding a good mix', (g, s) => {
    g.say(on(s, .3), 320, 36, 'So everything rests on one question: is there always a **good mix** $\\ell$?', {tone: 'bare', size: 20, w: 610});
    PART.forEach(([m, why, lost], i) => { const a = 2.4 + i * 4, y = 112 + i * 66, ok = i === 2; g.fade(on(s, a), () => { g.box(30, y - 25, 150, 50, ok ? C.mint : C.paper, ok ? C.teal : C.line, 10, 2.4); g.text(105, y, 'ℓ = ' + m.replace(/\+/g, ' + '), 20); g.arrow([186, y], [222, y], C.rust, 4); if (ok) g.tick(428, y, 14); else g.cross(426, y, 11); }); g.say(on(s, a + .7), 314, y, why, {tone: ok ? 'green' : 'red', size: 18.5, w: 190}); });
    g.say(on(s, 3.4), 544, 112, 'This mix loses $a$.', {w: 180}); g.say(on(s, 7.4), 544, 178, 'This one: $a-b$.', {w: 180}); g.say(on(s, 11.4), 544, 244, 'This one is good.', {w: 180, tone: 'green'});
    g.say(on(s, 14.4), 176, 344, 'For a bulging shape, geometry hands you a good mix.', {w: 290}); g.say(on(s, 17.4), 474, 344, 'Adiprasito’s claim: for **every** sphere, almost any random choice of places and mix is good.', {w: 304, tone: 'gold'});
  }],
  /* 10 */ [18, 'Finding a good mix', (g, s) => {
    const n = s < 2 ? 0 : Math.min(3, 1 + Math.floor((s - 2) / 3)), room = [0, 2, 2, 3][n];
    g.say(on(s, .3), 320, 36, 'Build the mix **one corner at a time**. Watch how much survives.', {tone: 'bare', size: 20.5, w: 600});
    ['a', 'b', 'c'].forEach((t, i) => g.fade(on(s, 2 + i * 3), () => { if (i) g.text(56 + i * 92 - 46, 116, '+', 27); card(g, 56 + i * 92, 116, 56, t, ...HUES[i + 1], C.ink, 27); })); g.say(on(s, 2), 170, 172, 'the mix so far', {tone: 'bare', size: 17});
    span(3).forEach(i => { const full = i < room; g.fade(on(s, 1.4), () => g.box(36 + i * 92, 216, 80, 62, full ? C.mint : C.paper, full ? C.teal : C.line, 10, 2.6)); if (full) g.tick(76 + i * 92, 248, 14); }); g.say(on(s, 1.4), 168, 304, 'size reached in $A^2$', {tone: 'bare', size: 17.5, w: 320}); g.fade(on(s, 1.4), () => g.text(168, 338, room + ' of 3', 25, room === 3 ? C.deep : C.rust));
    g.say(on(s, 2.6), 494, 114, 'With $a$ alone we reach size 2. Adding $b$ doesn’t help yet.', {w: 260}); g.say(on(s, 8.4), 494, 196, 'With $c$ we reach size 3.', {w: 260, tone: 'green'});
    g.say(on(s, 11), 494, 290, 'A new corner must only save, never spoil. Adiprasito found the exact test for that. He calls it **biased pairing**.', {w: 270, tone: 'gold'});
  }],
  /* 11 */ [25, 'Finding a good mix', (g, s) => {
    const k = go(s, 8.6, 11.2) * STOP + go(s, 14.8, 16.8) * (1 - STOP), p3 = swing(k), Q = [SQ[0], SQ[1], p3, SQ[3]], at = p => [180 + p[0] * 92, 206 - p[1] * 92], v = value(p3), zero = Math.abs(det(SQ[0], p3)) < .02;
    g.say(on(s, .3), 320, 32, 'The smallest example: a square around the point $O$.', {tone: 'bare', size: 20, w: 610});
    if (s > 9.6) g.fade(on(s, 9.6, 14.4), () => { const [x, y] = SQ[0], m = 1.25; g.line([at([x * m, y * m]), at([-x * m, -y * m])], C.red, 2.5, [7, 7]); }); g.line([...Q.map(at), at(Q[0])], C.teal, 4); g.disc(...at([0, 0]), 5, C.ink); g.text(at([0, 0])[0] + 2, at([0, 0])[1] + 19, 'O', 17, C.soft);
    Q.forEach((p, i) => chip(g, ...at(p), 17, i + 1, ...(i === 1 || i === 3 ? HUES[1] : HUES[0])));
    g.say(on(s, 2.2), 506, 108, 'Look only at products with a **gold** corner. Must each have a partner **among them**?', {w: 256, size: 18}); g.say(on(s, 6.2), 506, 206, 'Take $x_2$. Its only chance is itself, because $x_2x_4=0$.', {w: 256, tone: 'blue'});
    g.fade(on(s, 6.8), () => { g.box(40, 322, 280, 40, zero ? C.blush : C.mint, zero ? C.red : C.teal, 10, 2.4); g.text(180, 342, 'value of x₂ · x₂:  ' + (zero ? '0' : v.toFixed(2).replace('-', '−')), 20, zero ? C.red : C.ink); });
    g.say(on(s, 9.8, 14.6), 506, 300, 'If $1$, $3$ and $O$ are in one line, the value is 0. **No partner!**', {w: 256, tone: 'red'}); g.say(on(s, 15.2), 506, 300, 'Move the point a little, and the partner is back.', {w: 256, tone: 'green'});
    g.say(on(s, 19), 320, 396, 'Biased pairing: for points in **general position**, the partner can be found inside the same part.', {w: 590, tone: 'gold', size: 18.5});
  }],
  /* 12 */ [22, 'Finding a good mix', (g, s) => {
    const k = go(s, 3, 4.6), P = [0, 1, 2, 3].map(i => project([Math.cos(i * Math.PI / 2 + .5), 0, Math.sin(i * Math.PI / 2 + .5)], 0, .42)), at = i => [150 + P[i][0] * 104, 212 + P[i][1] * 104], N = [150, 212 - 118 * k], S = [150, 212 + 118 * k];
    if (k > .05) g.fade(k, () => span(4).forEach(i => { g.line([N, at(i)], C.rust, 3); g.line([S, at(i)], C.rust, 3); })); g.line([...span(4).map(at), at(0)], C.teal, 4.5); span(4).forEach(i => chip(g, ...at(i), 13, '', ...HUES[0])); if (k > .4) { chip(g, ...N, 17, 'N', ...HUES[1]); chip(g, ...S, 17, 'S', ...HUES[1]); }
    g.say(on(s, .3), 320, 34, 'Why does that help? Add two poles, and join them to everything.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 5), 470, 92, 'The poles don’t share a face, so $x_N\\cdot x_S=0$.', {w: 320}); g.say(on(s, 8), 470, 180, 'One of the sums $\\theta$ is $\\ x_N+c\\,x_S+\\ell$, and it is 0. Multiply it by $x_N$:', {w: 330, tone: 'blue'});
    g.say(on(s, 11.4), 470, 260, '$x_N\\cdot x_N=-\\ell\\cdot x_N$', {size: 24, tone: 'green', w: 320});
    g.say(on(s, 14.6), 470, 336, 'So pairing with the pole **above** is the same as climbing with $\\ell$ **below**.', {w: 330, tone: 'gold'}); g.say(on(s, 18), 320, 404, 'That lets the proof go up one dimension at a time.', {w: 560, tone: 'bare', size: 19});
  }],
  /* 13 */ [18, 'Finding a good mix', (g, s) => {
    g.say(on(s, .3), 320, 36, 'The hardest part: in big spheres, some pieces are tangled in knots.', {tone: 'bare', size: 20.5, w: 600});
    const T = u => { const a = u * 2 * Math.PI; return [170 + 46 * (Math.sin(a) + 2 * Math.sin(2 * a)) * .92, 212 + 46 * (Math.cos(a) - 2 * Math.cos(2 * a)) * .92, -Math.sin(3 * a)]; }, n = 120, far = go(s, 1.2, 4.4);
    const run = (i, j) => span(j - i + 1).map(q => T((i + q) / n)).filter((_, q) => (i + q) % n <= n * far), draw = pts => pts.length > 1 && g.line(pts, C.teal, 7);
    draw(run(0, n)); const up = span(n).filter(i => T(i / n)[2] > .55); let from = 0; up.forEach((i, q) => { if (q === up.length - 1 || up[q + 1] !== i + 1) { const a = up[from], pts = run(a, i); if (pts.length > 1) { g.line(pts, '#fff', 19); draw(run(Math.max(0, a - 3), Math.min(n, i + 3))); } from = q + 1; } }); if (s > 7) { const p = T((s - 7) * .09 % 1); g.disc(p[0], p[1], 10, C.gold, C.brown, 3); }
    g.say(on(s, 3), 494, 108, 'Then no order of the corners is good enough for the step-by-step plan.', {w: 270, tone: 'red'}); g.say(on(s, 7), 494, 216, 'Adiprasito adds extra pieces, like **railway tracks** with bridges and tunnels, until a good order exists.', {w: 270, tone: 'gold'});
    g.say(on(s, 12), 494, 330, 'This part of the proof is long. Here you see only its plan.', {w: 270});
  }],
  /* 14 */ [25, 'A second road', (g, s) => {
    g.say(on(s, .3), 320, 26, '**Papadakis and Petrotou** (2020) count with $1+1=0$.', {tone: 'bare', size: 20.5, w: 620});
    g.say(on(s, 3.6), 320, 84, 'With letters as coordinates, and in the middle layer:\nif $u\\neq 0$, then $u\\cdot u\\neq 0$.', {w: 560, tone: 'blue', size: 20}); g.say(on(s, 8), 320, 140, 'Watch how fast the climb follows.', {tone: 'bare', w: 500, size: 18.5});
    [['Suppose $u\\neq0$ gets lost: $\\ \\ell\\cdot u=0$', '', 9.6], ['Go up to the two poles. There $x_N\\cdot u\\neq0$', '', 12.2], ['$(x_Nu)(x_Nu)=x_N\\cdot x_N\\cdot u\\cdot u=-\\ell\\cdot x_N\\cdot u\\cdot u=0$', 'green', 15], ['But the square can’t be 0. **So nothing gets lost.**', 'gold', 19]].forEach(([t, tone, a], i) => { const y = 190 + i * 54; g.fade(on(s, a), () => { g.disc(48, y, 16, C.mint, C.teal, 2.4); g.text(48, y, i + 1, 18); }); g.say(on(s, a), 340, y, t, {w: 540, tone, size: 19}); });
    g.say(on(s, 21.6), 320, 404, 'The result carries over from $1+1=0$ to ordinary numbers.', {tone: 'bare', size: 17, w: 610});
  }],
  /* 15 */ [20, 'What it means', (g, s) => {
    const w = 15 * Math.sin(s * 1.7) * on(s, 1, undefined, 1), A = [[42 + w, 118], [142 + w, 118], [142, 218], [42, 218]]; g.line([...A, A[0]], C.rust, 6); A.forEach(p => g.disc(...p, 9, C.gold, C.brown, 2.6)); g.say(on(s, 1), 96, 262, 'Four rods wobble.', {tone: 'bare', size: 17.5, w: 180});
    const P = P3.map(p => project(p, s * .3)), at = i => [292 + P[i][0] * 84, 172 + P[i][1] * 84]; g.fade(on(s, 3.4), () => { EDGES.forEach(([i, j]) => g.line([at(i), at(j)], C.teal, 5)); span(6).forEach(i => g.disc(...at(i), 8, C.mint, C.teal, 2.6)); }); g.say(on(s, 3.4), 292, 290, 'A closed frame of triangles is **stiff**.', {tone: 'bare', size: 17.5, w: 200});
    g.say(on(s, .3), 320, 28, 'For ordinary spheres, the climb has a meaning you can build.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 6), 516, 116, 'A mix that gets lost would be a hidden balance of pushes and pulls in the rods.', {w: 224}); g.say(on(s, 10), 516, 230, 'For points in general position there is none. So the frame can’t bend.', {w: 224, tone: 'green'});
    g.say(on(s, 14), 320, 356, 'Engineers trust triangles in the same way when they build bridges, towers and domes.', {w: 520, size: 19.5, tone: 'gold'});
  }],
  /* 16 */ [22, 'What it means', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, '**2018, Adiprasito:** a preprint. arXiv lists no journal version.', '', '!'], [5, '**2020 and 2021:** the second road, by Papadakis and Petrotou, then together with Adiprasito, on arXiv.', '', '!'], [9.4, '**2023, Karu and Xiao:** their own proof on the second road was published in the journal Algebraic Combinatorics.', 'green', ''], [14, '**Still open:** a recipe for good coordinates. So far the proofs say “choose at random”.', 'gold', '?']].forEach(([a, t, tone, m], i) => { const y = 96 + i * 74; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 352, y, t, {w: 540, size: 18.5, tone}); });
    g.say(on(s, 18), 320, 392, 'Every wrapped ball obeys McMullen’s rules.', {w: 600, size: 20, tone: 'green'});
  }]
]};
});
