longFilms.add('stanley-01-problem', K => {
const {span, sum, C, go, mix, on, spot, card, chip, bars, years, project, solid, OCTAHEDRON, tower, drawTower, HUES, minus} = K;
const F = 1.618034, near = (a, b, d) => Math.abs(Math.hypot(...a.map((v, i) => v - b[i])) - d) < .01, triples = (P, d) => { const out = []; P.forEach((a, i) => P.forEach((b, j) => P.forEach((c, k) => { if (i < j && j < k && near(a, b, d) && near(b, c, d) && near(a, c, d)) out.push([i, j, k]); }))); return out; };
const TP = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], TETRA = {points: TP.map(p => p.map(v => v * .72)), faces: [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]};
const IP = [-1, 1].flatMap(a => [-1, 1].flatMap(b => [[0, a, b * F], [a, b * F, 0], [b * F, 0, a]])), ICOSA = {points: IP.map(p => p.map(v => v / 1.9)), faces: triples(IP, 2)};
const count = S => { const e = new Set(S.faces.flatMap(f => f.map((v, i) => [v, f[(i + 1) % 3]].sort((a, b) => a - b).join()))); return [S.points.length, e.size, S.faces.length]; };
const LISTS = {tetra: count(TETRA), octa: count(OCTAHEDRON), icosa: count(ICOSA), simplex: [5, 10, 10, 5], cross: [8, 24, 32, 16], bruckner: [8, 28, 40, 20]};
const BRUCKNER = '1234 1237 1267 1347 1567 2345 2367 3467 3456 4567 2358 2368 3568 1268 1568 1248 2458 1478 1578 4578'.split(' ');
const h = f => tower(f).at(-1), H = Object.fromEntries(Object.entries(LISTS).map(([k, f]) => [k, h(f)])), gsteps = v => span(Math.floor((v.length - 1) / 2) + 1).map(i => i ? v[i] - v[i - 1] : 1);
const EXPAND = [[1, -3, 3, -1], [null, 6, -12, 6], [null, null, 12, -12], [null, null, null, 8]], YEARS = ['1905', '1927', '1971', '1980', '1999', '2018'];
const edgesOf = S => [...new Set(S.faces.flatMap(f => f.map((v, i) => [v, f[(i + 1) % 3]].sort((a, b) => a - b).join())))].map(e => e.split(',').map(Number));
// A hill of blocks for a list of numbers.
const hill = (g, list, x, y, step, z, {k = () => 1, look = () => HUES[0], label = 1, size = 21} = {}) => list.forEach((v, i) => g.fade(k(i), () => { span(v).forEach(j => g.box(x + i * step - step * .4, y - (j + 1) * z, step * .8, z - 1.5, ...look(i, j), 3)); if (label) g.text(x + i * step, y + 17, v, size); }));
const DENT = (cx, cy, r, k) => span(9).map(i => { const a = i * 2 * Math.PI / 9 + .3, q = i % 4 === 1 ? r * mix(1, .45, k) : r; return [cx + q * Math.cos(a), cy + q * Math.sin(a)]; });
return {name: 'Counting the faces of a sphere: the problem', poster: 152, logic: {LISTS, H, G: Object.fromEntries(Object.entries(H).map(([k, v]) => [k, gsteps(v)])), BRUCKNER, EXPAND, TETRA, ICOSA, OCTAHEDRON, SPHERES: [39, 37, 2]}, scenes: [
  /* 1 */ [16, 'Wrapping a ball', (g, s) => {
    const turn = s * .35, P = OCTAHEDRON.points.map(p => project(p, turn)), at = i => [175 + P[i][0] * 128, 232 + P[i][1] * 128];
    solid(g, OCTAHEDRON, 175, 232, 128, turn, {dots: 0, ...(s > 8.4 && s < 11.2 ? {fill: C.gold, edge: C.brown} : {})});
    if (s > 5.6 && s < 8.4) g.fade(on(s, 5.6, 8), () => edgesOf(OCTAHEDRON).forEach(([a, b]) => g.line([at(a), at(b)], C.rust, 5)));
    P.forEach((p, i) => g.disc(...at(i), 8, s > 2.8 && s < 5.6 ? C.gold : C.teal, s > 2.8 && s < 5.6 ? C.brown : C.teal, 2.5));
    g.say(on(s, .3), 320, 40, 'Wrap a ball in triangles, edge to edge.', {tone: 'big', size: 23, w: 560});
    [['6 corners', 2.8], ['12 edges', 5.6], ['8 triangles', 8.4]].forEach(([t, a], i) => g.say(on(s, a), 490, 120 + i * 58, '**' + t + '**', {size: 23, tone: s > a && s < a + 2.8 ? 'gold' : ''}));
    g.say(on(s, 11.4), 490, 324, 'We call it a **triangulated sphere**. Every edge belongs to exactly two triangles.', {w: 250, tone: 'blue'});
  }],
  /* 2 */ [20, 'Wrapping a ball', (g, s) => {
    g.say(on(s, .3), 320, 26, 'There are many ways to do it. Count each one.', {tone: 'bare', size: 21, w: 560});
    [[TETRA, 'tetra', 70], [OCTAHEDRON, 'octa', 74], [ICOSA, 'icosa', 76]].forEach(([S, key, u], i) => { const x = 116 + i * 204, a = .8 + i * 1.6; g.fade(on(s, a), () => solid(g, S, x, 130, u, s * .4 + i, {dots: 5})); const [v, e, t] = LISTS[key]; [[v, 'corners'], [e, 'edges'], [t, 'triangles']].forEach(([n, w], j) => g.fade(on(s, a + .5 + j * .25), () => { g.text(x - 10, 226 + j * 25, n, 20, s > 11.6 && j === 0 ? C.rust : C.deep, 'right', 700); g.text(x - 2, 226 + j * 25, w, 18, C.soft, 'left', 500); })); });
    g.say(on(s, 7), 320, 322, 'With $n$ corners you always get $3n-6$ edges and $2n-4$ triangles.', {w: 634, size: 18.5, tone: 'green'});
    g.say(on(s, 11.6), 320, 366, 'Test it with $n=12$: $\\ 3\\cdot 12-6=30\\ $ and $\\ 2\\cdot 12-4=20$.', {w: 560, tone: 'bare'});
    g.say(on(s, 15), 320, 404, 'So **one number decides the rest**. In higher dimensions it doesn’t.', {w: 600, tone: 'bare', size: 19});
  }],
  /* 3 */ [24, 'Higher dimensions', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Spheres exist in every dimension. We glue simple pieces.', {tone: 'bare', size: 21, w: 590});
    const ring = span(6).map(i => spot(105, 136, 58, i, 6)); g.fade(on(s, 1.6), () => { g.line([...ring, ring[0]], C.teal, 5); ring.forEach(p => g.disc(...p, 7, C.mint, C.teal, 2.5)); }); g.say(on(s, 2), 105, 238, '**Edges** make a circle.', {w: 180, tone: 'bare'});
    g.fade(on(s, 4.6), () => solid(g, OCTAHEDRON, 315, 136, 66, s * .4)); g.say(on(s, 5), 315, 238, '**Triangles** make a ball’s skin.', {w: 180, tone: 'bare'});
    // The skin of the simplest shape in four dimensions: five tetrahedra on five corners. Four of them meet inside, the fifth is the outside.
    const P = [...TP.map(p => p.map(v => v * .8)), [0, 0, 0]].map(p => project(p, .5 + s * .3, .35)), at = i => [530 + P[i][0] * 66, 134 + P[i][1] * 66], now = s > 11.4 ? Math.floor((s - 11.4) / .9) % 5 : -1;
    g.fade(on(s, 7.6), () => { if (now >= 0) { const q = span(5).filter(i => i !== now); q.forEach(o => { const t = q.filter(i => i !== o); g.fade(.3, () => g.area(t.map(at), HUES[now][1])); }); } span(5).forEach(i => span(i).forEach(j => g.line([at(i), at(j)], C.teal, i === 4 ? 3 : 4.5))); span(5).forEach(i => g.disc(...at(i), 7, C.mint, C.teal, 2.5)); });
    g.say(on(s, 8), 530, 238, '**Tetrahedra** make the next one.', {w: 180, tone: 'bare'});
    g.say(on(s, 11.4), 478, 310, 'Five tetrahedra: four meet inside, and the fifth is the big one around them.', {w: 290, tone: 'gold'});
    g.say(on(s, 15.6), 160, 310, 'Now every **triangle** joins exactly two tetrahedra.', {w: 260});
    g.say(on(s, 18.6), 320, 388, 'A sphere $\\Delta$ of dimension $d-1$ is glued from pieces with $d$ corners each.', {w: 610, tone: 'blue', size: 18.5});
  }],
  /* 4 */ [19, 'Higher dimensions', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Let $f_i$ be the number of faces of dimension $i$.', {tone: 'bare', size: 21, w: 560});
    const P = [...TP.map(p => p.map(v => v * .8)), [0, 0, 0]].map(p => project(p, .5 + s * .3, .35)), at = i => [165 + P[i][0] * 108, 200 + P[i][1] * 108], hot = s < 2.4 ? -1 : Math.min(3, Math.floor((s - 2.4) / 1.9)), E = span(5).flatMap(i => span(i).map(j => [i, j]));
    if (hot >= 2 && s < 10.4) { const T = E.flatMap(([i, j]) => span(j).map(k => [i, j, k])), t = T[Math.floor(s * 3) % T.length]; g.fade(.55, () => g.area(t.map(at), C.gold)); if (hot === 3) { const q = span(5).filter(i => i !== Math.floor(s * 2) % 5); q.forEach(o => g.fade(.25, () => g.area(q.filter(i => i !== o).map(at), C.rust))); } }
    E.forEach(([i, j]) => g.line([at(i), at(j)], hot === 1 ? C.rust : C.teal, hot === 1 ? 5 : 3.5)); span(5).forEach(i => g.disc(...at(i), 9, hot === 0 ? C.gold : C.mint, hot === 0 ? C.brown : C.teal, 2.6));
    [['f_0=5', 'corners'], ['f_1=10', 'edges'], ['f_2=10', 'triangles'], ['f_3=5', 'tetrahedra']].forEach(([m, w], i) => g.say(on(s, 2.4 + i * 1.9), 470, 100 + i * 48, '$' + m + '$ ' + w, {size: 20, tone: hot === i && s < 10.4 ? 'gold' : ''}));
    g.say(on(s, 10.4), 470, 296, '$f_{-1}=1$ counts the empty face', {tone: 'blue', w: 300});
    g.say(on(s, 13), 320, 372, '**The question:** which lists $(f_0,f_1,\\dots,f_{d-1})$ belong to a sphere?', {w: 560, size: 21, tone: 'gold'});
  }],
  /* 5 */ [26, 'A subtraction trick', (g, s) => {
    const T = tower(LISTS.octa), when = (i, j) => i < 4 && (j === 0 || j === i) ? 1 + (j ? .5 + i * .35 : 0) : 6 + [0, 0, 0, 2.6, 7.4][i] + (i === 2 ? 0 : (j || 0) * [0, 0, 0, 1.3, 1.1][i]);
    drawTower(g, LISTS.octa, 190, 82, {dx: 74, dy: 68, size: 24, k: (i, j) => go(s, when(i, j), when(i, j) + .4)});
    g.say(on(s, .3), 320, 32, 'The lists look wild. One trick makes them tidy.', {tone: 'bare', size: 21, w: 560});
    g.say(on(s, 1.4, 17.8), 505, 94, 'Put 1s down the left side, and $f_0,f_1,f_2$ down the right side.', {w: 236});
    g.say(on(s, 4.8, 17.8), 505, 188, 'Each number inside is the one **up right minus the one up left**.', {w: 236, tone: 'gold'});
    g.halo(on(s, 6, 8.2), 190, 82 + 136, 25, s); g.say(on(s, 6, 8.4), 505, 276, '$6-1=5$', {size: 24, tone: 'green'});
    g.say(on(s, 8.8, 13), 505, 276, '$5-1=4$ and $12-5=7$', {size: 21, tone: 'green', w: 260});
    g.say(on(s, 13.6, 18), 505, 288, '$4-1=3$\n$7-4=3$\n$8-7=1$', {size: 19, tone: 'green', w: 200});
    g.glow(on(s, 18.4), 14, 326, 280, 56, s); g.say(on(s, 18.4), 505, 170, 'The bottom row is called the **h-vector**:\n$(h_0,h_1,h_2,h_3)$\n$=(1,3,3,1)$', {w: 250, tone: 'blue'});
    g.say(on(s, 22), 505, 296, 'Same facts as $6, 12, 8$, but tidier.', {w: 236, tone: 'gold'});
  }],
  /* 6 */ [24, 'A subtraction trick', (g, s) => {
    g.say(on(s, .3), 320, 26, 'Mathematicians write the same trick with powers of $x-1$.', {tone: 'bare', size: 20.5, w: 590});
    g.say(on(s, 2.2), 320, 90, '$\\displaystyle\\sum_{i=0}^{d}f_{i-1}(x-1)^{d-i}=\\sum_{i=0}^{d}h_i\\,x^{d-i}$', {size: 21, tone: 'green', w: 480});
    const X = [300, 390, 480, 570], LAB = ['$1\\,(x-1)^3$', '$6\\,(x-1)^2$', '$12\\,(x-1)$', '$8$'];
    ['x³', 'x²', 'x', '1'].forEach((t, j) => g.fade(on(s, 5), () => g.text(X[j], 152, t, 20, C.soft)));
    EXPAND.forEach((r, i) => { const a = 5.4 + i * 2, y = 186 + i * 38; g.say(on(s, a), 150, y, LAB[i], {tone: 'bare', size: 20}); r.forEach((v, j) => v !== null && g.fade(on(s, a + .5 + j * .15), () => g.text(X[j], y, (v > 0 && i + j ? '+' : '') + minus(v), 21, v < 0 ? C.red : C.deep))); });
    g.fade(on(s, 14), () => g.line([[90, 322], [610, 322]], C.line, 2.5)); [0, 1, 2, 3].forEach(j => { g.glow(on(s, 14.4 + j * 1.2, 15.4 + j * 1.2, .3), X[j] - 26, 168, 52, 146, s); g.fade(on(s, 14.6 + j * 1.2), () => card(g, X[j], 350, 42, H.octa[j], C.gold, C.brown, C.ink, 24)); });
    g.say(on(s, 14), 150, 350, 'Add each column.', {tone: 'bare', size: 19});
    g.say(on(s, 20), 320, 404, 'So $(x-1)^3+6(x-1)^2+12(x-1)+8=x^3+3x^2+3x+1$.', {w: 600, size: 18.5, tone: 'bare'});
  }],
  /* 7 */ [20, 'The mirror and the hill', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Look at the tidy lists of three spheres.', {tone: 'bare', size: 21, w: 560});
    [[H.octa, 'octa', 110, 46, 15], [H.icosa, 'icosa', 318, 46, 15], [H.cross, 'cross', 528, 40, 15]].forEach(([v, key, cx, st, z], q) => { const a = .9 + q * 1.5; hill(g, v, cx - (v.length - 1) / 2 * st, 232, st, z, {k: i => on(s, a + i * .15), look: i => HUES[Math.min(i, v.length - 1 - i)]}); g.say(on(s, a), cx, 276, '$f=(' + LISTS[key].join(',') + ')$', {tone: 'bare', size: 17, w: 210}); const k = go(s, 7 + q * .3, 7.8 + q * .3); g.grow([[cx, 78], [cx, 236]], k, C.rust, 3); });
    g.say(on(s, 7), 320, 312, 'Each one reads the same backwards: $\\ h_i=h_{d-i}$', {size: 21, tone: 'green', w: 520});
    g.say(on(s, 11), 320, 380, 'Max **Dehn** (1905) found these mirror rules in small dimensions, and Duncan **Sommerville** (1927) in all. They hold for **every** triangulated sphere.', {w: 590, size: 18});
  }],
  /* 8 */ [20, 'The mirror and the hill', (g, s) => {
    const v = H.cross, x = 66, st = 66, y = 290, z = 30; hill(g, v, x, y, st, z, {k: i => on(s, .3 + i * .2), look: (i, j) => i && i < 3 && j >= v[i - 1] && s > 6 + i * 1.6 ? HUES[1] : HUES[0]});
    g.say(on(s, .3), 200, 40, 'It looks like a hill.', {tone: 'big', size: 23}); g.hop([44, 250], [x + 2 * st - 10, 92], 24, go(s, 3, 4.4), C.rust, 4);
    g.say(on(s, 3), 508, 78, 'It **climbs to the middle**, then the mirror takes it down again.', {w: 236});
    g.say(on(s, 6.6), 508, 186, 'We only need the steps up:\n$g_0=1,\\quad g_i=h_i-h_{i-1}$', {w: 250, tone: 'blue'});
    g.say(on(s, 10), 502, 278, '$g_1=4-1=3,\\ g_2=6-4=2$\n$g=(1,3,2)$', {w: 276, tone: 'green', size: 16.5});
    g.say(on(s, 13.4), 320, 368, '**First question:** is every step 0 or more?\n$h_0\\le h_1\\le\\cdots\\le h_{\\lfloor d/2\\rfloor}$', {w: 520, size: 21, tone: 'gold'});
    g.say(on(s, 16.4), 320, 416, '$\\lfloor d/2\\rfloor$ is half of $d$, rounded down', {tone: 'bare', size: 17, w: 400});
  }],
  /* 9 */ [22, 'How steep can it be?', (g, s) => {
    const L = ['x', 'y', 'z'], TWO = L.flatMap((p, i) => L.slice(i).map(q => p === q ? p + '²' : p + q));
    g.say(on(s, .3), 320, 34, 'There is a speed limit too. It comes from multiplying letters.', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 2), 92, 98, 'first step $g_1=3$', {tone: 'bare', size: 18}); L.forEach((t, i) => g.fade(on(s, 3 + i * .4), () => card(g, 206 + i * 62, 98, 50, t, C.sky, C.blue, C.ink, 27)));
    g.say(on(s, 3), 510, 98, 'Take 3 letters.', {tone: 'blue', w: 210});
    TWO.forEach((t, i) => g.fade(on(s, 6 + i * .6), () => card(g, 48 + i * 62, 186, 52, t, C.mint, C.teal, C.ink, 25))); g.say(on(s, 6), 510, 186, 'Multiply two of them. There are 6 products.', {w: 210});
    g.say(on(s, 11), 200, 254, 'So the second step is at most 6: $\\ g_2\\le 6$', {w: 360, tone: 'green', size: 20});
    g.fade(on(s, 13.6), () => hill(g, H.bruckner, 440, 402, 38, 11, {look: (i, j) => i === 2 && j >= 4 ? HUES[1] : HUES[0], label: 0})); g.say(on(s, 13.6), 200, 326, 'If the hill starts $1, 4$, its middle is at most $4+6=10$.', {w: 330, to: [470, 326], bend: -10});
    g.say(on(s, 17.6), 200, 394, 'Some spheres reach the limit: $(1,4,10,4,1)$.', {w: 340, tone: 'gold'});
  }],
  /* 10 */ [24, 'How steep can it be?', (g, s) => {
    const at = {'1': [60, 296], x: [130, 296], y: [130, 238], z: [130, 180], 'x²': [200, 296], xy: [200, 238]}, col = {'1': 0, x: 1, y: 1, z: 1, 'x²': 2, xy: 2}, DIV = [['x', '1'], ['y', '1'], ['z', '1'], ['x²', 'x'], ['xy', 'x'], ['xy', 'y']];
    g.say(on(s, .3), 320, 34, 'The full limit: the steps must count a **tidy set of products**.', {tone: 'bare', size: 20.5, w: 600});
    g.fade(on(s, 6.6), () => DIV.forEach(([a, b]) => g.line([at[a], at[b]], C.rust, 3.5))); Object.entries(at).forEach(([t, p], i) => g.fade(on(s, 1.4 + i * .5), () => card(g, ...p, 48, t, ...HUES[[2, 0, 1][col[t]]], C.ink, 25)));
    g.say(on(s, 6.6), 440, 116, '**Tidy** means: with each product, everything that divides it is there too.', {w: 330, tone: 'blue'});
    g.say(on(s, 10), 440, 196, '$xy$ brings $x$ and $y$ along.', {w: 280, to: [228, 236]});
    [1, 3, 2].forEach((v, i) => g.fade(on(s, 13 + i * .5), () => g.text(60 + i * 70, 344, v, 28, C.deep))); g.say(on(s, 13), 440, 262, 'Count by length: no letter, one letter, two letters.', {w: 300});
    g.say(on(s, 15.8), 440, 336, '$(1,3,2)$ is an **M-vector**.', {w: 300, tone: 'green', size: 21, to: [226, 342]});
    g.say(on(s, 18.8), 320, 394, 'But $(1,1,2)$ is not: one letter $x$ gives only one product of length two, $x^2$.', {w: 590, tone: 'red', size: 18});
  }],
  /* 11 */ [22, 'How steep can it be?', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Francis **Macaulay** turned this limit into a formula.', {tone: 'bare', size: 21, w: 560});
    g.say(on(s, 2), 320, 84, 'Example: the step $g_2$ is $4$. How big can $g_3$ be?', {tone: 'bare', size: 20, w: 560});
    g.say(on(s, 4.4), 180, 156, '$\\displaystyle 4=\\binom{3}{2}+\\binom{1}{1}$', {size: 24, tone: 'blue'}); g.say(on(s, 4.4), 490, 156, 'Write $4$ with choosing numbers, the biggest one first.', {w: 260});
    g.say(on(s, 7.4), 490, 230, '$\\binom{3}{2}=3$ counts the ways to choose 2 things out of 3', {w: 270, tone: 'bare', size: 17.5});
    const k = go(s, 10.4, 11.4); k > 0 && g.arrow([180, 198], [180, mix(200, 246, k)], C.rust, 4); g.say(k, 256, 220, '$+1$ everywhere', {tone: 'bare', size: 17.5});
    g.say(on(s, 11), 180, 292, '$\\displaystyle \\binom{4}{3}+\\binom{2}{2}=5$', {size: 24, tone: 'green'}); g.say(on(s, 13), 490, 298, 'So after a step of $4$ comes a step of at most $5$.', {w: 260, tone: 'gold'});
    g.say(on(s, 16), 320, 378, 'In symbols: $\\ g_{i+1}\\le g_i^{\\langle i\\rangle}$, where $g_i^{\\langle i\\rangle}$ means: write $g_i$ like this, then add 1 everywhere.', {w: 560, size: 19});
  }],
  /* 12 */ [22, 'McMullen’s guess', (g, s) => {
    years(g, on(s, .2), YEARS, s < 9 ? 2 : 3);
    g.say(on(s, .3), 320, 42, 'In 1971 **Peter McMullen** guessed the whole answer for shapes that bulge out everywhere, called **polytopes**.', {w: 580, size: 20, tone: 'bare'});
    solid(g, ICOSA, 96, 176, 72, s * .35, {dots: 5});
    g.say(on(s, 4), 408, 150, 'A list belongs to a polytope exactly when\n**1.** $h_i=h_{d-i}$\n**2.** $(g_0,g_1,\\dots,g_{\\lfloor d/2\\rfloor})$ is an M-vector.', {w: 420, size: 19.5, tone: 'gold'});
    g.say(on(s, 9.4), 170, 306, '**Billera and Lee** built a polytope for every such list.', {w: 296, tone: 'green'}); g.say(on(s, 13), 470, 306, '**Richard Stanley** proved that no other list can occur.', {w: 296, tone: 'green'});
    g.say(on(s, 16.6), 320, 360, 'Since then it has been called the **g-theorem**.', {w: 540, tone: 'bare', size: 19});
  }],
  /* 13 */ [24, 'McMullen’s guess', (g, s) => {
    const k = 1 - go(s, 3.4, 5.4); g.say(on(s, .3), 320, 34, 'But must a wrapped ball bulge? It may have dents.', {tone: 'bare', size: 21, w: 560});
    const D = DENT(120, 156, 78, k); g.area(D, C.mint, C.teal, 4); D.forEach(p => g.disc(...p, 6, C.paper, C.teal, 2.4)); g.say(on(s, 1.4), 120, 256, 'a flat picture of the idea', {tone: 'bare', size: 16.5, w: 230});
    g.say(on(s, 3), 430, 110, 'An ordinary wrapped ball can always be pushed out into a polytope. This is Steinitz’s theorem.', {w: 360});
    g.say(on(s, 7.6), 430, 190, 'One dimension higher, this **fails**.', {w: 340, tone: 'red', size: 20});
    span(39).forEach(i => g.fade(on(s, 10 + i * .04), () => { const bad = i >= 37, x = 48 + i % 13 * 25, y = 284 + Math.floor(i / 13) * 25; g.disc(x, y, 9, s > 13 && bad ? C.blush : C.mint, s > 13 && bad ? C.red : C.teal, 2.4); }));
    g.halo(on(s, 13), 48 + 11 * 25, 334, 11, s, C.red); g.halo(on(s, 13), 48 + 12 * 25, 334, 11, s, C.red);
    g.say(on(s, 10), 510, 266, 'With 8 corners there are **39** such spheres.', {w: 220}); g.say(on(s, 13), 510, 330, 'Two of them can never be a polytope.', {w: 236, tone: 'red', to: [362, 334]});
    g.say(on(s, 17), 320, 395, 'One of the two has $f=(8,28,40,20)$ and $h=(1,4,10,4,1)$. **It still obeys the rules!**', {w: 600, size: 17.5, tone: 'gold'});
  }],
  /* 14 */ [18, 'McMullen’s guess', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Why doesn’t Stanley’s proof work for those spheres?', {tone: 'bare', size: 21, w: 580});
    const X = [86, 242, 398, 554], W = ['bulging shape', 'flat sides', 'a curved space', 'the hill'], broken = s > 9.4;
    [118, 254].forEach((y, r) => { const from = r ? 8.2 : 1.6; W.forEach((t, i) => { const lost = r && i; g.fade(on(s, from + i * (r ? .4 : 1.3)) * (lost ? .45 : 1), () => { g.box(X[i] - 62, y - 30, 124, 60, r ? lost ? C.paper : C.blush : C.mint, r ? lost ? C.line : C.red : C.teal, 10, 2.4); g.text(X[i], y, r && !i ? 'dented sphere' : r ? '?' : t, r && i ? 28 : 15.5, C.ink); }); if (i) g.fade(on(s, from + i * (r ? .4 : 1.3)), () => g.arrow([X[i] - 92, y], [X[i] - 65, y], r ? C.line : C.rust, 4)); }); });
    if (broken) g.fade(on(s, 9.4), () => g.cross(164, 254, 15, C.red, 6));
    g.say(on(s, 6.4), 320, 180, 'He used the flat sides to build a space whose geometry forces the hill.', {w: 580, tone: 'bare', size: 18});
    g.say(on(s, 11), 320, 336, 'No flat sides, so no curved space, so no proof.', {w: 520, tone: 'red', size: 20}); g.say(on(s, 14), 320, 396, 'And among big spheres in higher dimensions, most can’t bulge.', {w: 560, tone: 'bare', size: 19});
  }],
  /* 15 */ [22, 'The question', (g, s) => {
    years(g, on(s, .2), YEARS, 4);
    g.say(on(s, .3), 320, 48, 'McMullen himself warned in 1971 that spheres might be different. In 1999 **Richard Stanley** made it Problem 1 of his list.', {w: 590, size: 19, tone: 'bare'});
    g.say(on(s, 5), 320, 122, 'Let $\\Delta$ be a triangulated sphere of dimension $d-1$.', {w: 560, size: 20, tone: 'blue'});
    g.say(on(s, 8), 320, 184, 'Is $\\ h_0\\le h_1\\le\\cdots\\le h_{\\lfloor d/2\\rfloor}\\ $ true?', {w: 560, size: 23, tone: 'gold'});
    g.say(on(s, 11), 320, 250, 'Is $\\ (g_0,g_1,\\dots,g_{\\lfloor d/2\\rfloor})\\ $ an M-vector?', {w: 560, size: 23, tone: 'gold'});
    g.say(on(s, 14.4), 320, 330, 'He asked it for all **Gorenstein\\*** shapes. Around each face, they have the same kinds of holes as a sphere. Real spheres are examples.'.replace('\\*', '*'), {w: 580, size: 18.5});
  }],
  /* 16 */ [16, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 38, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    hill(g, H.bruckner, 62, 268, 52, 18, {k: i => on(s, .6 + i * .25), look: (i, j) => i && i < 3 && j >= H.bruckner[i - 1] ? HUES[1] : HUES[0]});
    g.say(on(s, 2.4), 480, 102, 'Mirror: **known** for every sphere.', {w: 290, tone: 'green'}); g.say(on(s, 4.8), 480, 172, 'Climbs to the middle: **?**', {w: 290, tone: 'gold'}); g.say(on(s, 7), 480, 242, 'Not too steep: **?**', {w: 290, tone: 'gold'});
    g.say(on(s, 10), 320, 358, 'Karim Adiprasito answered **yes** to both, in a preprint of December 2018. **The next film shows how.**', {w: 500, size: 20, tone: 'green'});
  }]
]};
});
