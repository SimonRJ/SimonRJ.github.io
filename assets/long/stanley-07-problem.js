longFilms.add('stanley-07-problem', K => {
const {span, sum, C, go, mix, on, card, chip, years, project, solid, CUBE, HUES, minus, ring} = K;
/* ---- the cube as a net: corners on level 1, edges on level 2, squares on level 3; everything is counted from it ---- */
const EDGES = [...new Set(CUBE.faces.flatMap(f => f.map((v, i) => [v, f[(i + 1) % 4]].sort((a, b) => a - b).join())))].map(e => e.split(',').map(Number)), LEVEL = [CUBE.points.map((_, i) => [i]), EDGES, CUBE.faces], inside = (a, b) => a.every(v => b.includes(v));
const SETS = [[], [1], [2], [3], [1, 2], [1, 3], [2, 3], [1, 2, 3]], stairs = S => S.length ? S.reduce((L, k) => L === 0 ? LEVEL[k - 1].map(f => [f]) : L.flatMap(w => LEVEL[k - 1].filter(f => inside(w.at(-1), f)).map(f => [...w, f])), 0).length : 1;
const F = SETS.map(stairs), tidy = (sets, f) => sets.map(T => sum(sets.map((S, i) => S.every(x => T.includes(x)) ? (-1) ** (T.length - S.length) * f[i] : 0))), H = tidy(SETS, F);
const FLAT = [[], [1], [2], [1, 2]], gonF = n => [1, n, n, 2 * n], gonH = n => tidy(FLAT, gonF(n)), gonD = n => gonH(n)[1] - 1, CD = {ccc: 1, dc: H[1] - 1, cd: H[3] - 1}, FOUR = {cccc: 1, dcc: 14, cdc: 16, ccd: 6, dd: 20};
// A round trip along the edges that visits every corner once, and the edges it leaves out.
const TRIP = [0, 1, 3, 7, 5, 4, 6, 2], ONTRIP = EDGES.filter(([a, b]) => span(8).some(i => [TRIP[i], TRIP[(i + 1) % 8]].sort((x, y) => x - y).join() === [a, b].join())), LEFT = EDGES.filter(e => !ONTRIP.includes(e));
const words = n => n < 0 ? [] : n ? [...words(n - 1).map(w => w + 'c'), ...words(n - 2).map(w => w + 'd')] : [''], WORDS = [1, 2, 3, 4, 5].map(n => words(n).length);
const YEARS = ['mid 1980s', '1991', '1994', '1999', '2004'];
const at = (cx, cy, u, turn) => i => { const p = project(CUBE.points[i], turn); return [cx + p[0] * u, cy + p[1] * u]; };
const gon = (g, n, x, y, R, f = C.mint, e = C.teal, dots = 6) => { const P = ring(x, y, R, n, n % 2 ? 0 : .5); g.area(P, f, e, 4.5); if (dots) P.forEach(p => g.disc(...p, dots, C.paper, e, 2.5)); return P; };
const name = S => S.length ? '{' + S.join(',') + '}' : '∅';
return {name: 'Two letters for a solid: the problem', poster: 158, logic: {CUBE, EDGES, SETS, F, H, FLAT, gonF, gonH, gonD, CD, FOUR, TRIP, LEFT, WORDS}, scenes: [
  /* 1 */ [19, 'Staircases on a solid', (g, s) => {
    const turn = .5, u = 88, A = at(160, 220, u, turn), i = Math.floor(Math.max(0, s - 9) / 1.6) % 5, W = [[1, [1, 3], [0, 1, 3, 2]], [3, [3, 7], [1, 3, 7, 5]], [7, [5, 7], [4, 5, 7, 6]], [5, [1, 5], [0, 1, 5, 4]], [1, [1, 5], [1, 3, 7, 5]]][s < 9 ? 1 : i], t = s < 9 ? s : 9;
    solid(g, CUBE, 160, 220, u, turn, {dots: 6}); if (t > 5.6) g.fade(go(s, 5.6, 6.2) * .75, () => g.area(W[2].map(A), C.sky, C.blue, 5)); if (t > 3.6) g.fade(go(s, 3.6, 4.2), () => g.line(W[1].map(A), C.rust, 9)); if (t > 1.6) g.fade(go(s, 1.6, 2.2), () => g.disc(...A(W[0]), 12, C.gold, C.brown, 3.4));
    g.say(on(s, .3), 320, 34, 'Let’s climb on a cube.', {tone: 'big', size: 22, w: 500});
    g.say(on(s, 1.6), 490, 100, 'Start on a **corner**.', {w: 260, tone: 'gold'}); g.say(on(s, 3.6), 490, 156, 'Go to an **edge** at this corner.', {w: 290}); g.say(on(s, 5.6), 490, 212, 'Go to a **square** at this edge.', {w: 290, tone: 'blue'});
    g.say(on(s, 9), 490, 290, 'This is a **staircase**. There are many! Each step lies inside the next one.', {w: 276, tone: 'green'}); g.say(on(s, 14), 490, 380, 'You may also skip a level.', {w: 276, size: 18});
  }],
  /* 2 */ [24, 'Staircases on a solid', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Let’s count them all. The levels: 1 corners, 2 edges, 3 squares.', {tone: 'bare', size: 20, w: 620});
    const why = ['no step at all', '8 corners', '12 edges', '6 squares', '12 edges, 2 corners each', '6 squares, 4 corners each', '6 squares, 4 edges each', '24 pairs, then 2 squares']; why[7] = '6 squares, 4 edges, 2 corners';
    SETS.forEach((S, i) => { const a = 1.8 + i * 1.7, y = 84 + i * 35; g.fade(on(s, a), () => { g.box(36, y - 15, 62, 30, ...HUES[2], 7, 2); g.text(67, y, name(S), 18); g.text(116, y, why[i], 18, C.soft, 'left', 500); g.box(392, y - 16, 52, 32, C.gold, C.brown, 7, 2); g.text(418, y, F[i], 20); }); });
    g.say(on(s, 1.8), 542, 110, '$S$: the levels where you stop', {w: 180, tone: 'blue'}); g.say(on(s, 4), 542, 210, '$f_S$: how many staircases', {w: 180, tone: 'gold'});
    g.say(on(s, 17), 542, 316, 'In dimension $n$ there are $2^n$ numbers. That’s a lot!', {w: 184, tone: 'red'}); g.say(on(s, 19.4), 240, 394, 'And they are tied together: $8-12+6=2$.', {tone: 'bare', w: 460, size: 18.5});
  }],
  /* 3 */ [24, 'Tidy the numbers', (g, s) => {
    const X = i => 58 + i * 82; g.say(on(s, .3), 320, 32, 'First a small shape: a square with 4 corners and 4 sides.', {tone: 'bare', size: 20, w: 610});
    gonF(4).forEach((v, i) => g.fade(on(s, 1.2 + i * .5), () => { g.text(X(i), 84, name(FLAT[i]), 18, C.soft); card(g, X(i), 122, 50, v, C.mint, C.teal, C.ink, 25); }));
    ['1', '4 − 1', '4 − 1', '8 − 4 − 4 + 1'].forEach((t, i) => g.fade(on(s, 6 + i * 1.6), () => { g.arrow([X(i), 154], [X(i), 192], C.rust, 4); g.text(X(i) + (i > 2 ? 8 : 0), 210, t, 17, C.brown); card(g, X(i), 250, 50, gonH(4)[i], C.gold, C.brown, C.ink, 25); }));
    g.say(on(s, 1.4), 510, 100, 'Counted: $f_S$', {w: 240}); g.say(on(s, 5), 510, 182, 'Take away what is already counted in smaller sets.', {w: 240, tone: 'blue'}); g.say(on(s, 11.4), 510, 256, 'Tidied: $h_T$', {w: 240, tone: 'gold'});
    g.say(on(s, 14), 320, 346, '$\\displaystyle h_T=\\sum_{S\\subseteq T}(-1)^{|T|-|S|}\\,f_S$', {w: 420, size: 22, tone: 'green'}); g.say(on(s, 17), 320, 406, '$|T|$ is how many levels are in $T$. So the signs go $+,-,+,\\dots$', {w: 600, size: 18, tone: 'bare'});
  }],
  /* 4 */ [19, 'Tidy the numbers', (g, s) => {
    const X = i => 72 + i * 100, W = ['aa', 'ba', 'ab', 'bb']; g.say(on(s, .3), 320, 32, 'Now turn every set into a little word.', {tone: 'bare', size: 21, w: 600});
    gonH(4).forEach((v, i) => { card(g, X(i), 100, 54, v, C.gold, C.brown, C.ink, 27); g.fade(on(s, 1.6 + i * .8), () => { g.arrow([X(i), 134], [X(i), 168], C.rust, 4); g.text(X(i), 196, W[i], 36, C.blue); g.text(X(i), 232, ['no level', 'corners', 'sides', 'both'][i], 17, C.soft, 'center', 500); }); });
    g.say(on(s, 2), 520, 104, '1st letter: corners.\n2nd letter: sides.', {w: 220, tone: 'blue'}); g.say(on(s, 5.6), 520, 196, '$b$ means the level is used, $a$ means it isn’t.', {w: 220});
    g.say(on(s, 9.4), 320, 306, '$aa+3\\,ba+3\\,ab+bb$', {w: 420, size: 26, tone: 'gold'}); g.say(on(s, 12.4), 320, 372, 'The order of the letters matters: $ab$ is not the same as $ba$.', {w: 600, size: 19});
  }],
  /* 5 */ [22, 'Two new letters', (g, s) => {
    g.say(on(s, .3), 320, 34, 'Here comes a surprise. Make two new letters:', {tone: 'bare', size: 21, w: 600});
    g.say(on(s, 1.8), 200, 92, '$c=a+b$', {size: 25, tone: 'gold'}); g.say(on(s, 3.6), 440, 92, '$d=ab+ba$', {size: 25, tone: 'blue'});
    const row = (y, t, col, a, n) => { g.fade(on(s, a), () => g.text(112, y, n, 24, col, 'right')); t.forEach((w, i) => w && g.fade(on(s, a + .5 + i * .3), () => { g.box(136 + i * 108, y - 20, 92, 40, col === C.plum ? C.lilac : col === C.blue ? C.sky : C.gold, col, 9, 2.6); g.text(182 + i * 108, y, w, 23); })); };
    row(170, ['aa', 'ab', 'ba', 'bb'], C.plum, 6, 'c · c ='); row(226, [0, '2 ab', '2 ba', 0], C.blue, 9.6, '2 d ='); g.fade(on(s, 12.4), () => g.line([[40, 258], [572, 258]], C.line, 3)); row(292, ['aa', '3 ab', '3 ba', 'bb'], C.brown, 12.8, 'sum =');
    g.say(on(s, 16), 320, 372, 'That is exactly our square! So four numbers fit into $\\ c^2+2\\,d$.', {w: 570, size: 20.5, tone: 'green'});
  }],
  /* 6 */ [19, 'Two new letters', (g, s) => {
    g.say(on(s, .3), 320, 34, 'It works for every flat shape.', {tone: 'bare', size: 21, w: 600});
    [3, 4, 5, 6, 7].forEach((n, i) => g.fade(on(s, .8 + i * 1.2), () => { gon(g, n, 72 + i * 124, 132, 48, ...HUES[i % 4]); })); [3, 4, 5, 6, 7].forEach((n, i) => g.say(on(s, 1.4 + i * 1.2), 72 + i * 124, 216, '$c^2+' + (n === 3 ? '' : gonD(n)) + 'd$', {size: 19, w: 118}));
    g.say(on(s, 8), 320, 292, 'With $n$ corners: $\\ c^2+(n-2)\\,d$', {w: 480, size: 23, tone: 'gold'}); g.say(on(s, 12), 320, 366, 'This short formula is called the **cd-index**. It is written $\\Psi(c,d)$.', {w: 580, size: 20, tone: 'green'});
  }],
  /* 7 */ [26, 'Two new letters', (g, s) => {
    solid(g, CUBE, 112, 150, 62, .5 + s * .3, {dots: 5}); g.say(on(s, .3), 320, 32, 'And the cube? Its 8 numbers, tidied:', {tone: 'bare', size: 21, w: 600});
    SETS.forEach((S, i) => { const x = 250 + (i % 4) * 100, y = 98 + Math.floor(i / 4) * 90; g.fade(on(s, 1 + i * .5), () => { g.text(x, y - 30, name(S), 17, C.soft); card(g, x, y + 8, 46, H[i], ...HUES[s > 6 && s < 11 ? [0, 1, 3, 2, 2, 3, 1, 0][i] : 0], C.ink, 23); }); });
    g.say(on(s, 6, 11), 320, 270, 'A mirror! A set and the set of all the other levels have the same number.', {w: 540, tone: 'blue', size: 19.5});
    g.say(on(s, 11.4), 320, 276, '$\\Psi=c^3+6\\,dc+4\\,cd$', {w: 420, size: 27, tone: 'gold'}); g.say(on(s, 14.6), 320, 350, 'Eight numbers became three. Each letter $c$ covers one level, each $d$ covers two.', {w: 580, size: 19.5, tone: 'green'});
    g.say(on(s, 19.6), 320, 409, 'A $d$ on levels 1 and 2 is not the same as a $d$ on levels 2 and 3.', {w: 600, tone: 'bare', size: 18});
  }],
  /* 8 */ [23, 'What the numbers count', (g, s) => {
    const A = at(160, 214, 92, .5), k = go(s, 2, 9); g.say(on(s, .3), 320, 32, 'What do the 6 and the 4 count? Take a trip on the cube!', {tone: 'bare', size: 20.5, w: 610});
    EDGES.forEach(e => g.line(e.map(A), C.line, 4)); g.grow([...TRIP, TRIP[0]].map(A), k, C.blue, 7); LEFT.forEach((e, i) => g.fade(on(s, 13 + i * .5), () => g.line(e.map(A), C.rust, 8))); TRIP.forEach((v, i) => g.disc(...A(v), 9, k * 8 >= i ? C.gold : C.paper, C.brown, 2.8));
    g.say(on(s, 2), 494, 94, 'Walk along edges. Visit every corner once, then come home.', {w: 266}); g.say(on(s, 8.6), 494, 186, 'The trip is a ring with 8 corners: that gives $8-2=6$.', {w: 266, tone: 'blue'}); g.say(on(s, 13), 494, 276, '4 edges are left over. That is the other number.', {w: 266, tone: 'gold'});
    g.say(on(s, 17.4), 320, 384, 'So here both numbers **count something**. They can’t be negative.', {w: 580, size: 20, tone: 'green'});
  }],
  /* 9 */ [21, 'What the numbers count', (g, s) => {
    g.say(on(s, .3), 320, 32, 'How much does the formula save?', {tone: 'bare', size: 21, w: 600});
    [1, 2, 3, 4, 5].forEach((n, i) => { const x = 60 + i * 76, a = 1.4 + i * 1.5; g.fade(on(s, a), () => { g.text(x, 84, n, 21, C.soft); g.text(x, 142, 2 ** n, 26, C.red); g.box(x - 25, 178, 50, 42, C.gold, C.brown, 8, 2.6); g.text(x, 200, WORDS[i], 26); }); });
    g.say(on(s, 1), 524, 84, 'dimension $n$', {tone: 'bare', size: 18.5}); g.say(on(s, 1.4), 524, 142, 'numbers $f_S$', {tone: 'red', size: 18.5}); g.say(on(s, 2), 524, 200, 'words in $c$ and $d$', {tone: 'gold', size: 18.5});
    g.say(on(s, 9.4), 320, 292, 'Do you see it? $1+2=3$, $\\ 2+3=5$, $\\ 3+5=8$. The number of words is a **Fibonacci number**.', {w: 560, size: 19.5, tone: 'green'}); g.say(on(s, 14.6), 320, 378, 'A word ends in $c$ or in $d$. Take the last letter off, and a shorter word is left.', {w: 580, size: 18.5});
  }],
  /* 10 */ [19, 'Is there ever a minus?', (g, s) => {
    years(g, on(s, .2), YEARS, s < 6 ? 0 : 1); g.say(on(s, .3), 320, 48, '**Jonathan Fine** found the two letters in the middle of the 1980s.', {w: 580, size: 20, tone: 'bare'});
    g.say(on(s, 6), 320, 120, '**Margaret Bayer** and **Andrew Klapper** wrote about them in 1991, and wondered: is there ever a minus?', {w: 580, size: 19.5});
    g.say(on(s, 11), 320, 214, '$c^4+14\\,dcc+16\\,cdc+6\\,ccd+20\\,dd$', {w: 560, size: 23, tone: 'gold'}); g.say(on(s, 12), 320, 268, 'the cube of dimension 4', {tone: 'bare', size: 18}); g.say(on(s, 14), 320, 330, 'All plus. But all these numbers are made with lots of minus signs!', {w: 580, size: 19, tone: 'red'});
  }],
  /* 11 */ [24, 'Is there ever a minus?', (g, s) => {
    const cx = 130, cy = 190, R = 92; g.say(on(s, .3), 320, 32, 'Stanley asked about even stranger things.', {tone: 'bare', size: 21, w: 600});
    g.fade(on(s, 1), () => { g.disc(cx, cy, R, C.mint, C.teal, 4); const el = span(41).map(i => { const t = Math.PI * i / 40; return [cx - R * Math.cos(t), cy + 26 * Math.sin(t)]; }), bk = el.map(([x, y]) => [x, 2 * cy - y]); g.line(bk, C.line, 3, [6, 7]); g.line(el, C.rust, 5); g.disc(cx - R, cy, 9, C.gold, C.brown, 3); g.disc(cx + R, cy, 9, C.gold, C.brown, 3); });
    g.say(on(s, 1.4), 438, 88, 'A ball with only 2 corners, 2 edges and 2 halves. No solid with flat sides looks like this.', {w: 366});
    g.say(on(s, 7), 438, 178, 'Its **net** still tells who lies inside whom. Mathematicians call such a net a **poset**, $P$.', {w: 366, tone: 'blue'});
    g.say(on(s, 12.4), 438, 262, '$c^3+(2-2)\\,dc+(2-2)\\,cd=c^3$', {w: 366, size: 20, tone: 'gold'});
    g.say(on(s, 16), 320, 362, 'Nets that look like a sphere of some dimension, at least when you count like Euler and check for holes, are called **Gorenstein***.', {w: 600, size: 19, tone: 'green'});
  }],
  /* 12 */ [21, 'Is there ever a minus?', (g, s) => {
    years(g, on(s, .2), YEARS, 2); g.say(on(s, .3), 320, 36, 'What Richard **Stanley** could prove in 1994', {tone: 'bare', size: 21, w: 600});
    const A = at(136, 200, 74, .5), ord = [5, 1, 4, 2, 0, 3]; EDGES.forEach(e => g.line(e.map(A), C.faint, 2.5)); [4, 0, 2, 3, 1, 5].forEach(i => { const t = ord.indexOf(i), k = on(s, 1.4 + t * 1.2); g.fade(k * .8, () => g.area(CUBE.faces[i].map(A), HUES[t % 5][0], C.teal, 3.5)); });
    g.say(on(s, 1.4), 446, 104, 'Sometimes you can glue the sides on one by one, in a good order.', {w: 340}); g.say(on(s, 6), 446, 186, 'Then every new side only adds plus numbers. No minus!', {w: 340, tone: 'green'}); g.say(on(s, 10), 446, 268, 'Every solid with flat sides that bulges out has such an order.', {w: 340, tone: 'blue'});
    g.say(on(s, 14.6), 320, 344, 'But some sphere-like nets have **no** good order.', {w: 520, size: 19.5, tone: 'red'});
  }],
  /* 13 */ [18, 'Is there ever a minus?', (g, s) => {
    years(g, on(s, .2), YEARS, 3); g.say(on(s, .3), 320, 48, 'In 1999 the question became Problem 7 on Stanley’s list:', {w: 600, size: 20, tone: 'bare'});
    g.say(on(s, 2), 320, 120, 'Let $P$ be any Gorenstein* poset.', {w: 540, size: 20.5, tone: 'blue'}); g.say(on(s, 5), 320, 198, 'Are all numbers in $\\ \\Psi_P(c,d)\\ $ at least 0?', {w: 560, size: 24, tone: 'gold'});
    g.say(on(s, 9), 320, 296, 'We need a reason that uses **no order** of gluing. The numbers must count something, or measure something.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 14 */ [21, 'The problem in one picture', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500});
    const B = [['staircases', C.mint, C.teal], ['tidy numbers', C.sky, C.blue], ['words in a, b', C.lilac, C.plum], ['cd-index', C.gold, C.brown]]; B.forEach(([t, f, e], i) => g.fade(on(s, .8 + i * 1.3), () => { const x = 88 + i * 155; g.box(x - 66, 84, 132, 52, f, e, 11, 3); g.text(x, 111, t, 18); if (i) g.arrow([x - 88, 110], [x - 70, 110], C.rust, 4); }));
    g.say(on(s, 6), 320, 190, 'cube: $\\ 1,8,12,6,24,24,24,48\\ $ becomes $\\ c^3+6\\,dc+4\\,cd$', {w: 580, size: 19.5}); g.say(on(s, 9.6), 320, 260, 'Never a minus, for any sphere-like net?', {w: 540, size: 21, tone: 'gold'});
    g.say(on(s, 13), 320, 350, '**Kalle Karu** said yes in 2004. **The next film shows his idea.**', {w: 580, size: 20.5, tone: 'green'});
  }]
]};
});
