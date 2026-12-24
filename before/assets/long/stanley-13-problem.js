longFilms.add('stanley-13-problem', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, minus, shape, centred, partitions, up, down} = K;
/* ---- weights as lists of [power of q, power of t]; every pair counts one ---- */
const TABLE = {'3': [[[0, 0]], [[1, 0], [2, 0]], [[3, 0]]], '21': [[[0, 0]], [[1, 0], [0, 1]], [[1, 1]]], '111': [[[0, 0]], [[0, 1], [0, 2]], [[0, 3]]]}, SHAPES3 = [[3], [2, 1], [1, 1, 1]];
const SQUARE = [[[4], [[0, 0]]], [[3, 1], [[1, 0], [0, 1], [1, 1]]], [[2, 2], [[2, 0], [0, 2]]], [[2, 1, 1], [[1, 1], [2, 1], [1, 2]]], [[1, 1, 1, 1], [[2, 2]]]];
const word = ([a, b]) => (a ? 'q' + (a > 1 ? up(a) : '') : '') + (b ? 't' + (b > 1 ? up(b) : '') : '') || '1', say = w => w.map(word).join(' + '), value = (w, q, t) => sum(w.map(([a, b]) => q ** a * t ** b));
// All ways to fill a shape: numbers don't go down along a row and go up in every column.
const fillings = (rows, top, strict = 0) => { const cells = rows.flatMap((n, i) => span(n).map(j => [i, j])), out = [], rec = T => { const c = cells[T.length]; if (!c) return void out.push(T); const at = (i, j) => T[cells.findIndex(([a, b]) => a === i && b === j)]; for (let v = 1; v <= top; v++) if ((c[1] === 0 || at(c[0], c[1] - 1) <= v) && (c[0] === 0 || at(c[0] - 1, c[1]) < v)) rec([...T, v]); }; rec([]); return strict ? out.filter(T => new Set(T).size === T.length) : out; };
const CORNER = fillings([2, 1], 3), monomial = T => [1, 2, 3].map(v => T.filter(x => x === v).length), PLAIN = SQUARE.map(([l]) => fillings(l, 4, 1).length), FRACTION = (q, t) => (1 - t) * (2 + q + t + 2 * q * t) / (1 - q * t * t);
const YEARS = ['1988', '1993', '1999', '2000'], pic = (g, l, cx, cy, z, i = 0) => centred(g, l, cx, cy, z, ...HUES[i]);
const dial = (g, x, y, v, name, hue, r = 38) => { g.disc(x, y, r, ...hue, 3.6); const a = -2.2 + v * 1.1; g.line([[x, y], [x + r * .76 * Math.sin(a), y - r * .76 * Math.cos(a)]], C.red, 5); g.text(x, y + r + 20, name + ' = ' + v.toFixed(1), 19, hue[1]); };
return {name: 'Two dials, no minus: the problem', poster: 151, logic: {TABLE, SHAPES3, SQUARE, CORNER, PLAIN, fillings, value, FRACTION}, scenes: [
  /* 1 */ [17, 'Polynomials that don’t care', (g, s) => {
    const k = Math.floor(s / 2) % 6, PERM = [[0, 1, 2], [1, 0, 2], [1, 2, 0], [2, 1, 0], [2, 0, 1], [0, 2, 1]], a = PERM[k], b = PERM[(k + 1) % 6], f = go(s % 2, 1.2, 2); [0, 1, 2].forEach(i => { const x = mix(a.indexOf(i), b.indexOf(i), f); card(g, 88 + x * 84, 170 - 26 * Math.sin(Math.PI * f) * (a.indexOf(i) === b.indexOf(i) ? 0 : i % 2 ? 1 : -1), 62, 'x' + down(i + 1), ...HUES[i], C.ink, 27); }); [0, 1].forEach(i => g.text(130 + i * 84, 170, '+', 26, C.soft));
    g.say(on(s, .3), 320, 36, 'Some polynomials don’t care about names.', {tone: 'big', size: 22, w: 600}); g.say(on(s, 2), 476, 120, 'Shuffle $x_1,x_2,x_3$ as you like. The sum stays the same.', {w: 286}); g.say(on(s, 6), 476, 210, 'Such a polynomial is called **symmetric**.', {w: 286, tone: 'gold'});
    g.say(on(s, 9.6), 320, 318, 'They turn up when many things look alike: numbers in a list, points in a plane, particles in a box.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 2 */ [24, 'Polynomials that don’t care', (g, s) => {
    g.say(on(s, .3), 320, 30, 'How do you build symmetric polynomials? From **shapes**!', {tone: 'bare', size: 21, w: 600});
    CORNER.forEach((T, i) => g.fade(on(s, 2.6 + i * .9), () => { const x = 34 + (i % 4) * 88, y = 78 + Math.floor(i / 4) * 116; [[0, 0], [0, 1], [1, 0]].forEach(([r, c], j) => card(g, x + 17 + c * 34, y + 17 + r * 34, 33, T[j], ...HUES[0], C.ink, 19)); const m = monomial(T); g.text(x + 34, y + 84, m.map((v, j) => v ? 'x' + down(j + 1) + (v > 1 ? up(v) : '') : '').join(''), 19, C.brown); }));
    g.say(on(s, .8), 508, 82, 'Take a shape and fill it with 1, 2, 3.', {w: 240}); g.say(on(s, 4.4), 508, 172, 'In a row, numbers never go down. In a column, they always go up.', {w: 240, tone: 'blue'}); g.say(on(s, 10.6), 508, 262, 'Each filling gives one product.', {w: 240, tone: 'gold'});
    g.say(on(s, 14), 320, 350, 'Add up all eight products. This is the **Schur polynomial** $s_{21}$ of the shape with rows 2 and 1. It is symmetric!', {w: 600, size: 19, tone: 'green'});
  }],
  /* 3 */ [18, 'Polynomials that don’t care', (g, s) => {
    g.say(on(s, .3), 320, 34, 'With 3 boxes there are 3 shapes, so 3 building blocks.', {tone: 'bare', size: 20.5, w: 600}); SHAPES3.forEach((l, i) => g.fade(on(s, 1 + i), () => { pic(g, l, 120 + i * 200, 142, 36, i); })); SHAPES3.forEach((l, i) => g.say(on(s, 1.6 + i), 120 + i * 200, 232, '$s_{' + l.join('') + '}$', {size: 23, tone: ['', 'gold', 'blue'][i]}));
    g.say(on(s, 6), 320, 300, 'Every symmetric polynomial of degree 3 is a mix of these three, in exactly one way.', {w: 580, size: 19.5, tone: 'green'}); g.say(on(s, 11), 320, 378, 'The big question is always: **how much of each block**, and is there ever a minus?', {w: 580, size: 19, tone: 'gold'});
  }],
  /* 4 */ [23, 'Polynomials that don’t care', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Example: $\\ (x_1+x_2+x_3)^3=1\\cdot s_3+2\\cdot s_{21}+1\\cdot s_{111}$', {tone: 'bare', size: 21, w: 620}); const ST = SHAPES3.map(l => fillings(l, 3, 1));
    ST.forEach((list, i) => list.forEach((T, j) => g.fade(on(s, 3 + i * 1.8 + j * .8), () => { const x = [70, 220, 348][i] + (i === 1 ? j * 0 : 0), y = 98 + (i === 1 ? j * 88 : 0), cells = SHAPES3[i].flatMap((n, r) => span(n).map(c => [r, c])); cells.forEach(([r, c], q) => card(g, x + c * 36, y + r * 36, 34, T[q], ...HUES[i], C.ink, 19)); }))); ST.forEach((list, i) => g.fade(on(s, 6.4 + i * .8), () => g.text([106, 238, 348][i], 292, list.length + (list.length > 1 ? ' ways' : ' way'), 20, C.brown)));
    g.say(on(s, 2.4), 510, 98, 'Where do 1, 2, 1 come from?', {w: 240}); g.say(on(s, 6), 510, 198, 'Number the boxes 1, 2, 3 so that rows and columns go up. Count the ways!', {w: 240, tone: 'gold'}); g.say(on(s, 11), 320, 350, 'So these weights **count** something. Then of course there can’t be a minus. That is what we want to see again and again.', {w: 600, size: 19, tone: 'green'});
  }],
  /* 5 */ [24, 'Macdonald’s two dials', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 34, 'In 1988 **Ian Macdonald** found a new polynomial for every shape.', {tone: 'bare', size: 20, w: 620});
    g.fade(on(s, 3), () => { pic(g, [2, 1], 74, 120, 34, 3); }); g.say(on(s, 3), 74, 184, '$\\widetilde H_{21}$', {size: 22, tone: 'bare'}); g.fade(on(s, 4), () => g.text(140, 120, '=', 32, C.soft)); TABLE[21].forEach((w, i) => g.fade(on(s, 5 + i * 1.6), () => { const x = [196, 336, 520][i]; g.text(x - (i ? 26 : 0), 120, (i ? '+ ' : '') + (w.length > 1 ? '(' + say(w) + ')' : say(w)), 25, C.brown); pic(g, SHAPES3[i], x + [0, 66, 44][i], [168, 120, 120][i], 24, i); }));
    g.say(on(s, 10.4), 320, 236, 'It has two extra letters, $q$ and $t$. Think of them as **two dials**.', {w: 580, size: 20, tone: 'gold'}); g.say(on(s, 15), 320, 316, 'It is a mix of the three blocks. The weights are $\\ 1,\\ \\ q+t,\\ \\ q\\,t$.', {w: 580, size: 20, tone: 'green'});
  }],
  /* 6 */ [22, 'Macdonald’s two dials', (g, s) => {
    const q = 1 + .95 * Math.sin(s * .8), t = 1 + .95 * Math.sin(s * .53 + 1); dial(g, 76, 108, q, 'q', HUES[5]); dial(g, 76, 234, t, 't', HUES[3]); g.say(on(s, .3), 320, 32, 'Turn the dials, and the mix changes.', {tone: 'bare', size: 21, w: 600});
    TABLE[21].forEach((w, i) => { const y = 104 + i * 66, v = value(w, q, t), L = v * 32; pic(g, SHAPES3[i], 178, y, 17, i); g.box(216, y - 13, Math.max(2, L), 26, ...HUES[i], 5, 2.4); g.text(222 + L, y, v.toFixed(1), 18, C.soft, 'left'); });
    g.say(on(s, 2), 520, 112, 'The bars show the three weights.', {w: 210}); g.say(on(s, 6), 520, 222, 'Special settings give almost all the famous symmetric polynomials that people knew before.', {w: 214, tone: 'blue', size: 18}); g.say(on(s, 12), 320, 364, 'One family with two dials contains nearly everything. That is why mathematicians love it.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 7 */ [24, 'Is there ever a minus?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Here are the weights for all shapes with 3 boxes.', {tone: 'bare', size: 20.5, w: 600}); const X = [186, 330, 474], Y = [130, 196, 262]; SHAPES3.forEach((l, i) => g.fade(on(s, 1 + i * .3), () => pic(g, l, X[i], 78, 14, i))); g.fade(on(s, 2), () => g.text(74, 78, 'mix for ↓', 17, C.soft)); Object.keys(TABLE).forEach((m, r) => { g.fade(on(s, 2 + r * .4), () => pic(g, SHAPES3[r], 74, Y[r], 16, 3)); TABLE[m].forEach((w, c) => g.fade(on(s, 3.4 + r * 1.8 + c * .5), () => { g.box(X[c] - 58, Y[r] - 22, 116, 44, C.paper, C.line, 8, 2); g.text(X[c], Y[r], say(w), 21, C.brown); })); });
    g.say(on(s, 10), 320, 326, 'Only plus signs, and only whole numbers in front.', {w: 560, size: 20, tone: 'green'}); g.say(on(s, 14), 320, 390, 'The weight of block $s_\\lambda$ in $\\widetilde H_\\mu$ is written $\\widetilde K_{\\lambda\\mu}(q,t)$. $\\lambda$ and $\\mu$ are shapes.', {w: 620, size: 18.5, tone: 'gold'});
  }],
  /* 8 */ [24, 'Is there ever a minus?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'A square with 4 boxes. Now there are 5 blocks.', {tone: 'bare', size: 20.5, w: 600}); g.fade(on(s, .8), () => pic(g, [2, 2], 78, 196, 40, 3)); g.say(on(s, .8), 78, 268, '$\\widetilde H_{22}$', {tone: 'bare', size: 21});
    SQUARE.forEach(([l, w], i) => g.fade(on(s, 1.8 + i * 1.2), () => { const y = 86 + i * 56; pic(g, l, 190, y, 13, i % 3); g.box(236, y - 20, 168, 40, C.paper, C.line, 8, 2); g.text(320, y, say(w), 20, C.brown); })); SQUARE.forEach((_, i) => g.fade(on(s, 12 + i * .4), () => { const y = 86 + i * 56; g.text(430, y, '→', 22, C.soft); chip(g, 462, y, 17, PLAIN[i], ...HUES[1]); }));
    g.say(on(s, 8.4), 562, 106, 'All plus again.', {w: 140, size: 17, tone: 'green'}); g.say(on(s, 11.6), 562, 214, 'Set $q=t=1$. Then you just count the parts.', {w: 140, tone: 'gold', size: 18}); g.say(on(s, 16), 320, 386, 'Again these are the ways to number the boxes. So at $q=t=1$ the weights **count** something!', {w: 614, size: 18, tone: 'blue'});
  }],
  /* 9 */ [22, 'Is there ever a minus?', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Isn’t that clear? Not at all!', {tone: 'bare', size: 21, w: 600}); g.say(on(s, 1.6), 320, 92, 'Macdonald’s polynomials come out of equations. In the formulas there are **fractions**, like this one:', {w: 580, size: 19.5}); g.say(on(s, 6), 320, 178, '$\\dfrac{(1-t)\\,(2+q+t+2qt)}{1-q\\,t^2}$', {w: 420, size: 24, tone: 'red'});
    g.say(on(s, 10), 320, 266, 'After some rearranging, all fractions cancel and polynomials are left. That was proved too, and it was hard.', {w: 580, size: 19, tone: 'blue'}); g.say(on(s, 15.4), 320, 360, 'But nobody could see why no minus sign is left over.', {w: 560, size: 20, tone: 'gold'});
  }],
  /* 10 */ [20, 'The conjecture', (g, s) => {
    years(g, on(s, .2), YEARS, s < 12 ? 0 : 2); g.say(on(s, .3), 320, 40, 'Macdonald’s guess from 1988:', {tone: 'bare', size: 21, w: 600}); g.say(on(s, 1.6), 320, 116, '$K_{\\lambda\\mu}(q,t)\\in\\mathbb N[q,t]\\ $ for all shapes $\\lambda,\\mu$ of the same size', {w: 600, size: 22, tone: 'gold'});
    g.say(on(s, 5), 320, 206, '$\\mathbb N[q,t]$ means: polynomials in $q$ and $t$ with whole numbers in front that are never negative.', {w: 580, size: 19.5, tone: 'blue'}); g.say(on(s, 12), 320, 300, 'In 1999 it was Problem 13 on Richard Stanley’s list.', {w: 560, size: 19.5});
  }],
  /* 11 */ [22, 'The conjecture', (g, s) => {
    g.say(on(s, .3), 320, 32, 'How could one ever prove such a thing?', {tone: 'bare', size: 21, w: 600}); g.say(on(s, 1.8), 320, 90, 'If a number **counts** something, it can’t be negative.', {w: 560, size: 20.5, tone: 'green'});
    [['q + t', 0], ['2 things', 1]].forEach(([t, i]) => g.fade(on(s, 5 + i * 2), () => { g.box(150 + i * 190, 142, 150, 50, ...HUES[i ? 1 : 2], 10, 3); g.text(225 + i * 190, 167, t, 23); if (i) g.arrow([302, 167], [336, 167], C.rust, 4); })); g.say(on(s, 9), 320, 244, 'So $q+t$ should mean: one thing with the label $q$ and one with the label $t$.', {w: 580, size: 19.5, tone: 'gold'}); g.say(on(s, 14.6), 320, 336, 'But which things? For every pair of shapes one needs a whole collection, and it must fit perfectly.', {w: 580, size: 19.5, tone: 'red'});
  }],
  /* 12 */ [24, 'The conjecture', (g, s) => {
    years(g, on(s, .2), YEARS, 1); g.say(on(s, .3), 320, 36, 'In 1993 **Adriano Garsia** and **Mark Haiman** had an idea.', {tone: 'bare', size: 20.5, w: 610});
    [[0, 0, '1'], [0, 1, 'y'], [1, 0, 'x']].forEach(([i, j, t], q) => g.fade(on(s, 2 + q * .6), () => card(g, 84 + j * 62, 118 + i * 62, 58, t, ...HUES[q], C.ink, 29))); g.fade(on(s, 6), () => { g.arrow([190, 150], [244, 150], C.rust, 4.5); g.box(252, 102, 120, 92, C.lilac, C.plum, 14, 3); g.text(312, 136, 'space', 20); g.text(312, 162, 'D₂₁', 23, C.plum); });
    g.say(on(s, 2), 510, 100, 'Put labels on the boxes of a shape.', {w: 236}); g.say(on(s, 6), 510, 176, 'From them, build a space of polynomials.', {w: 236, tone: 'blue'}); g.say(on(s, 10), 320, 252, 'If this space has the right size, then the weights count its pieces.', {w: 580, size: 19.5, tone: 'green'}); g.say(on(s, 14.6), 320, 330, 'The right size is $\\ n!=1\\cdot2\\cdot3\\cdots n\\ $ for $n$ boxes. This became the famous **n! conjecture**.', {w: 590, size: 19.5, tone: 'gold'});
  }],
  /* 13 */ [20, 'The problem in one picture', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); g.fade(on(s, 1), () => { pic(g, [2, 1], 70, 110, 32, 3); g.text(126, 110, '=', 28, C.soft); TABLE[21].forEach((w, i) => { const x = [170, 306, 480][i]; g.text(x, 110, (i ? '+ ' : '') + (w.length > 1 ? '(' + say(w) + ')' : say(w)), 23, C.brown); pic(g, SHAPES3[i], x + [54, 84, 62][i], 110, 20, i); }); });
    g.say(on(s, 3), 320, 192, 'For every shape: only plus signs?', {w: 520, size: 21, tone: 'gold'}); g.say(on(s, 7), 320, 264, 'It’s enough to show that a certain space has size $n!$.', {w: 560, size: 20, tone: 'blue'}); g.say(on(s, 11), 320, 352, '**Mark Haiman** did it in 2000, with geometry nobody had expected. **The next film shows how.**', {w: 580, size: 20, tone: 'green'});
  }]
]};
});
