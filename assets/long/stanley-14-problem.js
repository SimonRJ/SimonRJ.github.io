longFilms.add('stanley-14-problem', K => {
const {span, sum, C, go, mix, on, card, chip, years, HUES, centred, up} = K;
/* ---- the square of side 2 with two dominoes, and the square of side 3 with three tiles of 3 boxes ---- */
const TWO = [['flat', [1, 2]], ['tall', [1, 1]], ['tall', [1, 2]], ['tall', [2, 2]]], NINE = ['111222333', '111223233', '112122333', '113123223', '122123133', '123123123'];
const cellsOf = (w, v) => span(9).filter(i => w[i] === String(v)).map(i => [Math.floor(i / 3), i % 3]), high = c => new Set(c.map(x => x[0])).size, spin = w => sum([1, 2, 3].map(v => (high(cellsOf(w, v)) - 1) / 2)), SPINS = NINE.map(spin);
const SCORE = TWO.map(([k, l]) => [k === 'tall' ? 1 : 0, l.filter(v => v === 1).length, l.filter(v => v === 2).length]), word = ([q, a, b]) => (q ? 'q ' : '') + (a ? 'x₁' + (a > 1 ? '²' : '') : '') + (b ? 'x₂' + (b > 1 ? '²' : '') : ''), MIX = {111: [0], 21: [1, 2], 3: [3]}, WAYS = {111: 1, 21: 2, 3: 1};
const YEARS = ['1997', '1999', '2007', '2010'];
// A tile made of little squares, drawn as one piece.
const tile = (g, cells, x, y, z, [f, e], label = '', gap = 2.5) => { const has = (r, c) => cells.some(([a, b]) => a === r && b === c), P = (r, c) => [x + c * z, y + r * z]; cells.forEach(([r, c]) => { const [a, b] = P(r, c); g.box(a + (has(r, c - 1) ? -.6 : gap), b + (has(r - 1, c) ? -.6 : gap), z - (has(r, c - 1) ? -.6 : gap) - (has(r, c + 1) ? -.6 : gap), z - (has(r - 1, c) ? -.6 : gap) - (has(r + 1, c) ? -.6 : gap), f, null, 0); }); cells.forEach(([r, c]) => { const [a, b] = P(r, c), l = a + (has(r, c - 1) ? 0 : gap), t = b + (has(r - 1, c) ? 0 : gap), R = a + z - (has(r, c + 1) ? 0 : gap), B = b + z - (has(r + 1, c) ? 0 : gap); if (!has(r, c - 1)) g.line([[l, t], [l, B]], e, 2.8); if (!has(r, c + 1)) g.line([[R, t], [R, B]], e, 2.8); if (!has(r - 1, c)) g.line([[l, t], [R, t]], e, 2.8); if (!has(r + 1, c)) g.line([[l, B], [R, B]], e, 2.8); }); if (label !== '') { const m = cells[Math.floor((cells.length - 1) / 2)], n = cells.length % 2 ? m : [(m[0] + cells[cells.length / 2][0]) / 2, (m[1] + cells[cells.length / 2][1]) / 2]; g.text(x + (n[1] + .5) * z, y + (n[0] + .5) * z, label, z * .5); } };
const PAIR = {flat: [[[0, 0], [0, 1]], [[1, 0], [1, 1]]], tall: [[[0, 0], [1, 0]], [[0, 1], [1, 1]]]}, pair = (g, kind, x, y, z, l) => PAIR[kind].forEach((c, i) => tile(g, c, x, y, z, HUES[l ? l[i] - 1 : 2], l ? l[i] : ''));
const nine = (g, w, x, y, z, names = 1) => [1, 2, 3].forEach(v => tile(g, cellsOf(w, v), x, y, z, HUES[v - 1], names ? v : ''));
return {name: 'Dominoes that hide a mirror: the problem', poster: 126, logic: {TWO, SCORE, NINE, SPINS, MIX, WAYS, cellsOf}, scenes: [
  /* 1 */ [18, 'Dominoes with a score', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Cover a 2 by 2 square with two dominoes.', {tone: 'big', size: 22, w: 600}); g.fade(on(s, 1.4), () => pair(g, 'flat', 80, 90, 66)); g.fade(on(s, 3), () => pair(g, 'tall', 270, 90, 66)); g.say(on(s, 1.4), 146, 250, 'both lie flat', {size: 18}); g.say(on(s, 3), 336, 250, 'both stand up', {size: 18});
    g.say(on(s, 4.6), 526, 150, 'There are exactly 2 ways.', {w: 200, tone: 'gold'}); g.say(on(s, 7.6), 320, 330, 'From such little pictures, three mathematicians built polynomials with a **hidden mirror**. Let’s build one!', {w: 580, size: 20, tone: 'green'});
  }],
  /* 2 */ [20, 'Dominoes with a score', (g, s) => {
    pair(g, 'flat', 80, 96, 62); pair(g, 'tall', 270, 96, 62); g.say(on(s, .3), 320, 34, 'Every tile gets a score, its **spin**.', {tone: 'bare', size: 21, w: 600}); g.fade(on(s, 2), () => [111, 173].forEach(y => g.text(142, y + 16, '0', 24, C.blue))); g.fade(on(s, 4), () => [301, 363].forEach(x => g.text(x, 158, '½', 30, C.blue)));
    g.say(on(s, 2), 520, 112, 'A flat domino gets 0. A standing one gets a half.', {w: 220, tone: 'blue'}); g.say(on(s, 6.4), 142, 250, 'spin 0', {tone: 'gold'}); g.say(on(s, 7.2), 332, 250, 'spin $\\frac12+\\frac12=1$', {tone: 'gold'}); g.say(on(s, 10), 320, 336, 'For any tile: take its number of rows, subtract 1, and halve. $\\ $ spin $=\\dfrac{\\text{rows}-1}{2}$', {w: 590, size: 19.5, tone: 'green'});
  }],
  /* 3 */ [22, 'Dominoes with a score', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Now write a 1 or a 2 on each domino. There are two rules.', {tone: 'bare', size: 20.5, w: 600}); g.say(on(s, 2), 170, 90, 'Going **down**, the numbers must get bigger.', {w: 280, tone: 'blue'}); g.say(on(s, 5.6), 470, 90, 'Going **right**, the numbers may not get smaller.', {w: 280, tone: 'gold'}); TWO.forEach(([k, l], i) => g.fade(on(s, 9 + i * 1.2), () => pair(g, k, 40 + i * 148, 158, 54, l)));
    g.say(on(s, 14.4), 320, 330, 'Four pictures pass. For example, two flat 1s are not allowed, because one lies below the other.', {w: 600, size: 19.5, tone: 'green'});
  }],
  /* 4 */ [22, 'Dominoes with a score', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Turn every picture into a product of letters.', {tone: 'bare', size: 21, w: 600}); TWO.forEach(([k, l], i) => { pair(g, k, 40 + i * 148, 74, 54, l); g.fade(on(s, 4 + i * 1.3), () => g.text(94 + i * 148, 214, word(SCORE[i]), 25, C.brown)); if (i) g.fade(on(s, 10), () => g.text(20 + i * 148, 214, '+', 24, C.soft)); });
    g.say(on(s, 1.6), 320, 270, 'Write $x_1$ for each 1 and $x_2$ for each 2. Write $q$ to the power of the spin.', {w: 600, size: 19}); g.say(on(s, 10.4), 320, 338, '$H(x;q)=x_1x_2+q\\,x_1^2+q\\,x_1x_2+q\\,x_2^2$', {w: 580, size: 23, tone: 'gold'}); g.say(on(s, 15.6), 320, 398, 'Then add them all up. That’s our polynomial.', {tone: 'bare', size: 19, w: 580});
  }],
  /* 5 */ [21, 'The hidden mirror', (g, s) => {
    const k = go(s, 3, 5.4), X = [92, 240, 390, 540]; g.say(on(s, .3), 320, 32, 'Now swap the letters $x_1$ and $x_2$ everywhere.', {tone: 'bare', size: 21, w: 600}); SCORE.forEach((v, i) => { const j = i === 1 ? 3 : i === 3 ? 1 : i, x = mix(X[i], X[j], k), lift = i === 1 ? -62 : i === 3 ? 62 : 0, t = k > .5 ? [v[0], v[2], v[1]] : v; g.box(x - 54, 118 + lift * Math.sin(Math.PI * k), 108, 50, ...HUES[i === 1 ? 1 : i === 3 ? 2 : 0], 10, 2.8); g.text(x, 143 + lift * Math.sin(Math.PI * k), word(t), 24); if (i) g.text((X[i] + X[i - 1]) / 2, 143, '+', 24, C.soft); });
    g.say(on(s, 6), 320, 236, 'The sum is the same as before! The polynomial is **symmetric**.', {w: 580, size: 20, tone: 'green'}); g.say(on(s, 10.4), 320, 316, 'But our rules were not fair to 1 and 2. A 2 may sit under a 1, but never a 1 under a 2.', {w: 580, size: 19.5, tone: 'red'}); g.say(on(s, 16), 320, 388, 'So where does this mirror come from?', {w: 480, size: 20, tone: 'gold'});
  }],
  /* 6 */ [22, 'The hidden mirror', (g, s) => {
    g.say(on(s, .3), 320, 32, 'It gets better. Take longer tiles, like little snakes.', {tone: 'bare', size: 21, w: 600}); const S3 = [[[0, 0], [0, 1], [0, 2]], [[1, 0], [0, 0], [0, 1]], [[1, 0], [1, 1], [0, 1]], [[2, 0], [1, 0], [0, 0]]]; S3.forEach((c, i) => g.fade(on(s, 1.4 + i * .8), () => { tile(g, c, [36, 180, 292, 420][i], 84, 40, HUES[i]); g.text([96, 220, 332, 440][i], 226, ['0', '½', '½', '1'][i], 24, C.brown); }));
    g.say(on(s, 6), 560, 226, 'the spin', {tone: 'bare', size: 18, w: 120}); g.say(on(s, 7), 320, 290, 'A tile with $k$ boxes is called a **k-ribbon**. The boxes hang together, and there is never a 2 by 2 block inside.', {w: 590, size: 19.5, tone: 'blue'}); g.say(on(s, 14.6), 320, 374, 'The rules for the numbers and the spin stay the same.', {w: 560, size: 19.5, tone: 'green'});
  }],
  /* 7 */ [24, 'The hidden mirror', (g, s) => {
    g.say(on(s, .3), 320, 30, 'A 3 by 3 square with three 3-ribbons. Use each of 1, 2, 3 once.', {tone: 'bare', size: 19.5, w: 626}); NINE.forEach((w, i) => g.fade(on(s, 1.4 + i * 1.1), () => { const x = 34 + (i % 3) * 138, y = 64 + Math.floor(i / 3) * 142; nine(g, w, x, y, 34); g.text(x + 51, y + 119, SPINS[i] ? 'q' + (SPINS[i] > 1 ? up(SPINS[i]) : '') : '1', 22, C.brown); }));
    g.say(on(s, 2), 528, 92, 'There are six pictures.', {w: 190}); g.say(on(s, 9), 528, 180, 'Together: $\\ 1+2q+2q^2+q^3$', {w: 196, tone: 'gold'}); g.say(on(s, 13), 528, 282, 'This is the number in front of $x_1x_2x_3$.', {w: 196, tone: 'blue'}); g.say(on(s, 17), 320, 380, 'With repeated numbers there are 27 pictures. Swap any two letters: again the sum stays the same!', {w: 600, size: 19, tone: 'green'});
  }],
  /* 8 */ [21, 'LLT polynomials', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .3), 320, 48, '**Alain Lascoux**, **Bernard Leclerc** and **Jean-Yves Thibon** found these polynomials in 1997.', {w: 590, size: 20, tone: 'bare'}); g.say(on(s, 4.6), 320, 138, '$\\displaystyle H^{(k)}_{\\lambda/\\mu}(x;q)=\\sum_T q^{\\,\\mathrm{spin}(T)}\\,x^T$', {w: 480, size: 25, tone: 'gold'});
    g.say(on(s, 7), 170, 244, '$T$ runs over all pictures with $k$-ribbons, numbered by the rules.', {w: 290}); g.say(on(s, 11), 478, 244, '$\\lambda/\\mu$ is the shape: a stack of rows $\\lambda$, perhaps with a corner $\\mu$ cut out.', {w: 300, tone: 'blue', size: 18}); g.say(on(s, 16), 320, 336, 'After their names they are called **LLT polynomials**.', {w: 540, size: 19.5, tone: 'green'});
  }],
  /* 9 */ [23, 'LLT polynomials', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Symmetric polynomials are mixes of **Schur’s building blocks**.', {tone: 'bare', size: 20.5, w: 610}); g.fade(on(s, 1.6), () => { nine(g, '123123123', 38, 82, 34, 0); g.text(166, 134, '=', 30, C.soft); }); [['1', [1, 1, 1]], ['(q + q²)', [2, 1]], ['q³', [3]]].forEach(([t, l], i) => g.fade(on(s, 2.6 + i * 1.6), () => { const x = [214, 344, 508][i]; g.text(x - 6, 134, (i ? '+ ' : '') + t, 24, C.brown); centred(g, l, x + [34, 78, 62][i], 134, 24, ...HUES[i]); }));
    g.say(on(s, 7.6), 320, 230, 'The 3 by 3 square uses the column once, the corner with weight $q+q^2$, and the row with weight $q^3$.', {w: 600, size: 19}); g.say(on(s, 13), 320, 306, 'Only plus signs, and whole numbers in front.', {w: 540, size: 20, tone: 'green'}); g.say(on(s, 17), 320, 374, 'Is that always so, for every shape and every length $k$?', {w: 560, size: 20, tone: 'gold'});
  }],
  /* 10 */ [24, 'Two questions', (g, s) => {
    years(g, on(s, .2), YEARS, 1); g.say(on(s, .3), 320, 40, 'In 1999 both questions became Problem 14 on Richard Stanley’s list.', {tone: 'bare', size: 19.5, w: 620}); g.say(on(s, 2.4), 320, 122, '**(a)** The three finders knew that the mirror is there, but only through a deep theory from quantum physics. Can you see it **just by counting**?', {w: 600, size: 19.5, tone: 'gold'});
    g.say(on(s, 10.6), 320, 232, '**(b)** Write $\\ H^{(k)}_{\\lambda/\\mu}=\\sum_\\nu g_\\nu(q)\\,s_\\nu$. Is there never a minus in any weight $g_\\nu(q)$?', {w: 600, size: 20.5, tone: 'blue'}); g.say(on(s, 16.6), 320, 322, '$s_\\nu$ is the building block of the shape $\\nu$, and $g_\\nu(q)$ is how much of it we need.', {w: 600, size: 18.5});
  }],
  /* 11 */ [23, 'Two questions', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Why not simply swap the numbers in every picture?', {tone: 'bare', size: 21, w: 600}); const k = go(s, 5, 6); pair(g, 'tall', 80, 86, 60, [1, 2]); g.fade(on(s, 3), () => g.arrow([216, 146], [272, 146], C.rust, 5)); g.fade(k, () => { pair(g, 'tall', 290, 86, 60, [2, 1]); }); g.fade(on(s, 6.4), () => g.cross(350, 146, 40, C.red, 8));
    g.say(on(s, 2), 528, 92, 'Swap 1 and 2 …', {w: 180}); g.say(on(s, 6.4), 528, 172, '… and the rule is broken. The numbers go down.', {w: 190, tone: 'red'}); g.say(on(s, 10), 320, 266, 'A cleverer partner must keep the rules **and** the spin. For long ribbons that is hard to find.', {w: 590, size: 19.5, tone: 'gold'}); g.say(on(s, 16), 320, 354, 'And for (b), we need to know what the weights count. For dominoes there was an answer. For longer ribbons, nobody knew.', {w: 600, size: 18.5, tone: 'blue'});
  }],
  /* 12 */ [21, 'Two questions', (g, s) => {
    g.say(on(s, .3), 320, 32, 'Why do people care so much?', {tone: 'bare', size: 21, w: 600}); [['LLT polynomials', 320, 104, 1], ['quantum algebras', 130, 214, 2], ['Macdonald polynomials', 330, 214, 3], ['shuffles and symmetry', 530, 214, 0]].forEach(([t, x, y, h], i) => { if (i) g.grow([[320, 128], [x, 190]], go(s, 2 + i, 2.8 + i), C.line, 4); g.fade(on(s, i ? 2.4 + i : .8), () => { g.box(x - 96, y - 24, 192, 48, ...HUES[h], 11, 3); g.text(x, y, t, 16.5); }); });
    g.say(on(s, 7), 320, 294, 'LLT polynomials sit in the middle of many theories. Macdonald’s famous polynomials from Stanley-13 are sums of them!', {w: 600, size: 19, tone: 'green'}); g.say(on(s, 13.4), 320, 374, 'So a “never a minus” here gives a “never a minus” there.', {w: 580, size: 19.5, tone: 'gold'});
  }],
  /* 13 */ [19, 'The problem in one picture', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); TWO.forEach(([k, l], i) => g.fade(on(s, .8 + i * .3), () => pair(g, k, 70 + i * 130, 70, 44, l))); g.say(on(s, 2.6), 170, 208, '**(a)** Where does the mirror come from?', {w: 280, size: 19.5, tone: 'gold'}); g.say(on(s, 5.4), 470, 208, '**(b)** Is there never a minus?', {w: 280, size: 19.5, tone: 'blue'});
    g.say(on(s, 9), 320, 318, 'Both have been answered with a yes, by different people and in very different ways. **The next film shows them.**', {w: 590, size: 20, tone: 'green'});
  }]
]};
});
