longFilms.add('other-02-solution', K => {
const {span, sum, minus, C, go, mix, on, card, chip, HUES} = K;
const beside = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined).map(([a, b]) => h[a][b]), kind = (h, i, j) => { const n = beside(h, i, j); return n.every(v => v < h[i][j]) ? 1 : n.every(v => v > h[i][j]) ? -1 : 0; };
const PIC = [[4, 3, 2, 1, 0], [3, 2, 1, 2, 1], [2, 1, 2, 1, 2], [1, 0, 1, 2, 3]], DIPS = span(20).map(k => [Math.floor(k / 5), k % 5]).filter(([i, j]) => kind(PIC, i, j) < 0), far = ([a, b], [i, j]) => Math.abs(a - i) + Math.abs(b - j), envelope = c => Math.min(...DIPS.map(p => PIC[p[0]][p[1]] + far(p, c)));
// The formula, as [power of one side, power of the other, coefficient]. Pairs with unequal powers stand for both terms.
const P8 = [[6, 0, 1 / 180], [5, 0, -1 / 60], [4, 1, 3], [3, 2, 14 / 3], [4, 0, 95 / 36], [3, 1, 91 / 3], [2, 2, 210], [3, 0, -1399 / 12], [2, 1, -2780 / 3], [2, 0, -41609 / 45], [1, 1, -11822 / 3], [1, 0, 125353 / 5], [0, 0, -56788]], p8 = (m, n) => Math.round(sum(P8.map(([a, b, c]) => c * (a === b ? (m * n) ** a : m ** a * n ** b + m ** b * n ** a))));
const TABLE = [[215820, 348128, 523690, 749616, 1033728, 1384596, 1811578], [348128, 540028, 788332, 1101364, 1488232, 1958864, 2524048], [523690, 788332, 1124264, 1541080, 2049230, 2660056, 3385832], [749616, 1101364, 1541080, 2079684, 2729024, 3501912, 4412164], [1033728, 1488232, 2049230, 2729024, 3540916, 4499244, 5619422], [1384596, 1958864, 2660056, 3501912, 4499244, 5667972, 7025164]];
const STRIP = [292, 920, 2400, 5396, 10836, 19952, 34320], DIFF = span(6).reduce(t => [...t, t.at(-1).slice(1).map((v, i) => v - t.at(-1)[i])], [STRIP]), SPLIT = [[1, 7, 0], [2, 6, 688], [3, 5, 35816], [4, 4, 142812]];
const spaced = v => String(v).replace(/\B(?=(\d{3})+$)/g, ' ');
/* ---- drawing ---- */
const powers = (g, x, y, z, look) => span(7).forEach(a => span(7).forEach(b => { const l = look(a, b); if (l) g.fade(l[2] ?? 1, () => g.disc(x + a * z, y - b * z, l[3] ?? 9, l[0], l[1], 2)); })), axes = (g, x, y, z) => { g.arrow([x - 16, y + 18], [x + 6 * z + 20, y + 18], C.line, 3); g.arrow([x - 18, y + 16], [x - 18, y - 6 * z - 20], C.line, 3); span(7).forEach(a => { g.text(x + a * z, y + 34, a, 15, C.soft); g.text(x - 34, y - a * z, a, 15, C.soft); }); g.text(x + 6 * z + 34, y + 18, 'm', 19); g.text(x - 18, y - 6 * z - 32, 'n', 19); };
const IN = [C.mint, C.teal], OUT = [C.blush, C.red], NONE = [C.paper, C.line], TOP = P8.map(([a, b]) => [a, b]), has = (a, b) => TOP.some(([x, y]) => (x === a && y === b) || (x === b && y === a));
const frame = (g, x, y, w, h) => { g.line([[x, y + h], [x + w, y + h]], C.line, 2.5); g.line([[x, y], [x, y + h]], C.line, 2.5); };
const steps = [['Bound the total degree', 'by counting choices'], ['Count 42 sheets exactly', 'and let the numbers decide'], ['Take away the easy patterns', 'and squeeze the rest']];
return {name: 'Counting folds with 8 flips: the solution', poster: 146, logic: {PIC, DIPS, kind, envelope, P8, p8, TABLE, STRIP, DIFF, SPLIT, has}, scenes: [
  /* 1 */ [19, 'The answer', (g, s) => {
    const x = 74, y = 338, z = 38; axes(g, x, y, z); powers(g, x, y, z, (a, b) => { const red = a + b > 6, k = go(s, .8 + (a + b) * .12, 1.2 + (a + b) * .12); return red ? (s < 7 ? [...OUT, k] : [...OUT, 1 - go(s, 7 + (12 - a - b) * .2, 7.6 + (12 - a - b) * .2)]) : [...IN, k]; }); g.line([[x - 18, y - 6.5 * z - 6], [x + 6.5 * z + 6, y + 18]], C.rust, 4);
    g.say(on(s, .3), 320, 36, 'In August 2026 **Simon Watts** proved Gupta’s guess for $d=8$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2.4, 'A dot is one possible term $m^an^b$ of the formula $p_8$.'], [7, 'All the red ones have coefficient **zero**.', {tone: 'gold'}], [11, 'So the total degree is $6$, and it can’t be $12$.', {tone: 'green'}], [14.5, 'Now let’s see how it is done.']], {x: 506, top: 82, w: 246, gap: 14});
  }],
  /* 2 */ [16, 'The answer', (g, s) => {
    g.say(on(s, .3), 320, 40, 'The proof has three steps.', {w: 600, size: 21, tone: 'bare'});
    steps.forEach(([a, b], i) => g.fade(on(s, 1.4 + i * 3), () => { const y = 118 + i * 88; g.box(70, y - 34, 500, 68, ...HUES[[0, 5, 2][i]], 12, 2.4); g.disc(112, y, 21, '#fff', HUES[[0, 5, 2][i]][1], 2.6); g.text(112, y, i + 1, 23); g.text(150, y - 12, a, 21, C.ink, 'left'); g.text(150, y + 14, b, 18, C.soft, 'left', 500); if (i) g.arrow([320, y - 52], [320, y - 36], C.line, 4); }));
    g.say(on(s, 10), 320, 378, 'Gupta’s formula was found by fitting numbers. **The proof shows that it had to come out like that.**', {w: 560, size: 18.5, tone: 'gold'});
  }],
  /* 3 */ [23, 'A few numbers fix a formula', (g, s) => {
    const A = [[70, 250], [220, 150]], L = x => 250 - (x - 70) * 100 / 150, B = [[380, 240], [470, 130], [570, 220]], Q = x => sum(B.map(([a, b], i) => b * B.reduce((p, [c], j) => i === j ? p : p * (x - c) / (a - c), 1)));
    frame(g, 40, 80, 250, 210); frame(g, 350, 80, 250, 210); g.grow([[46, L(46)], [280, L(280)]], go(s, 3.4, 4.6), C.teal, 5); g.grow(span(60).map(i => { const x = 362 + i * 3.8; return [x, Q(x)]; }), go(s, 9, 10.8), C.teal, 5);
    A.forEach((p, i) => g.fade(go(s, 1.6 + i * .6, 2 + i * .6), () => g.disc(...p, 10, C.gold, C.brown, 3))); B.forEach((p, i) => g.fade(go(s, 6.8 + i * .6, 7.2 + i * .6), () => g.disc(...p, 10, C.gold, C.brown, 3)));
    g.say(on(s, .3), 320, 38, 'First a school fact. How many points fix a curve?', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 3.6), 166, 324, 'Degree 1: **two** points fix the line.', {w: 260, size: 18}); g.say(on(s, 9.4), 476, 324, 'Degree 2: **three** points fix the parabola.', {w: 270, size: 18});
    g.say(on(s, 14), 320, 394, 'Degree 6 needs seven points. But first you must **know** a limit for the degree.', {w: 570, size: 18.5, tone: 'gold'});
  }],
  /* 4 */ [26, 'Step 1: a limit', (g, s) => {
    const Z = 64, x = 34, y = 84, at = ([i, j]) => [x + (j + .5) * Z, y + (i + .5) * Z], path = [[3, 4], [2, 4], [1, 4], [0, 4]], walk = go(s, 7.4, 11);
    PIC.forEach((r, i) => r.forEach((v, j) => { const dip = kind(PIC, i, j) < 0, shown = s < 14 || dip ? 1 : go(s, 14 + envelope([i, j]) * .5 + .8, 14.6 + envelope([i, j]) * .5 + .8); card(g, ...at([i, j]), Z - 4, shown > .5 ? v : '', ...(dip ? [C.sky, C.blue] : HUES[0]), C.ink, 27); }));
    if (s > 7.4 && s < 13.6) { g.grow(path.map(at).map(([a, b]) => [a + 19, b]), walk, C.rust, 6); g.halo(1, ...at(path[0]), 24, s); }
    g.say(on(s, .3), 320, 38, 'The key fact from Gupta: **the dips decide the whole pattern**.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2.6, 'The dips are blue. This pattern has ' + DIPS.length + ' of them.', {tone: 'blue'}], [6.6, 'From any tile you can walk downhill, 1 at a time, until you reach a dip.'], [14, 'So rub out all other numbers. You can work them out again.', {tone: 'gold'}], [18.5, '$h(v)$ is the smallest value of “height of a dip + steps to it”.', {tone: 'green'}]], {x: 514, top: 72, w: 234, gap: 11});
  }],
  /* 5 */ [22, 'Step 1: a limit', (g, s) => {
    g.say(on(s, .3), 320, 38, 'So count the choices for the dips.', {w: 600, size: 20.5, tone: 'bare'});
    const cols = ['row', 'column', 'depth']; cols.forEach((t, j) => g.fade(on(s, 3), () => g.text(134 + j * 92, 98, t, 18, C.soft))); span(4).forEach(i => cols.forEach((t, j) => { const n = i * 3 + j, gone = i === 0 && j === 2; g.fade(go(s, 3.4 + n * .3, 3.8 + n * .3), () => { chip(g, 134 + j * 92, 136 + i * 46, 17, gone && s > 9.4 ? '' : gone ? '•' : n - (n > 2 ? 1 : 0) + 1, ...(gone && s > 9.4 ? NONE : HUES[j]), C.ink); }); })); span(4).forEach(i => g.fade(on(s, 3), () => g.text(62, 136 + i * 46, 'dip ' + (i + 1), 18, C.ink)));
    g.stack(s, [[1.8, 'With 8 flips there are at most 4 dips or at most 4 peaks. Use the rarer kind.'], [9, 'Moving all depths together changes nothing. One choice drops out.', {tone: 'blue'}], [12.6, '$3\\cdot4-1=$ **11 choices**', {tone: 'gold', size: 20}]], {x: 512, top: 70, w: 238, gap: 8});
    g.say(on(s, 15), 320, 390, 'Each choice has about $m+n$ values at most. So **the total degree is at most 11**.', {w: 590, size: 18.5, tone: 'green'});
  }],
  /* 6 */ [19, 'Step 1: a limit', (g, s) => {
    const x = 74, y = 338, z = 41; axes(g, x, y, z); powers(g, x, y, z, (a, b) => a + b === 12 ? [...OUT, 1 - go(s, 5, 6)] : [...IN, 1]); g.grow([[x + 4.6 * z, y - 6.4 * z], [x + 6.4 * z, y - 4.6 * z]], go(s, 2.6, 3.6), C.rust, 5); g.halo(on(s, 3.4, 6), x + 6 * z, y - 6 * z, 14, s);
    g.say(on(s, .3), 320, 32, 'What does this limit do to the picture?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2.6, 'Total degree 11 or less removes **one single dot**: $m^6n^6$.', {tone: 'gold'}], [7, 'That looks like almost nothing.'], [10, 'There are still 20 other red dots to get rid of.', {tone: 'red'}], [13.5, 'But this one dot is exactly what the next step needs.', {tone: 'green'}]], {x: 512, top: 82, w: 236, gap: 14});
  }],
  /* 7 */ [23, 'Step 2: 42 exact counts', (g, s) => {
    const Z = 58, x = 36, y = 92, j0 = Math.min(3, 1 + Math.max(0, Math.floor((s - 5) / 3.4))); PIC.forEach((r, i) => r.forEach((v, j) => { const k = go(s, .8 + j * .5, 1.2 + j * .5), near = s > 3.6 && Math.abs(j - j0) === 1, mid = s > 3.6 && j === j0; g.fade(k * (s > 3.6 && !near && !mid ? .3 : 1), () => card(g, x + (j + .5) * Z, y + (i + .5) * Z, Z - 4, v, ...(mid && kind(PIC, i, j) ? (kind(PIC, i, j) > 0 ? [C.gold, C.brown] : [C.sky, C.blue]) : near ? [C.sand, C.rust] : HUES[0]), C.ink, 25)); })); if (s > 3.6) g.glow(1, x + j0 * Z - 1, y - 2, Z, 4 * Z + 2, s);
    g.say(on(s, .3), 320, 38, 'How can a computer count millions of patterns exactly?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Build the sheet column by column.'], [4, 'To find the peaks and dips of a column you need only its two neighbours.', {tone: 'gold'}], [9, 'So remember just the last two columns and the flips so far.'], [13.5, 'All sheets that agree on those are counted together.', {tone: 'blue'}], [17.5, 'Only whole numbers. No rounding.', {tone: 'green'}]], {x: 514, top: 74, w: 236, gap: 9});
  }],
  /* 8 */ [20, 'Step 2: 42 exact counts', (g, s) => {
    const X = j => 92 + j * 82, Y = i => 112 + i * 38; g.fade(on(s, .8), () => { span(7).forEach(j => g.text(X(j), 80, 'n = ' + (j + 7), 15.5, C.soft)); span(6).forEach(i => g.text(30, Y(i), i + 7, 17, C.soft)); });
    TABLE.forEach((r, i) => r.forEach((v, j) => g.fade(go(s, 1.4 + (i * 7 + j) * .16, 1.7 + (i * 7 + j) * .16), () => { const twin = s > 11 && ((i === 1 && j === 3) || (i === 3 && j === 1)); g.box(X(j) - 39, Y(i) - 16, 78, 32, twin ? C.gold : C.mint, twin ? C.brown : C.teal, 5, 1.6); g.text(X(j), Y(i), spaced(v), 14.5); })));
    g.say(on(s, .3), 320, 38, 'Here are 42 exact counts of patterns with 8 flips.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 9), 168, 370, 'Six rows, $m=7,\\dots,12$, with seven numbers each', {w: 270, tone: 'blue'}); g.say(on(s, 12.4), 478, 370, 'Gupta’s formula gives **every one** of them.', {w: 270, tone: 'green'});
  }],
  /* 9 */ [24, 'Step 2: 42 exact counts', (g, s) => {
    const X = v => 40 + v * 41, f = v => { const u = v - 1.1; return 190 - 5.4 * [.4, 1.3, 2.6, 4, 5.3, 6.1].reduce((p, r) => p * (u + .6 - r), .25); }, flat = go(s, 14, 16); g.line([[30, 190], [390, 190]], C.line, 3); span(7).forEach(i => g.fade(go(s, 5 + i * .3, 5.4 + i * .3), () => { g.disc(X(i + 1), 190, 8, C.gold, C.brown, 2.6); g.text(X(i + 1), 216, i + 7, 16, C.soft); }));
    if (s > 9) g.fade(1 - go(s, 13.6, 14.4), () => g.grow(span(90).map(i => { const v = .55 + i * .083; return [X(v), Math.max(92, Math.min(300, f(v)))]; }), go(s, 9, 11), C.red, 4)); g.fade(flat, () => g.line([[34, 190], [386, 190]], C.deep, 6));
    g.say(on(s, .3), 320, 38, 'Could a different polynomial fit the same 42 numbers?', {w: 600, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Suppose $P$ and $Q$ both fit. Look at the difference $D=P-Q$.'], [5, 'Along one row, $D$ is zero at **seven** places.', {tone: 'gold'}], [9, 'But its degree in $n$ is at most 6. Such a curve can cross zero only **six** times.', {tone: 'red'}], [14.5, 'So $D$ is zero along the whole row.', {tone: 'green'}]], {x: 514, top: 74, w: 238, gap: 11}); g.say(on(s, 18), 210, 344, 'This happens in all six rows, $m=7,\\dots,12$.', {w: 340, tone: 'blue'});
  }],
  /* 10 */ [26, 'Step 2: 42 exact counts', (g, s) => {
    g.say(on(s, .3), 320, 38, 'If $D$ is zero whenever $m=7$, then $m-7$ is a factor of $D$.', {w: 610, size: 19.5, tone: 'bare'});
    span(6).forEach(i => { g.fade(go(s, 2 + i * .4, 2.4 + i * .4), () => { g.box(42 + i * 94, 74, 86, 42, ...HUES[0], 8, 2); g.text(85 + i * 94, 95, 'm − ' + (i + 7), 18); }); g.fade(go(s, 7.4 + i * .4, 7.8 + i * .4), () => { g.box(42 + i * 94, 130, 86, 42, ...HUES[2], 8, 2); g.text(85 + i * 94, 151, 'n − ' + (i + 7), 18); }); });
    g.say(on(s, 4.8), 168, 208, 'Six rows give six factors.', {w: 280}); g.say(on(s, 10), 474, 208, 'Swapping $m$ and $n$ gives six more.', {w: 310});
    g.say(on(s, 13), 320, 272, 'Multiply all twelve: the biggest term is $m^6n^6$, with total degree **12**.', {w: 590, size: 19, tone: 'gold'}); g.say(on(s, 17), 320, 332, 'But step 1 says that the total degree of $D$ is at most **11**.', {w: 590, size: 19, tone: 'red'}); g.say(on(s, 20.6), 320, 390, 'Only one way out: $\\ D=0$. **No other polynomial fits.**', {w: 590, size: 20, tone: 'green'});
  }],
  /* 11 */ [20, 'Step 2: 42 exact counts', (g, s) => {
    g.say(on(s, .3), 320, 38, 'So the formula is right for **all** sheets from 7 × 7 up.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 2), 320, 122, '$p_8=\\frac{1}{180}(m^6+n^6)-\\frac{1}{60}(m^5+n^5)+3(m^4n+mn^4)$\n$+\\frac{14}{3}(m^3n^2+m^2n^3)+\\ \\cdots\\ -56788$', {w: 610, size: 20, tone: 'green'});
    g.say(on(s, 6.4), 136, 220, 'total degree 6', {w: 200, size: 17.5, to: [196, 144], bend: -8}); g.say(on(s, 9), 410, 220, 'all later terms have total degree 5 or less', {w: 340, size: 17.5, to: [420, 170]});
    g.say(on(s, 12.4), 320, 294, 'A test: it predicts ' + spaced(p8(8, 14)).replace(/ /g, '\u202f') + ' patterns on 8 × 14 tiles.', {w: 580, size: 19}); g.say(on(s, 15.6), 320, 352, 'Counted exactly, which wasn’t used in the proof: the same number.', {w: 590, size: 19, tone: 'gold'});
  }],
  /* 12 */ [25, 'Step 3: squeeze the rest', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Now take away the easy patterns, with all dips on one edge.', {w: 610, size: 20, tone: 'bare'});
    g.say(on(s, 2), 320, 92, '$\\displaystyle4\\binom{m-2}{6}=\\frac{4}{720}\\,m^6+\\cdots=\\frac{1}{180}\\,m^6+\\cdots$', {w: 560, size: 20, tone: 'blue'}); g.say(on(s, 6), 320, 152, 'The $m^6$ and $n^6$ cancel. The rest, $A_8$, has total degree $5$.', {w: 590, size: 19, tone: 'gold'});
    g.say(on(s, 10), 320, 208, '$A_8=2R_{(1,7)}+2R_{(2,6)}+2R_{(3,5)}+R_{(4,4)}$', {w: 560, size: 20, tone: 'green'});
    const tot = 215820, L = 560; let x = 40; SPLIT.forEach(([a, b, v], i) => { const w = L * (a === b ? 1 : 2) * v / tot; g.fade(go(s, 13 + i * .5, 13.5 + i * .5), () => { g.box(x, 250, w, 40, ...HUES[i], 3, 1.6); if (w > 60) g.text(x + w / 2, 270, a === b ? 'R(4,4)' : '2 R(' + a + ',' + b + ')', 16); }); x += w; }); g.say(on(s, 13), 320, 312, 'the shares on a 7 × 7 sheet, where $R_{(1,7)}=0$', {tone: 'bare', size: 17, w: 500});
    g.say(on(s, 16.6), 320, 372, 'Every part is a count, so none is below zero. A part can’t grow faster than the whole: **each one has total degree at most 5**.', {w: 590, size: 18.5, tone: 'gold'});
  }],
  /* 13 */ [18, 'Step 3: squeeze the rest', (g, s) => {
    const Z = 58, x = 36, y = 86; PIC.forEach((r, i) => r.forEach((v, j) => { const k = kind(PIC, i, j), t = s > 5 && k; card(g, x + (j + .5) * Z, y + (i + .5) * Z, Z - 4, t ? (k > 0 ? 'y' : 'x') : v, ...(k ? (k > 0 ? [C.gold, C.brown] : [C.sky, C.blue]) : HUES[0]), C.ink, 25); }));
    g.say(on(s, .3), 320, 38, 'One detail matters: each part must be a polynomial by itself.', {w: 610, size: 20, tone: 'bare'});
    const a = DIPS.length, b = PIC.flatMap((r, i) => r.filter((_, j) => kind(PIC, i, j) > 0)).length;
    g.stack(s, [[2.4, 'Use the same column machine, with two kinds of marks.'], [5, '$x$ for every dip and $y$ for every peak', {tone: 'blue'}], [8.4, 'This pattern counts as $x^{' + a + '}y^{' + b + '}$, so it belongs to the split $(' + a + ',' + b + ')$.', {tone: 'gold'}], [12.5, 'Gupta’s argument then works for each split alone.', {tone: 'green'}]], {x: 512, top: 76, w: 236, gap: 13});
  }],
  /* 14 */ [27, 'Step 3: squeeze the rest', (g, s) => {
    const hue = q => q === 6 ? HUES[1] : q ? HUES[2] : HUES[0], W = [78, 72, 64, 58, 50, 44, 40]; DIFF.forEach((r, q) => r.forEach((v, i) => g.fade(go(s, 3.4 + q * 2 + i * .12, 3.8 + q * 2 + i * .12), () => { const X = 58 + q * 26 + i * 52 + 0, Y = 96 + q * 40; g.box(X - 25, Y - 14, 50, 28, ...hue(q), 5, 1.6); g.text(X, Y, v, 13.5); })));
    g.say(on(s, .3), 320, 38, 'Last job: narrow sheets, with 2 to 6 rows. Here is $A_8$ for 2 rows.', {w: 620, size: 19, tone: 'bare'});
    g.stack(s, [[2.4, 'The numbers for $n=7,\\dots,13$'], [5.4, 'Below, write the differences of neighbours. Then their differences …', {tone: 'blue'}], [10, 'Each step lowers the power by 1.'], [16.4, 'After six steps: $0$. So the power of $n$ was at most $5$.', {tone: 'gold'}], [21, 'The same happens for 3, 4, 5 and 6 rows. **Done!**', {tone: 'green'}]], {x: 526, top: 70, w: 212, gap: 9});
  }],
  /* 15 */ [24, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'This site counted all 77 numbers of the proof again with its own program.', 'green', ''], [5, 'The paper is a preprint, not refereed yet. Lean 4 confirms its argument, with Gupta’s results and the counts taken as given.', '', '!'], [10.4, 'Gupta’s own preprint of August 2026 proves the case $d=8$ too.', 'green', ''], [14, 'In November 2026 Gupta’s newer preprint proved total degree $d-2$ for **every** $d$.', 'gold', '!']].forEach(([a, t, tone, m], i) => { const y = 92 + i * 77; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 352, y, t, {w: 540, size: 18, tone}); });
    g.say(on(s, 19), 320, 400, 'Still open: a sharper limit for the corrections on narrow sheets.', {w: 620, size: 18.5, tone: 'green'});
  }]
]};
});
