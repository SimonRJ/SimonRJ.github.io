longFilms.add('opac-004-solution', K => {
const {mod, minus, span, sum, partitions, cutRuns, piles, tally, partitionCounts, C, go, mix, on, HUES} = K;
const crank = l => { const w = l.filter(v => v === 1).length; return w ? l.filter(v => v > w).length - w : l[0]; }, NINE = partitions(9).reduce((o, l) => (o[crank(l)] = (o[crank(l)] || 0) + 1, o), {}), F9 = {...NINE}; delete F9[9]; delete F9[-9]; F9[4]++; F9[-4]++;
const R9 = cutRuns(F9, 5), BIG = tally(44, 1), FIX = {...BIG}; for (const s of [1, -1]) { FIX[s * 44]--; FIX[s * 39]++; }
const END = span(13).map(k => BIG[k - 44]), LEFT = span(12).map(k => FIX[k - 44]), STEP = LEFT.map((v, i) => v - (LEFT[i - 1] || 0)), B = []; STEP.forEach((v, i) => B.push(v + (B[i - 5] || 0)));
const SQ = span(7).map(x => x * x % 7), X = r => 212 + r * 20;
const cells = (g, s, vals, from, gap, x0, y0, dx, look, size = 19) => vals.forEach((v, j) => g.fade(go(s, from + j * gap, from + .4 + j * gap), () => { const [f, e] = look(v, j); g.box(x0 + j * dx, y0, dx - 5, 34, f, e, 6, 1.8); g.text(x0 + j * dx + dx / 2 - 2.5, y0 + 17, minus(v), size); }));
return {name: 'Three times tables: the solution', poster: 12, logic: {F9, END, LEFT, STEP, B, SQ, BIG}, scenes: [
  /* 1 */ [18, 'The answer', (g, s) => {
    piles(g, F9, {cx: 212, dx: 20, h: 20, y: 322, every: 3, runs: R9, split: go(s, 1.4, 3.6), top: 84, rowGap: 38}); g.say(on(s, .2), 212, 38, 'Slide the two ends in. Does the pile always cut into runs?', {tone: 'bare', size: 18.5, w: 390});
    g.stack(s, [[3.4, '**Yes**, for runs of $5$, $7$ and $11$, at every size in the lists.', {tone: 'green'}], [7, 'Kathrin Bringmann, Kevin Gomez, Larry Rolen and Zack Tripp proved it in 2021. It came out in a journal in 2022.'], [12.4, 'Two things make it work: **equal hours**, and a pile shaped like a **hill**.', {tone: 'gold'}]]);
  }],
  /* 2 */ [21, 'Equal hours', (g, s) => {
    const k = go(s, 6, 8.4), rest = {...NINE}; delete rest[9]; delete rest[-9]; piles(g, rest, {cx: 212, dx: 20, h: 32, y: 250, every: 3, look: r => HUES[mod(r, 5)]}); [-1, 1].forEach(d => { const r = d * mix(9, 4, k); g.box(X(r) - 9, 250 - mix(0, NINE[4] * 32, k) - 31 - 50 * Math.sin(Math.PI * k), 18, 30, ...HUES[mod(d * 9, 5)], 4, 2.4); });
    span(5).forEach(h => g.fade(on(s, 2 + h * .3), () => { span(6).forEach(i => g.box(50 + h * 68 + i % 3 * 17, 304 + Math.floor(i / 3) * 17, 15, 15, ...HUES[h], 3, 1.5)); g.text(74 + h * 68, 356, '6', 20); })); g.say(on(s, .2), 212, 36, 'Why move by exactly five?', {tone: 'bare', size: 20.5, w: 390});
    g.stack(s, [[1.6, 'Colour the cranks in turn with five colours, one for each hour.', {tone: 'blue'}], [6, 'A jump of 5 lands on the **same colour**.', {tone: 'gold'}], [10, 'So every colour still has six blocks.'], [13.4, 'A run takes one block of each colour. Equal colours mean that nothing is left over.', {tone: 'green'}]]);
  }],
  /* 3 */ [25, 'Equal hours', (g, s) => {
    g.say(on(s, .2), 320, 34, 'Why are the hours always equal? Here is the case of **seven**.', {tone: 'bare', size: 20, w: 600});
    g.stack(s, [[1.6, 'There is one formula that holds the cranks of every size at once.', {tone: 'blue'}], [5, 'Test it with a number $z$ where $z^7=1$, but $z\\neq1$. The seven hours are equal when the result is $0$.'], [10.4, 'The formula becomes a sum of terms. A term is named by two whole numbers $i$ and $j$. It belongs to the size', {}], [14, '$\\dfrac{i(i+1)}2+\\dfrac{j(j+1)}2$, plus some sevens.', {tone: 'green', size: 21}], [18.6, 'We want to know: which terms land on a size $7n+5$?', {tone: 'gold', size: 20}]], {x: 320, w: 560, top: 64, bottom: 420, gap: 9});
  }],
  /* 4 */ [27, 'Equal hours', (g, s) => {
    g.say(on(s, .2), 320, 34, 'A lovely trick: turn the sizes into squares.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 1.6), 320, 88, '$8\\left(\\dfrac{i(i+1)}2+\\dfrac{j(j+1)}2\\right)+2=(2i+1)^2+(2j+1)^2$', {w: 600, size: 19.5, tone: 'green'}); g.say(on(s, 6), 320, 158, 'For a size with remainder $5$, the left side is $8\\times5+2=42$, and $42=6\\times7$.', {w: 600, size: 17.5}); 
    const x0 = 150, dx = 62; g.fade(on(s, 10), () => { g.text(78, 217, 'number', 16, C.soft); g.text(78, 259, 'its square', 16, C.soft); }); cells(g, s, span(7), 10, .15, x0, 200, dx, () => [C.paper, C.line]); cells(g, s, SQ, 11.4, .25, x0, 242, dx, v => v ? [C.mint, C.teal] : [C.gold, C.brown]);
    g.say(on(s, 14), 320, 306, 'Divided by $7$, squares only leave $0, 1, 2$ or $4$.', {w: 560, size: 18.5, tone: 'blue'}); g.say(on(s, 17.4), 320, 352, 'Two of them add up to $0$ or $7$ only as $0+0$.', {w: 560, size: 19.5, tone: 'gold'}); g.say(on(s, 21.4), 320, 398, 'So $7$ must divide both $2i+1$ and $2j+1$.', {w: 560, size: 19.5, tone: 'green'});
  }],
  /* 5 */ [23, 'Equal hours', (g, s) => {
    const cx = 172, cy = 214, r = 112; g.say(on(s, .2), 320, 34, 'What do those terms add up to?', {tone: 'bare', size: 21, w: 580}); g.disc(cx, cy, r, C.paper, C.line, 2.4); span(7).forEach(i => { const a = 2 * Math.PI * i / 7; g.fade(go(s, 2 + i * .5, 2.5 + i * .5), () => { g.arrow([cx, cy], [cx + r * Math.cos(a), cy - r * Math.sin(a)], HUES[i % 6][1], 4.5); }); });
    g.halo(on(s, 9), cx, cy, 14, s); g.stack(s, [[1.4, 'Each term carries a list of neighbouring powers of $z$, as many as $2i+1$.', {tone: 'blue'}], [6, 'If $7$ divides $2i+1$, the list goes round the circle in full turns.'], [9.4, 'The seven arrows pull equally in all directions. Their sum is $0$.', {tone: 'gold'}], [14, 'So every term on a size $7n+5$ is $0$. The seven hours are equal.', {tone: 'green'}]], {x: 474, w: 290, top: 64});
    g.say(on(s, 18.4), 320, 392, 'A similar trick does $5$. For $11$ it needs a deeper formula, called Winquist’s identity.', {w: 610, size: 17.5});
  }],
  /* 6 */ [22, 'A hill', (g, s) => {
    const k = go(s, .6, 3); for (let r = -44; r <= 44; r++) { const v = 240 * (BIG[r] || 0) / BIG[0] * go(k * 1.7 - Math.abs(r) / 63, 0, 1); if (v > .2) g.box(212 + r * 4.4 - 2, 320 - v, 4, v, C.teal, null, 0); } g.line([[14, 320], [410, 320]], C.line, 2.5); g.text(212, 344, 'size 44', 19); [-44, 44].forEach(r => g.halo(on(s, 9), 212 + r * 4.4, 316, 9, s)); g.say(on(s, .2), 212, 36, 'Now the shape of the pile.', {tone: 'bare', size: 20.5, w: 390});
    g.stack(s, [[1.6, 'Ji and Zang proved that from size $44$ on, the pile is almost a perfect **hill**.', {tone: 'green'}], [5.4, 'Walk out from the middle and you never go up.'], [9, 'There is one exception: the lonely block at each tip.', {tone: 'red'}], [13, 'Those are the two blocks that Stanton moves!', {tone: 'gold'}], [16.6, 'So is the repaired pile a true hill?']]);
  }],
  /* 7 */ [27, 'A hill', (g, s) => {
    const x0 = 76, dx = 43, H = 5.2, y = 290; g.say(on(s, .2), 320, 34, 'Zoom in on the left tip of size 44.', {tone: 'bare', size: 21, w: 580}); const k = go(s, 7, 9); END.forEach((v, i) => { g.fade(go(s, 1 + i * .15, 1.4 + i * .15), () => { if (v && i) g.box(x0 + i * dx, y - v * H, dx - 5, v * H, C.mint, C.teal, 3, 1.8); g.text(x0 + i * dx + 19, y + 16, minus(i - 44), 15, C.soft, 'center', 500); if (v || i !== 0) g.text(x0 + i * dx + 19, y - (i ? v * H : H) - (i === 5 && k > .9 ? 18 : 12), i === 0 && k > .02 ? '' : v + (i === 5 && k > .9 ? 1 : 0), 16, i === 5 && k > .9 ? C.brown : C.ink); }); });
    const bx = mix(x0, x0 + 5 * dx, k), by = mix(y, y - END[5] * H, k); g.box(bx, by - H - 70 * Math.sin(Math.PI * k), dx - 5, H, C.gold, C.brown, 1, 1.6);
    g.say(on(s, 2.6), 320, 92, 'Near the tip the heights are $1,0,1,1,2,2,4,4,7,8,12,14,21$.', {w: 580, tone: 'blue'}); g.say(on(s, 7), 230, 160, 'With $5$, the block lands on a pile of $2$. It becomes $3$. The next is $4$.', {w: 330, tone: 'gold'});
    g.say(on(s, 12.4), 320, 354, 'With $7$: a pile of $4$ becomes $5$, and next comes $7$. With $11$: $14$ becomes $15$, and next comes $21$.', {w: 600, size: 17.5}); g.say(on(s, 18.4), 320, 408, 'There is always room. So the repaired pile is a **true hill**.', {w: 580, size: 19.5, tone: 'green'});
  }],
  /* 8 */ [23, 'Only plus signs', (g, s) => {
    g.say(on(s, .2), 320, 34, 'A hill with equal hours has only plus signs. Here is why.', {tone: 'bare', size: 20, w: 600}); const X0 = m => 320 + (m + .5) * 44; g.fade(on(s, 2.4), () => span(13).forEach(i => g.text(X0(i - 6.5), 170, ['m−5', '', '', '', '', 'm', '', '', '', '', '', '', ''][i - 1] || '', 16, C.soft))); [[-5.5, 0], [-.5, 1]].forEach(([a, q]) => g.fade(on(s, 2.4 + q * 2), () => span(5).forEach(i => g.box(X0(a + i) - 19, 116, 38, 32, ...HUES[q + 1], 5, 2))));
    g.stack(s, [[2.4, 'Let $b_m$ be the number of runs that start at crank $m$. A run is five blocks long.', {tone: 'blue'}], [6.4, 'Step up to $m$: the runs from $m-5$ have just ended, and new ones start.'], [10.4, '$b_m=b_{m-5}+(c_m-c_{m-1})$', {tone: 'green', size: 23}], [13.4, '$c_m$ is the height of the pile at $m$. The bracket is the **step up**.'], [17.4, 'On the way up a hill, no step is negative. So no $b_m$ is negative.', {tone: 'gold'}]], {x: 320, w: 560, top: 188, bottom: 424, gap: 8});
  }],
  /* 9 */ [27, 'Only plus signs', (g, s) => {
    const x0 = 100, dx = 44; g.say(on(s, .2), 320, 34, 'Real numbers: the left tip of size 44, after the move by 5.', {tone: 'bare', size: 19.5, w: 600}); LEFT.forEach((_, i) => g.text(x0 + i * dx + 19.5, 78, minus(i - 44), 14.5, C.soft, 'center', 500)); [['height', 94, 1], ['step up', 136, 4.6], ['starts', 178, 10]].forEach(([t, y, a]) => g.fade(on(s, a), () => g.text(52, y + 17, t, 16)));
    cells(g, s, LEFT, 1, .12, x0, 94, dx, () => [C.mint, C.teal], 17); cells(g, s, STEP, 4.6, .2, x0, 136, dx, v => v ? [C.gold, C.brown] : [C.paper, C.line], 17); cells(g, s, B, 10, .6, x0, 178, dx, v => v ? [C.sky, C.blue] : [C.paper, C.line], 17); [2, 4, 5, 6].forEach((i, q) => g.hop([x0 + i * dx + 19, 216], [x0 + (i + 5) * dx + 19, 216], -14 - q * 4, go(s, 17.4 + q * .5, 18 + q * .5), C.blue, 2.6));
    g.say(on(s, 10), 320, 290, 'starts = starts five places back + step up', {w: 560, tone: 'blue', size: 19}); g.say(on(s, 19), 320, 340, 'Look at $-33$: $1$ start five places back, and a step up of $2$. That makes $3$.', {w: 610, size: 17.5}); g.say(on(s, 23), 320, 394, 'All plus signs, right up to the middle.', {w: 560, size: 20, tone: 'green'});
  }],
  /* 10 */ [18, 'Only plus signs', (g, s) => {
    piles(g, F9, {cx: 212, dx: 20, h: 20, y: 318, every: 3, runs: R9, split: 1, top: 72, rowGap: 38}); g.line([[212, 60], [212, 324]], C.rust, 2.6, [7, 6]); R9.forEach((r, i) => g.fade(on(s, 2.6 + i * .3), () => g.disc(X(r[0][0]), 72 + i * 38 + 10, 5, C.ink))); g.say(on(s, .2), 212, 34, 'And the other half?', {tone: 'bare', size: 20.5, w: 390});
    g.stack(s, [[.8, 'The pile is the same on both sides of the middle.'], [3.4, 'So each run has a mirror twin. For runs of five, a start at $m$ goes with $-4-m$.', {tone: 'blue'}], [8, '$b_m=b_{-4-m}$', {tone: 'green', size: 22}], [10.4, '$-7$ goes with $3$.\n$-5$ goes with $1$.\n$-3$ goes with $-1$.'], [13.6, 'No minus signs anywhere.', {tone: 'gold'}]]);
  }],
  /* 11 */ [20, 'What we know now', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Putting it together', {tone: 'big', size: 23, w: 500}); ['The hours are equal for $5$, $7$ and $11$.', 'The move keeps every block at its hour.', 'After the move, the pile is a true hill.', 'So the starts are all plus signs.'].forEach((t, i) => { const y = 92 + i * 50; g.fade(on(s, 1 + i * 2), () => { g.disc(94, y, 18, C.mint, C.teal, 2.6); g.tick(94, y, 8.5); }); g.say(on(s, 1 + i * 2), 340, y, t, {w: 440, size: 18.5}); });
    g.say(on(s, 9.6), 320, 306, 'The hill is known from size 44 on. The smaller sizes can be checked one by one.', {w: 580, tone: 'blue', size: 17.5}); g.say(on(s, 13.6), 320, 376, 'So Stanton’s conjecture is true, for all three clocks and **every** size.', {w: 540, size: 20, tone: 'green'});
  }],
  /* 12 */ [21, 'What we know now', (g, s) => {
    piles(g, F9, {cx: 212, dx: 20, h: 20, y: 322, every: 3, runs: R9, split: 1, top: 84, rowGap: 38}); g.say(on(s, .2), 212, 38, 'Why it was worth doing', {tone: 'big', size: 22, w: 400}); g.stack(s, [[1.4, 'One idea did it all: a **hill** with **equal hours** always cuts into runs.', {tone: 'green'}], [6, 'The authors used it for whole families of scores like the crank.', {tone: 'blue'}], [10.4, 'The proof counts the runs. It doesn’t choose which partitions go together.', {tone: 'gold'}], [15, 'For that you need a rule that works shape by shape.']]);
  }]
]};
});
