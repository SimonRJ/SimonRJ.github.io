longFilms.add('opac-003-problem', K => {
const {mod, minus, span, sum, partitions, cutRuns, piles, C, go, mix, on, spot, centred, shape, years, HUES} = K;
const rank = l => l[0] - l.length, crank = l => { const w = l.filter(v => v === 1).length; return w ? l.filter(v => v > w).length - w : l[0]; };
const tallyOf = (n, f) => partitions(n).reduce((o, l) => (o[f(l)] = (o[f(l)] || 0) + 1, o), {}), NINE = tallyOf(9, crank), F14 = tallyOf(14, crank), RUNS = cutRuns(NINE, 5, 2), R14 = cutRuns(F14, 5, 2), SIX = partitions(6), FOUR = [...partitions(4)].sort((a, b) => crank(a) - crank(b)), SHOW = [4, 2, 1, 1, 1], YEARS = ['1919', '1944', '1988', '2019'];
const X = r => 212 + r * 20;
// Eleven places on a circle, and the partitions of 6 put at their places by a score.
const ring11 = (g, k, f, cx, cy, r) => { const seen = {}; g.fade(k, () => { g.disc(cx, cy, r, C.paper, C.line, 2.4); span(11).forEach(h => { const n = SIX.filter(l => mod(f(l), 11) === h).length, [x, y] = spot(cx, cy, r, h, 11); g.disc(x, y, 14, n === 1 ? C.mint : n ? C.gold : C.blush, n === 1 ? C.teal : n ? C.brown : C.red, 2); g.text(x, y, h, 15); }); SIX.forEach(l => { const h = mod(f(l), 11), n = seen[h] = (seen[h] ?? -1) + 1; centred(g, l, ...spot(cx, cy, r + 37 + n * 38, h, 11), 6); }); }); };
return {name: 'The crank: the problem', poster: 158, logic: {NINE, F14, r9: RUNS.map(r => r[0][0]), r14: R14.map(r => r[0][0]), SHOW: [SHOW, crank(SHOW)], FOUR: FOUR.map(l => [l, crank(l)]), SIX: SIX.map(l => [l, rank(l), crank(l)])}, scenes: [
  /* 1 */ [18, 'A missing score', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .2), 320, 36, 'Count the ways to split a number into whole parts.', {tone: 'bare', size: 21, w: 600});
    [['5', ['p(4)=5', 'p(9)=30', 'p(14)=135']], ['7', ['p(5)=7', 'p(12)=77', 'p(19)=490']], ['11', ['p(6)=11', 'p(17)=297', 'p(28)=3718']]].forEach(([t, v], i) => { const y = 104 + i * 62, a = 2 + i * 3; g.fade(on(s, a), () => { g.disc(66, y, 24, HUES[i][0], HUES[i][1], 3); g.text(66, y, t, 22); }); v.forEach((q, j) => g.say(on(s, a + .4 + j * .5), 190 + j * 160, y, '$' + q + '$', {size: 21, tone: ['green', 'gold', 'blue'][i]})); });
    g.say(on(s, 12), 320, 306, 'In 1919 Ramanujan showed that these patterns of $5$, $7$ and $11$ go on for ever.', {w: 540, size: 19.5}); g.say(on(s, 15), 320, 358, 'But **why** do they divide so neatly?', {w: 540, tone: 'bare', size: 19.5});
  }],
  /* 2 */ [24, 'A missing score', (g, s) => {
    ring11(g, on(s, 6), rank, 200, 222, 92); g.say(on(s, .2, 6), 200, 200, 'If you could sort the shapes into five equal groups, or seven, or eleven, you would **see** it.', {w: 330, size: 20});
    g.stack(s, [[2.6, 'In 1944 Freeman Dyson used a score, the **rank**: the longest row minus the number of rows.', {tone: 'blue'}], [6.4, 'It works for $5$ and $7$. Here it is for $11$, with the 11 partitions of 6.'], [11, 'Places $1$ and $10$ get **two** shapes.', {tone: 'gold'}], [14.4, 'Places $4$ and $7$ get **none**.', {tone: 'red'}], [18, 'So the rank fails at $11$.']]);
  }],
  /* 3 */ [18, 'A missing score', (g, s) => {
    years(g, 1, YEARS, s < 9 ? 1 : 2); g.fade(on(s, .3), () => { g.box(235, 72, 170, 104, C.sand, C.rust, 16, 3); g.text(320, s < 9 ? 114 : 124, s < 9 ? '?' : 'crank', s < 9 ? 64 : 34, C.brown); g.text(320, 158, 'crank'.repeat(+(s < 9)), 20, C.brown); });
    g.say(on(s, .3), 320, 42, 'Dyson was sure that a better score had to exist.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 3.4), 320, 222, 'He even named it before anyone had found it: the **crank**.', {w: 520, size: 20, tone: 'gold'});
    g.say(on(s, 9), 320, 296, '**George Andrews and Frank Garvan** found it in 1988, 44 years later.', {w: 520, size: 20, tone: 'green'}); g.say(on(s, 13), 320, 352, 'One score that works for $5$, $7$ and $11$.', {w: 520, tone: 'bare', size: 19});
  }],
  /* 4 */ [26, 'What the crank is', (g, s) => {
    const x = 60, y = 84, z = 44; shape(g, SHOW, x, y, z); if (s > 3) g.fade(on(s, 3), () => span(3).forEach(i => g.box(x + .5, y + (i + 2) * z + .5, z - 1, z - 1, C.gold, C.brown, 4, 2))); if (s > 9) g.fade(on(s, 9), () => shape(g, [4], x, y, z, C.sky, C.blue));
    g.say(on(s, .2), 212, 42, 'Take $4+2+1+1+1$, a partition of 9.', {tone: 'bare', size: 20, w: 400}); g.glow(on(s, 3, 9), x, y + 2 * z, z, 3 * z, s); g.glow(on(s, 9, 14), x, y, 4 * z, z, s, C.blue);
    g.say(on(s, 3), 214, 254, 'First count the **ones**: $\\omega=3$', {tone: 'gold', w: 180, to: [x + z + 6, 238]}); g.say(on(s, 9), 262, 164, '$\\mu=1$', {tone: 'blue', size: 21, to: [240, 122]});
    g.stack(s, [[9.2, 'Now count the rows that are **longer than** $\\omega=3$. Only the row of 4 is.', {tone: 'blue'}], [14, 'Take one from the other:'], [15.4, '$\\operatorname{crank}=\\mu-\\omega$\n$=1-3=-2$', {tone: 'green', size: 21}], [20, '$\\omega$ is omega and $\\mu$ is mu, two Greek letters.', {size: 17}]]);
  }],
  /* 5 */ [18, 'What the crank is', (g, s) => {
    shape(g, [5, 4], 60, 100, 44); g.say(on(s, .2), 212, 44, 'What if there are no ones?', {tone: 'bare', size: 21, w: 400}); g.span(on(s, 2.4), [60, 86], [280, 86]); g.say(on(s, 2.4), 340, 122, 'crank $=5$', {tone: 'gold', size: 20, to: [286, 122]});
    g.say(on(s, 2.8), 170, 220, 'Then the crank is just the longest row.', {w: 300}); g.say(on(s, 6.4), 320, 306, '$\\operatorname{crank}(\\lambda)=\\begin{cases}\\lambda_1 & \\text{if there are no ones}\\\\ \\mu(\\lambda)-\\omega(\\lambda) & \\text{if there are }\\omega(\\lambda)>0\\text{ ones}\\end{cases}$', {w: 600, size: 20, tone: 'green'});
    g.say(on(s, 11), 320, 386, 'It looks strange. But this is the score that makes all three patterns work.', {w: 600, tone: 'bare', size: 18.5});
  }],
  /* 6 */ [22, 'Steps of two', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Try it on the five partitions of 4.', {tone: 'bare', size: 21, w: 560}); FOUR.forEach((l, i) => { const x = 80 + i * 120, k = go(s, 1 + i * 1.3, 1.5 + i * 1.3); g.fade(k, () => centred(g, l, x, 118, 20, C.mint, C.teal)); g.say(k, x, 186, '$' + crank(l) + '$', {tone: 'gold', size: 21}); });
    [0, 1, 2, 3].forEach(i => { g.hop([98 + i * 120, 204], [182 + i * 120, 204], -16, go(s, 8.4 + i * .3, 9 + i * .3), C.rust, 3); g.fade(on(s, 9 + i * .3), () => g.text(140 + i * 120, 250, '+2', 18, C.brown)); });
    g.say(on(s, 8.2), 320, 284, 'Five cranks, each **two steps** from the next.', {w: 500, size: 20}); g.say(on(s, 12.4), 320, 334, '$\\operatorname{crank}_4(z)=z^{-4}+z^{-2}+1+z^2+z^4$', {w: 560, size: 21, tone: 'green'}); g.say(on(s, 16.6), 320, 386, '$=z^{-4}\\,(1+z^2+z^4+z^6+z^8)$', {w: 560, size: 21, tone: 'green'});
  }],
  /* 7 */ [21, 'Steps of two', (g, s) => {
    piles(g, NINE, {cx: 212, dx: 20, h: 36, y: 320, every: 3, k: (a, b) => go(s, 1 + (a + 9) * .22, 1.4 + (a + 9) * .22)}); g.say(on(s, .2), 212, 40, 'Now size 9. A block for each of its 30 partitions, piled by crank.', {tone: 'bare', size: 19, w: 390}); g.text(212, 366, 'crank', 17, C.soft, 'center', 500); g.glow(on(s, 5.6, 14), X(-3) - 11, 320 - 110, 22, 110, s);
    g.stack(s, [[5.6, 'Three partitions have crank $-3$:\n$M(-3,9)=3$', {tone: 'gold'}], [9, '$M(m,n)$ counts the partitions of $n$ with crank $m$.', {tone: 'blue'}], [13, 'As one line of algebra: $\\operatorname{crank}_n(z)$ is the sum of all $M(m,n)\\,z^m$.', {tone: 'green'}], [17, 'The pile looks jagged. It goes up and down.']]);
  }],
  /* 8 */ [25, 'Steps of two', (g, s) => {
    const n = Math.max(0, Math.min(6, Math.floor((s - 3) / 1.4) + 1)), k = go(s, 12.4, 14.4); piles(g, NINE, {cx: 212, dx: 20, h: mix(36, 24, k), y: 320, every: 3, runs: RUNS, split: k, top: 74, rowGap: 39});
    if (k === 0) RUNS.forEach((run, r) => { if (r >= n) run.forEach(([a, l]) => g.box(X(a) - 9, 320 - l * 36 - 35, 18, 34, C.mint, C.teal, 4, 1.6)); }); g.say(on(s, .2), 212, 38, 'Can we cut it into runs of five, going up in twos?', {tone: 'bare', size: 18.5, w: 400});
    g.stack(s, [[.8, 'Start at the far left. Take a block, skip one place, take the next …', {}], [3, 'run $' + Math.max(1, n) + '$ of $6$', {tone: 'gold', size: 20, until: 12.2}], [12.8, '**Six runs**, and nothing is left over: $6\\times5=30$.', {tone: 'green'}], [16, 'They start at $-9,-6,-5,-3,-2$ and $1$.'], [19.4, 'The jagged pile was made of neat runs all along.', {tone: 'gold'}]]);
  }],
  /* 9 */ [20, 'Steps of two', (g, s) => {
    piles(g, NINE, {cx: 212, dx: 20, h: 18, y: 300, every: 3, runs: RUNS, split: 1, top: 70, rowGap: 36}); RUNS.forEach((r, i) => g.fade(on(s, 1.6 + i * .6), () => g.disc(X(r[0][0]), 70 + i * 36 + 9, 5, C.ink))); g.say(on(s, .2), 212, 36, 'Say the same thing in algebra.', {tone: 'bare', size: 20, w: 390});
    g.stack(s, [[1.6, 'A run that starts at $k$ is\n$z^k(1{+}z^2{+}z^4{+}z^6{+}z^8)$.', {tone: 'blue', size: 16.5, w: 224}], [6.6, 'So divide by the bracket. What is left is the list of **starts**.'], [11, 'Every start has a $+$ sign. There are no minus signs.', {tone: 'gold'}]]);
    g.say(on(s, 8.6), 320, 378, '$\\dfrac{\\operatorname{crank}_9(z)}{1+z^2+z^4+z^6+z^8}=z^{-9}+z^{-6}+z^{-5}+z^{-3}+z^{-2}+z$', {w: 620, size: 19, tone: 'green'});
  }],
  /* 10 */ [26, 'The hidden factor', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Why is it a surprise? Look inside the bracket.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 1.6), 320, 90, '$1+z^2+z^4+z^6+z^8=(1+z+z^2+z^3+z^4)\\,(1-z+z^2-z^3+z^4)$', {w: 630, size: 18.5, tone: 'green'});
    g.say(on(s, 5), 320, 156, 'The first factor was expected. It says that the five hours of a clock get **equally many** cranks.', {w: 540, tone: 'gold', to: [390, 112]}); g.say(on(s, 10), 320, 226, 'The second factor was **hidden**. With it, the even cranks and the odd cranks are each shared out equally.', {w: 540, tone: 'blue'});
    [['even cranks', 0, 2], ['odd cranks', 1, 4]].forEach(([t, p, n], q) => g.fade(on(s, 13.4 + q * 2.4), () => { g.text(90, 288 + q * 58, t, 17); span(5).forEach(h => { const c = sum(Object.keys(NINE).filter(m => mod(+m, 10) === p + 2 * h).map(m => NINE[m])); span(c).forEach(i => g.box(168 + h * 92 + i * 18, 278 + q * 58, 16, 20, ...HUES[h], 3, 1.6)); }); })); g.say(on(s, 19.4), 320, 392, 'Size 9: two of each colour for the even cranks, four for the odd ones.', {w: 600, tone: 'bare'});
  }],
  /* 11 */ [19, 'Stanton’s question', (g, s) => {
    years(g, 1, YEARS, 3); g.say(on(s, .2), 320, 40, 'In 2019 Dennis Stanton asked if this **never fails**.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 2.8), 320, 108, '$\\operatorname{crank}_{5n+4}(z)=(1+z^2+z^4+z^6+z^8)\\;P_n(z)$', {w: 560, size: 23, tone: 'green'});
    g.say(on(s, 6), 320, 178, 'for the sizes $4, 9, 14, 19,\\dots$, where $P_n(z)$ is the list of starts.', {w: 580, tone: 'bare', size: 19}); g.say(on(s, 9), 320, 226, 'Conjecture: no number in $P_n(z)$ is ever **negative**.', {w: 480, size: 20, tone: 'gold'}); g.say(on(s, 13), 320, 318, 'So every pile should cut into runs of five that go up in twos. It is OPAC-003 on the list of Open Problems in Algebraic Combinatorics.', {w: 540});
  }],
  /* 12 */ [19, 'Stanton’s question', (g, s) => {
    const k = go(s, 4, 6.6); piles(g, F14, {cx: 212, dx: 13.2, h: mix(20, 11, k), y: 350, runs: R14, split: k, top: 44, rowGap: 11, every: 4, size: 15}); g.stack(s, [[.4, 'Size 14 has $135$ partitions.'], [4, 'They cut into **27 runs**: $27\\times5=135$.', {tone: 'green'}], [8, 'It works again, though the pile is much bigger.'], [11.4, 'Frank Garvan checked every size up to 1000 by computer. It never failed.', {tone: 'gold'}]]);
  }],
  /* 13 */ [20, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Couldn’t it just be a rule of algebra?', {tone: 'big', size: 23, w: 580}); g.say(on(s, 2.4), 320, 96, 'No. Exact division can bring in minus signs, even when you start with plus signs only:', {w: 540, tone: 'bare', size: 19});
    g.say(on(s, 5.4), 320, 168, '$\\dfrac{1+z^5}{1+z}=1{\\color{#c0501f}-z}+z^2{\\color{#c0501f}-z^3}+z^4$', {w: 520, size: 23, tone: 'red'}); g.say(on(s, 9), 320, 250, 'So something about the **shape** of the crank pile must keep the minus signs away.', {w: 500, size: 19.5, tone: 'gold'}); g.say(on(s, 13), 320, 336, 'And it has to be a reason for every size at once. No list of checks is long enough.', {w: 500, size: 19.5});
  }],
  /* 14 */ [17, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 34, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); piles(g, NINE, {cx: 212, dx: 20, h: 18, y: 310, every: 3, runs: RUNS, split: go(s, 2, 4), top: 74, rowGap: 37}); g.stack(s, [[1, 'Pile the partitions of $4,9,14,\\dots$ up by their crank.'], [4.4, 'Does the pile always cut into runs of five, going up in twos?', {tone: 'gold'}]], {top: 64});
    g.say(on(s, 8), 320, 384, 'Yes. Kathrin Bringmann, Kevin Gomez, Larry Rolen and Zack Tripp proved it. **The next film shows how.**', {w: 540, size: 19, tone: 'green'});
  }]
]};
});
