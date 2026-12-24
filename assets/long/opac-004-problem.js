longFilms.add('opac-004-problem', K => {
const {mod, minus, span, sum, partitions, cutRuns, piles, C, go, mix, on, spot, centred, shape, years, HUES} = K;
const crank = l => { const w = l.filter(v => v === 1).length; return w ? l.filter(v => v > w).length - w : l[0]; }, tallyOf = n => partitions(n).reduce((o, l) => (o[crank(l)] = (o[crank(l)] || 0) + 1, o), {});
const move = (n, a) => { const t = {...tallyOf(n)}; for (const s of [1, -1]) { if (!--t[s * n]) delete t[s * n]; t[s * (n - a)] = (t[s * (n - a)] || 0) + 1; } return t; };
const NINE = tallyOf(9), F9 = move(9, 5), F12 = move(12, 7), F17 = move(17, 11), R9 = cutRuns(F9, 5), R12 = cutRuns(F12, 7), R17 = cutRuns(F17, 11), SIX = [...partitions(6)].sort((a, b) => crank(a) - crank(b)), FOUR = [...partitions(4)].sort((a, b) => crank(a) - crank(b)), YEARS = ['1919', '1944', '1988', '2019'], X = r => 212 + r * 20;
const starts = R => R.map(r => r[0][0]);
return {name: 'Three times tables: the problem', poster: 190, logic: {NINE, F9, F12, F17, r9: starts(R9), r12: starts(R12), r17: starts(R17), SIX: SIX.map(l => [l, crank(l)]), FOUR: FOUR.map(l => [l, crank(l)])}, scenes: [
  /* 1 */ [18, 'Three patterns', (g, s) => {
    years(g, on(s, .2), YEARS, 0); g.say(on(s, .2), 320, 36, 'How many ways are there to split a number into whole parts?', {tone: 'bare', size: 20, w: 610});
    [['5', '4, 9, 14, 19, …', '5, 30, 135, 490, …'], ['7', '5, 12, 19, 26, …', '7, 77, 490, 2436, …'], ['11', '6, 17, 28, 39, …', '11, 297, 3718, 31185, …']].forEach(([t, a, b], i) => g.fade(on(s, 2 + i * 3), () => { const y = 108 + i * 62; g.disc(62, y, 24, HUES[i][0], HUES[i][1], 3); g.text(62, y, t, 22); g.text(200, y, 'sizes ' + a, 18, C.soft); g.arrow([306, y], [342, y], C.rust, 3.5); g.text(482, y, b, 20); }));
    g.say(on(s, 11), 320, 304, 'Each row stays in one times table for ever. Srinivasa Ramanujan found this in 1919.', {w: 540, size: 19.5, tone: 'gold'}); g.say(on(s, 15), 320, 356, 'Can one idea explain all three?', {tone: 'bare', size: 19.5, w: 500});
  }],
  /* 2 */ [22, 'Three patterns', (g, s) => {
    const L = [2, 1, 1]; shape(g, L, 60, 92, 48); g.say(on(s, .2), 212, 40, 'The **crank** of a partition', {tone: 'big', size: 23, w: 400}); g.fade(on(s, 2.4), () => [1, 2].forEach(i => g.box(60.5, 92.5 + i * 48, 47, 47, C.gold, C.brown, 4, 2)));
    g.say(on(s, 2.4), 236, 192, 'ones: $\\omega=2$', {tone: 'gold', to: [116, 188]}); g.say(on(s, 6), 252, 116, 'rows longer than 2: $\\mu=0$', {tone: 'blue', w: 150}); g.say(on(s, 9.4), 212, 290, '$\\operatorname{crank}=\\mu-\\omega=0-2=-2$', {size: 21, tone: 'green', w: 380}); g.say(on(s, 13), 212, 356, 'With no ones, the crank is just the longest row.', {w: 380});
    g.stack(s, [[.8, 'In 1944 Freeman Dyson guessed that a score with this name must exist.'], [5, 'George Andrews and Frank Garvan found it in 1988.', {tone: 'green'}], [16, 'Give each partition its crank. Then put it on a clock.', {tone: 'gold'}]]);
  }],
  /* 3 */ [23, 'Three patterns', (g, s) => {
    const cx = 200, cy = 214, r = 104; g.disc(cx, cy, r, C.paper, C.line, 2.4); span(11).forEach(h => { const l = SIX.find(l => mod(crank(l), 11) === h), k = go(s, 2 + h * .8, 2.4 + h * .8); g.disc(...spot(cx, cy, r, h, 11), 15, k > .5 ? C.mint : C.paper, k > .5 ? C.teal : C.line, 2); g.text(...spot(cx, cy, r, h, 11), h, 16); g.fade(k, () => { centred(g, l, ...spot(cx, cy, r + 42, h, 11), 7.5); }); });
    g.fade(on(s, .2), () => { g.text(200, 202, '11 hours,', 17, C.soft); g.text(200, 226, '11 partitions of 6', 17, C.soft); }); g.stack(s, [[.8, 'Size 6 on a clock with **eleven** hours.', {tone: 'blue'}], [11, 'Every hour gets exactly one shape. A perfect share!', {tone: 'gold'}], [14.4, 'A crank below zero counts backwards: $-2$ is hour $9$.'], [18.4, 'The older score, the rank, fails here.']]);
  }],
  /* 4 */ [20, 'Three patterns', (g, s) => {
    g.say(on(s, .2), 320, 38, 'The same score shares fairly on all three clocks, for every size in the lists.', {tone: 'bare', size: 19.5, w: 580}); [[5, [6, 6, 6, 6, 6], 'size 9'], [7, Array(7).fill(11), 'size 12'], [11, Array(11).fill(27), 'size 17']].forEach(([m, v, t], i) => { const cx = 110 + i * 210, cy = 188; g.fade(on(s, 1.6 + i * 2.2), () => { g.disc(cx, cy, 66, C.paper, C.line, 2.4); span(m).forEach(h => { const [x, y] = spot(cx, cy, 66, h, m); g.disc(x, y, 15, ...HUES[i], 2); g.text(x, y, v[h], 15); }); g.text(cx, cy - 8, m + ' hours', 16, C.soft); g.text(cx, cy + 14, t, 15, C.soft, 'center', 500); }); });
    g.say(on(s, 9), 320, 306, '$30=5\\times6\\qquad77=7\\times11\\qquad297=11\\times27$', {w: 580, size: 21, tone: 'green'}); g.say(on(s, 13), 320, 376, 'So the crank explains why the numbers of partitions divide by $5$, $7$ and $11$.', {w: 540, size: 19.5, tone: 'gold'});
  }],
  /* 5 */ [23, 'Two lonely blocks', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Equal hours can be written in algebra.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 1.6), 320, 92, '$\\operatorname{crank}_4(z)=z^{-4}+z^{-2}+1+z^2+z^4$', {w: 560, size: 21, tone: 'green'}); g.say(on(s, 4), 320, 146, 'One power of $z$ for each partition of 4. The power is the crank.', {w: 580, tone: 'blue'});
    g.say(on(s, 8), 320, 208, 'The five hours are equal **exactly when** you can divide by $1+z+z^2+z^3+z^4$.', {w: 540, size: 19}); g.say(on(s, 12.4), 320, 288, '$\\dfrac{\\operatorname{crank}_4(z)}{1+z+z^2+z^3+z^4}=z^{-4}{\\color{#c0501f}-z^{-3}}+z^{-2}{\\color{#c0501f}-z^{-1}}+1$', {w: 600, size: 20, tone: 'red'}); g.say(on(s, 17), 320, 376, 'It divides. But two **minus** signs turn up. What would $-1$ runs of blocks be?', {w: 540, size: 19.5, tone: 'gold'});
  }],
  /* 6 */ [21, 'Two lonely blocks', (g, s) => {
    piles(g, NINE, {cx: 212, dx: 20, h: 36, y: 320, every: 3, look: r => Math.abs(r) === 9 ? HUES[1] : HUES[0]}); [-9, 9].forEach(r => g.halo(on(s, 5, 9), X(r), 302, 21, s)); g.say(on(s, .2), 212, 40, 'The 30 partitions of 9, piled up by crank.', {tone: 'bare', size: 19.5, w: 390});
    [-8, 8].forEach(r => g.fade(on(s, 9), () => { g.box(X(r) - 9, 285, 18, 34, null, C.red, 4, 2); }));
    g.stack(s, [[1.6, 'We would like runs of five neighbours, with nothing left over.', {tone: 'blue'}], [5, 'But two blocks stand alone at the ends: $9$ itself, and $1+1+\\cdots+1$.', {tone: 'gold'}], [9, 'No partition of $n$ has crank $n-1$. So there is always a **gap**.', {tone: 'red'}], [14, 'A run can’t jump over a gap. That is where the minus signs come from.']]);
  }],
  /* 7 */ [23, 'Stanton’s move', (g, s) => {
    const k = go(s, 5, 7.4), U = v => 320 + v * 58; g.say(on(s, .2), 320, 38, 'Dennis Stanton’s idea: slide the two end blocks inwards.', {tone: 'bare', size: 21, w: 600}); g.line([[60, 178], [580, 178]], C.line, 3); span(9).forEach(i => g.text(U(i - 4), 200, minus(i - 4), 18, C.soft)); [-2, 0, 2].forEach(v => g.box(U(v) - 20, 134, 40, 40, C.mint, C.teal, 6, 2.2)); [-1, 1].forEach(d => { const x = U(d * mix(4, -1, k)); g.box(x - 20, 134 - 58 * Math.sin(Math.PI * k), 40, 40, C.gold, C.brown, 6, 2.4); });
    g.say(on(s, 1.8), 320, 244, 'Size 4 has cranks $-4,-2,0,2$ and $4$.', {w: 460}); g.say(on(s, 5), 320, 292, 'Move each end block in by **five** places: $4\\to-1$ and $-4\\to1$.', {w: 580, tone: 'gold'}); g.say(on(s, 9.6), 320, 340, 'Now they are $-2,-1,0,1,2$. That is one perfect run!', {w: 560, tone: 'green', size: 19.5}); g.say(on(s, 14.4), 320, 394, 'Five places on a five-hour clock is one full turn. So the hours don’t change.', {w: 610, tone: 'blue', size: 17.5});
  }],
  /* 8 */ [25, 'Stanton’s move', (g, s) => {
    const k = go(s, 1.6, 4), sp = go(s, 9, 11.4), rest = {...NINE}; delete rest[9]; delete rest[-9]; if (sp > 0) piles(g, F9, {cx: 212, dx: 20, h: mix(34, 24, sp), y: 326, every: 3, runs: R9, split: sp, top: 72, rowGap: 40}); else { piles(g, rest, {cx: 212, dx: 20, h: 34, y: 326, every: 3}); [-1, 1].forEach(d => { const r = d * mix(9, 4, k), base = 326 - mix(0, (NINE[4] || 0) * 34, k); g.box(X(r) - 9, base - 33 - 60 * Math.sin(Math.PI * k), 18, 32, C.gold, C.brown, 4, 2); }); }
    g.say(on(s, .2), 212, 36, 'Size 9: the ends move from $9$ to $4$ and from $-9$ to $-4$.', {tone: 'bare', size: 18.5, w: 400}); g.stack(s, [[4.4, 'The gaps are gone.'], [9, 'Now cut. **Six runs of five**, with cranks in a row.', {tone: 'green'}], [13, 'They start at $-7,-5,-3,-1,1$ and $3$.'], [17, 'So the division gives\n$z^{-7}+z^{-5}+z^{-3}$\n$+\\,z^{-1}+z+z^{3}$', {tone: 'blue', size: 17.5}], [21, 'Only plus signs!', {tone: 'gold', size: 20}]]);
  }],
  /* 9 */ [22, 'Stanton’s move', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Write the move as a formula.', {tone: 'bare', size: 21, w: 580}); g.say(on(s, 1.6), 320, 108, '$\\operatorname{Mcrank}_{n,a}(z)=\\operatorname{crank}_n(z)+z^{n-a}-z^{n}+z^{a-n}-z^{-n}$', {w: 620, size: 21, tone: 'green'});
    g.say(on(s, 5), 180, 194, 'Take the block away from $n$ and put it at $n-a$.', {w: 260, to: [396, 134], tone: 'gold'}); g.say(on(s, 8.6), 470, 194, 'Do the mirror image at the other end.', {w: 240, to: [536, 134], tone: 'gold'}); g.say(on(s, 12), 320, 282, 'M stands for **modified**, and $a$ is how far the blocks move: $5$, $7$ or $11$.', {w: 540, tone: 'blue', size: 19}); g.say(on(s, 16), 320, 362, 'Out of all the partitions of $n$, only two get a new score.', {w: 540, size: 19});
  }],
  /* 10 */ [20, 'Stanton’s move', (g, s) => {
    const k = go(s, 3, 5.4); piles(g, F12, {cx: 212, dx: 17.4, h: mix(38, 22, k), y: 340, runs: R12, split: k, top: 50, rowGap: 25, every: 2, size: 15}); g.stack(s, [[.4, 'With seven hours: size 12 has $77$ partitions.'], [2, 'The ends jump from $\\pm12$ to $\\pm5$.', {tone: 'gold'}], [5, '**11 runs of seven**, and nothing left over.', {tone: 'green'}], [10, '$11\\times7=77$', {size: 20}], [13, 'They start between $-10$ and $4$.']]);
  }],
  /* 11 */ [20, 'Stanton’s move', (g, s) => {
    const k = go(s, 3, 5.4); piles(g, F17, {cx: 212, dx: 11.8, h: mix(11, 11, k), y: 350, runs: R17, split: k, top: 40, rowGap: 11, every: 5, size: 15}); g.stack(s, [[.4, 'With eleven hours: size 17 has $297$ partitions.'], [2, 'The ends jump from $\\pm17$ to $\\pm6$.', {tone: 'gold'}], [5, '**27 runs of eleven**.', {tone: 'green'}], [9, '$27\\times11=297$', {size: 20}], [12.4, 'Three clocks, one small repair, and it keeps working.', {tone: 'blue'}]]);
  }],
  /* 12 */ [23, 'Stanton’s question', (g, s) => {
    years(g, 1, YEARS, 3); g.say(on(s, .2), 320, 36, 'In 2019 Stanton asked: does it work for **every** size?', {tone: 'bare', size: 21, w: 600}); [['5n+4,\\,5', 4, '4, 9, 14,\\dots'], ['7n+5,\\,7', 6, '5, 12, 19,\\dots'], ['11n+6,\\,11', 10, '6, 17, 28,\\dots']].forEach(([a, e, z], i) => { g.say(on(s, 2 + i * 2), 112 + i * 208, 114, '$\\dfrac{\\operatorname{Mcrank}_{' + a + '}(z)}{1+z+\\cdots+z^{' + e + '}}$', {w: 200, size: 18.5, tone: 'green'}); g.say(on(s, 2.6 + i * 2), 112 + i * 208, 178, 'sizes $' + z + '$', {w: 200, tone: 'bare', size: 17}); });
    g.say(on(s, 9.4), 320, 240, 'Conjecture: no number in front of a power of $z$ is ever negative.', {w: 580, size: 19, tone: 'gold'}); g.say(on(s, 13.4), 320, 296, 'Frank Garvan checked all sizes up to 1000 by computer. It never failed.', {w: 600, tone: 'bare', size: 17.5}); g.say(on(s, 17.4), 320, 344, 'It is OPAC-004 on the list of Open Problems in Algebraic Combinatorics.', {w: 610, tone: 'bare', size: 17.5});
  }],
  /* 13 */ [18, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); piles(g, F9, {cx: 212, dx: 20, h: 20, y: 316, every: 3, runs: R9, split: go(s, 3, 5), top: 76, rowGap: 38}); g.stack(s, [[1, 'Pile the partitions up by crank. Slide the two ends in by $5$, $7$ or $11$.'], [5, 'Does the pile **always** cut into runs of $5$, $7$ or $11$?', {tone: 'gold'}]], {top: 66});
    g.say(on(s, 9), 320, 384, 'Yes. Kathrin Bringmann, Kevin Gomez, Larry Rolen and Zack Tripp proved it. **The next film shows how.**', {w: 540, size: 19, tone: 'green'});
  }]
]};
});
