longFilms.add('opac-002-problem', K => {
const {mod, minus, span, sum, partitions, tally, cutRuns, piles, C, go, mix, on, centred, shape, years, HUES} = K;
const rank = l => l[0] - l.length, NINE = partitions(9), RAW = {}, YEARS = ['1944', '1954', '2019'];
NINE.forEach(l => { RAW[rank(l)] = (RAW[rank(l)] || 0) + 1; });
const nudge = n => { const t = tally(n, 3); for (const s of [1, -1]) { t[s * (n - 1)]--; t[s * (n - 2)]++; } return t; };
const FIX = nudge(9), RUNS = cutRuns(FIX, 5), F14 = nudge(14), R14 = cutRuns(F14, 5), F12 = nudge(12), R12 = cutRuns(F12, 7), SHOW = [5, 2, 1, 1];
const when = (() => { const seen = {}, w = {}; NINE.forEach((l, i) => { const r = rank(l), v = seen[r] = (seen[r] ?? -1) + 1; w[r + ',' + v] = 3 + i * .22; }); return w; })();
const P = {cx: 212, dx: 22, h: 22, y: 330, every: 2}, X = r => 212 + r * 22, block = (g, r, l, look, k = 1) => g.fade(k, () => g.box(X(r) - 10, 330 - l * 22 - 21, 20, 20, look[0], look[1], 4, 1.8));
return {name: 'Runs of five: the problem', poster: 176, logic: {RAW, FIX, F14, F12, SHOW, r9: RUNS.map(r => r[0][0]), r14: R14.map(r => r[0][0]), r12: R12.map(r => r[0][0])}, scenes: [
  /* 1 */ [16, 'Ranks in a pile', (g, s) => {
    g.say(on(s, .2), 320, 40, 'Split 9 into whole numbers. One way is $5+2+1+1$.', {tone: 'bare', size: 21, w: 560}); const x = 90, y = 104, z = 42; shape(g, SHOW, x, y, z);
    g.span(on(s, 3), [x, y - 14], [x + 5 * z, y - 14]); g.say(on(s, 3), 430, 100, 'longest row: $5$', {tone: 'gold', to: [x + 5 * z + 8, y - 12]});
    g.span(on(s, 5.2), [x - 16, y], [x - 16, y + 4 * z]); g.say(on(s, 5.2), 130, 320, 'number of rows: $4$', {tone: 'blue', to: [x - 14, y + 4 * z + 8]});
    g.say(on(s, 7.6), 450, 190, '$\\operatorname{rank}=5-4=1$', {size: 25, tone: 'green', w: 300}); g.say(on(s, 10), 450, 280, 'The **rank** of a partition is its longest row minus its number of rows. Freeman Dyson invented it in 1944.', {w: 290});
  }],
  /* 2 */ [20, 'Ranks in a pile', (g, s) => {
    g.say(on(s, .2), 212, 40, 'There are 30 ways to split 9. Give each one a block.', {tone: 'bare', size: 19, w: 390});
    piles(g, RAW, {...P, k: (a, b) => go(s, when[a + ',' + b], when[a + ',' + b] + .3)}); g.text(212, 374, 'rank', 17, C.soft, 'center', 500);
    g.say(on(s, 2.6), 526, 92, 'Pile the blocks up by their rank.', {w: 200}); g.glow(on(s, 10.6), X(0) - 12, 330 - 90, 24, 90, s);
    g.say(on(s, 10.6), 526, 190, 'Four partitions have rank $0$:\n$N(0,9)=4$', {w: 205, tone: 'gold'}); g.say(on(s, 14.4), 526, 304, '$N(m,n)$ is the number of partitions of $n$ with rank $m$.', {w: 205, tone: 'blue'});
  }],
  /* 3 */ [20, 'Ranks in a pile', (g, s) => {
    piles(g, RAW, P); g.say(on(s, .2), 320, 40, 'Now pack the whole pile into one line of algebra.', {tone: 'bare', size: 21, w: 580});
    g.glow(on(s, 2.6, 8.6), X(2) - 12, 330 - 68, 24, 68, s); g.say(on(s, 2.6, 8.6), 526, 130, 'Three blocks at rank $2$ become $3z^2$.', {w: 205, tone: 'gold'}); g.say(on(s, 5.4, 8.6), 526, 218, 'The power is the rank. The number in front is the height.', {w: 205});
    g.say(on(s, 9), 320, 102, '$\\operatorname{rank}_9(z)=z^{-8}+z^{-6}+z^{-5}+2z^{-4}+\\cdots+3z^{2}+\\cdots+z^{6}+z^{8}$', {w: 600, size: 18.5, tone: 'green'});
    g.say(on(s, 12), 526, 200, '$z$ isn’t a number to find. It just keeps the piles apart.', {w: 205, tone: 'blue'}); g.say(on(s, 15.4), 526, 310, 'Adding polynomials is the same as stacking blocks.', {w: 205});
  }],
  /* 4 */ [20, 'Cutting into runs', (g, s) => {
    const st = s < 9 ? -2 : Math.round(mix(-2, 2, go(s, 9, 11))); const x0 = mix(-2, 3, go(s, 9.6, 12.4)); span(5).forEach(i => g.fade(go(s, 1 + i * .4, 1.4 + i * .4), () => { g.box(252 + (x0 + i) * 36 - 17, 148, 34, 34, C.gold, C.brown, 6, 2.2); }));
    g.line([[90, 194], [560, 194]], C.line, 2.5); for (let r = -4; r <= 8; r++) g.text(252 + r * 36, 212, minus(r), 17, C.soft, 'center', 500);
    g.say(on(s, .2), 320, 48, 'A **run of five** is five blocks with ranks in a row.', {tone: 'bare', size: 21, w: 560});
    g.say(on(s, 4, 9.2), 320, 104, '$z^{-2}+z^{-1}+1+z+z^{2}$', {size: 22, tone: 'green', w: 400}); g.say(on(s, 12.4), 320, 104, '$z^{3}+z^{4}+z^{5}+z^{6}+z^{7}$', {size: 22, tone: 'green', w: 400});
    g.say(on(s, 6), 320, 270, '$z^{k}\\,(1+z+z^2+z^3+z^4)$', {size: 27, tone: 'green', w: 420}); g.say(on(s, 9.4), 480, 356, 'The bracket is the run.', {tone: 'gold', to: [400, 298]}); g.say(on(s, 12.8), 180, 356, 'Multiplying by $z^k$ slides it along.', {tone: 'blue', to: [226, 298], w: 270});
  }],
  /* 5 */ [22, 'Cutting into runs', (g, s) => {
    years(g, on(s, .2), YEARS, s < 9 ? 0 : 1); const cx = 206, look = r => HUES[mod(r, 5)]; piles(g, RAW, {cx, dx: 21, h: 20, y: 200, look, size: 15, every: 2});
    g.say(on(s, .2), 320, 34, 'Why look for runs of **five**? Colour the ranks in turn with five colours.', {tone: 'bare', size: 19, w: 600});
    span(5).forEach(c => g.fade(go(s, 3.4 + c * .8, 3.9 + c * .8), () => { span(6).forEach(i => g.box(52 + c * 66 + i % 3 * 17, 250 + Math.floor(i / 3) * 17, 15, 15, ...HUES[c], 3, 1.5)); g.text(76 + c * 66, 302, '6', 20); }));
    g.say(on(s, 7.6), 516, 116, 'Every colour has **six** blocks. Dyson predicted this for the sizes $4,9,14,\\dots$', {w: 224}); g.say(on(s, 11), 516, 218, 'Atkin and Swinnerton-Dyer proved it in 1954.', {w: 224, tone: 'green'});
    g.say(on(s, 14.4), 516, 312, 'A run uses each colour once. So the colours are no obstacle.', {w: 224, tone: 'gold'});
  }],
  /* 6 */ [27, 'Cutting into runs', (g, s) => {
    const k = go(s, 4, 5), hole = s > 6; piles(g, RAW, {...P, look: (r, l) => k > .5 && l === 0 && r <= -4 && r !== -7 ? HUES[1] : HUES[0]});
    g.say(on(s, .2), 212, 44, 'Let’s try. Start with the block at the far left.', {tone: 'bare', size: 20, w: 390}); g.halo(on(s, 1, 4), X(-8), 319, 17, s);
    g.say(on(s, 3.4, 12), 526, 90, 'Its run must cover $-8,-7,-6,-5,-4$.', {w: 205, tone: 'gold'}); if (hole) g.fade(on(s, 6), () => { g.box(X(-7) - 10, 309, 20, 20, C.blush, C.red, 4, 2.4); g.text(X(-7), 319, '?', 16, C.red); });
    g.say(on(s, 6, 12), 526, 192, 'But no partition of 9 has rank $-7$. There is a **hole**.', {w: 205, tone: 'red'}); g.say(on(s, 9, 12), 104, 206, 'We used a block that isn’t there.', {w: 160, to: [X(-7), 304], tone: 'red'});
    g.say(on(s, 12.4), 526, 92, 'To pay it back, take one run away again, starting at $-7$.', {w: 205}); g.say(on(s, 15.8), 320, 392, '$\\dfrac{\\operatorname{rank}_9(z)}{1+z+z^2+z^3+z^4}=z^{-8}{\\color{#c0501f}-z^{-7}}+z^{-6}+z^{-4}+z^{-3}+z^{-1}+1+z^2{\\color{#c0501f}-z^3}+z^4$', {w: 634, size: 16.5, tone: 'green'});
    g.say(on(s, 19), 526, 196, 'Two **minus** signs. A pile can’t hold $-1$ runs.', {w: 205, tone: 'red'}); g.say(on(s, 22), 526, 292, 'So this pile doesn’t cut into runs of five.', {w: 205, tone: 'gold'});
  }],
  /* 7 */ [21, 'A small repair', (g, s) => {
    const k = go(s, 5.4, 7), rest = {...RAW}; delete rest[8]; delete rest[-8]; piles(g, rest, {...P, axis: 0}); piles(g, {'-8': 1, 8: 1}, {...P, k: () => 0}); [-1, 1].forEach(d => { const x = 212 + d * mix(8, 7, k) * 22; g.box(x - 10, 309, 20, 20, C.gold, C.brown, 4, 2.2); if (k < .02) g.fade(on(s, 3.4), () => g.arrow([X(d * 8), 292], [X(d * 7), 292], C.rust, 3.5)); });
    g.say(on(s, .2), 212, 40, 'Only the two end blocks cause trouble.', {tone: 'bare', size: 20, w: 390}); g.say(on(s, 1), 526, 84, 'They are $9$ and $1+1+\\cdots+1$, with ranks $8$ and $-8$.', {w: 205});
    g.say(on(s, 3.8), 526, 178, '**Dennis Stanton’s repair:** move each one a single step in.', {w: 205, tone: 'gold'}); g.say(on(s, 7.6), 526, 268, 'Now there are no holes.', {w: 205, tone: 'green'});
    g.say(on(s, 10.4), 212, 104, '$\\begin{aligned}\\operatorname{Mrank}_n(z)=\\operatorname{rank}_n(z)&+z^{n-2}-z^{n-1}\\\\&+z^{2-n}-z^{1-n}\\end{aligned}$', {w: 412, size: 17, tone: 'green'}); g.say(on(s, 13.4), 212, 184, 'Add a block at $n-2$, take one away at $n-1$, and the same on the left.', {w: 330, tone: 'blue'});
    g.say(on(s, 17), 526, 340, 'M stands for **modified**.', {w: 205});
  }],
  /* 8 */ [25, 'A small repair', (g, s) => {
    const n = Math.max(0, Math.min(6, Math.floor((s - 2) / 1.5) + 1)), split = go(s, 11.4, 13.4); piles(g, FIX, {...P, h: mix(22, 22, split), runs: RUNS, split, top: 74, rowGap: 42, k: () => 1, axis: 1});
    if (split === 0) RUNS.forEach((run, r) => run.forEach(([a, l]) => { if (r >= n) block(g, a, l, HUES[0]); }));
    g.say(on(s, .2), 212, 36, 'Cut again, always starting at the far left.', {tone: 'bare', size: 20, w: 390}); g.say(on(s, 1.4, 11.4), 526, 100, 'Take the first block that is left, and the next four with it.', {w: 205});
    if (n) g.say(on(s, 2, 11.4), 526, 204, 'run $' + n + '$ of $6$', {w: 205, tone: 'gold', size: 21}); g.say(on(s, 11.6), 526, 74, '**Six runs of five**, and nothing left over: $6\\times5=30$.', {w: 205, tone: 'green'});
    g.say(on(s, 14.6), 526, 168, 'They start at $-7,-4,-2,-2,0$ and $3$.', {w: 205}); g.say(on(s, 17.4), 526, 292, '$\\begin{gathered}\\dfrac{\\operatorname{Mrank}_9(z)}{1+z+z^2+z^3+z^4}\\\\[7pt]=z^{-7}+z^{-4}+2z^{-2}\\\\+\\,1+z^{3}\\end{gathered}$', {w: 230, size: 17, tone: 'green'}); g.say(on(s, 21), 526, 390, 'No minus signs!', {w: 205, tone: 'gold', size: 20});
  }],
  /* 9 */ [19, 'Stanton’s question', (g, s) => {
    years(g, 1, YEARS, 2); g.say(on(s, .2), 320, 42, 'In 2019 Dennis Stanton asked: **does this always work?**', {tone: 'bare', size: 21, w: 580});
    g.say(on(s, 3), 175, 134, '$\\dfrac{\\operatorname{Mrank}_{5n+4}(z)}{1+z+z^2+z^3+z^4}$', {size: 21, tone: 'green', w: 290}); g.say(on(s, 5.6), 465, 134, '$\\dfrac{\\operatorname{Mrank}_{7n+5}(z)}{1+z+\\cdots+z^6}$', {size: 21, tone: 'green', w: 290});
    g.say(on(s, 4), 175, 204, 'runs of five, sizes $4, 9, 14, \\dots$', {tone: 'bare', w: 290}); g.say(on(s, 6.6), 465, 204, 'runs of seven, sizes $5, 12, 19, \\dots$', {tone: 'bare', w: 300});
    g.say(on(s, 9.4), 320, 268, 'Conjecture: these never have a **negative** number in front of a power of $z$.', {w: 460, size: 20, tone: 'gold'}); g.say(on(s, 13.4), 320, 338, 'It is OPAC-002, on the list of Open Problems in Algebraic Combinatorics.', {w: 580, tone: 'bare'});
  }],
  /* 10 */ [20, 'Stanton’s question', (g, s) => {
    const k = go(s, 7, 9.5); piles(g, F14, {cx: 212, dx: 14.6, h: mix(18, 11, k), y: 340, runs: R14, split: k, top: 50, rowGap: 10.4, every: 4, size: 15});
    g.say(on(s, .3), 526, 52, 'Size 14 has $135$ partitions.', {w: 205}); g.halo(on(s, 3, 7), 212, 340 - 11 * 18 - 9, 12, s); g.say(on(s, 3), 526, 150, 'The pile isn’t neat. There are 11 at rank $0$ but 13 at rank $1$ and $-1$.', {w: 205, tone: 'blue'});
    g.say(on(s, 7), 526, 262, 'It still cuts into **27 runs**, because $27\\times5=135$.', {w: 205, tone: 'green'}); g.say(on(s, 12), 526, 364, 'Is that an accident? That is the puzzle.', {w: 205, tone: 'gold'});
  }],
  /* 11 */ [18, 'Stanton’s question', (g, s) => {
    const k = go(s, 4, 6); piles(g, F12, {cx: 212, dx: 17, h: mix(26, 18, k), y: 340, runs: R12, split: k, top: 56, rowGap: 23, every: 2, size: 15});
    g.say(on(s, .3), 526, 84, 'With seven: size 12 has $77$ partitions.', {w: 205}); g.say(on(s, 4), 526, 176, 'They cut into **11 runs of seven**: $11\\times7=77$.', {w: 205, tone: 'green'});
    g.say(on(s, 8), 526, 288, 'It uses the same repair. Only the two end blocks move.', {w: 205}); g.say(on(s, 11.6), 526, 380, 'Size 19 can be cut both ways.', {w: 205, tone: 'gold'});
  }],
  /* 12 */ [22, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 40, 'Can’t a computer just check?', {tone: 'big', size: 24, w: 560}); const k = go(s, 2.4, 5); g.line([[50, 146], [600, 146]], C.line, 4); g.box(50, 134, 250 * k, 24, C.teal, null, 6); g.text(50, 178, '4', 17, C.soft); g.fade(on(s, 4.6), () => g.text(300, 178, '1000', 18)); g.arrow([560, 146], [610, 146], C.line, 5); g.text(600, 178, 'n', 18, C.soft);
    g.say(on(s, 2.4), 175, 94, 'Frank Garvan checked every size up to 1000.', {w: 270, tone: 'green'}); g.say(on(s, 6.4), 460, 94, 'But the sizes go on for ever.', {w: 270, tone: 'red'});
    g.say(on(s, 9.4), 320, 236, 'And the piles get huge. The numbers of partitions grow like this:', {w: 580, tone: 'bare'}); [['9', '30'], ['39', '31,185'], ['99', '169,229,875']].forEach(([n, v], i) => g.fade(on(s, 11 + i * 1.4), () => { g.box(60 + i * 180, 264, 160, 66, C.mint, C.teal, 9, 1.8); g.text(140 + i * 180, 282, 'size ' + n, 16, C.soft, 'center', 500); g.text(140 + i * 180, 310, v, 23); }));
    g.say(on(s, 16.4), 320, 382, 'Someone has to find a **reason** that works for every size at once.', {w: 540, size: 20, tone: 'gold'});
  }],
  /* 13 */ [19, 'Why it is hard', (g, s) => {
    const RUN = RUNS[2], pick = RUN.map(([r]) => NINE.find(l => (Math.abs(rank(l)) === 8 ? rank(l) / 8 * 7 : rank(l)) === r)); g.say(on(s, .2), 320, 40, 'Why does a plus sign matter so much?', {tone: 'big', size: 23, w: 580});
    pick.forEach((l, i) => g.fade(go(s, 2.4 + i * .5, 2.9 + i * .5), () => { const x = 80 + i * 120; g.box(x - 52, 100, 104, 112, C.paper, C.line, 10, 1.8); centred(g, l, x, 150, 12.5, ...HUES[1]); g.text(x, 228, 'rank ' + minus(RUN[i][0]), 17); })); [0, 1, 2, 3].forEach(i => g.fade(on(s, 5), () => g.arrow([133 + i * 120, 156], [147 + i * 120, 156], C.rust, 3)));
    g.say(on(s, 1), 320, 78, 'A number like $6$ or $2$ can count real things. $-1$ can’t.', {w: 560, tone: 'bare'}); g.say(on(s, 6.4), 320, 280, 'With no minus signs, all the partitions can be put in teams of five, with ranks in a row.', {w: 480, tone: 'green'});
    g.say(on(s, 10.6), 320, 360, 'That would show at a glance why the number of partitions of $4,9,14,\\dots$ divides by $5$. (The repair moves the ranks of two shapes by one.)', {w: 520, tone: 'blue'});
  }],
  /* 14 */ [17, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 38, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); const k = go(s, 1.6, 3.6); piles(g, FIX, {cx: 212, dx: 22, h: 20, y: 300, runs: RUNS, split: k, top: 76, rowGap: 37, every: 2});
    g.say(on(s, 1), 526, 100, 'Pile the partitions up by rank. Move the two ends in.', {w: 205}); g.say(on(s, 4), 526, 204, 'Does the pile **always** cut into runs of five, or of seven?', {w: 205, tone: 'gold'});
    g.say(on(s, 8), 320, 374, 'Yes. Kathrin Bringmann, Siu Hang Man and Larry Rolen proved it in 2022. **The next film shows how.**', {w: 500, size: 19.5, tone: 'green'});
  }]
]};
});
