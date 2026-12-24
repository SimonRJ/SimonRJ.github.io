longFilms.add('opac-002-solution', K => {
const {mod, minus, span, sum, tally, cutRuns, piles, partitionCounts, C, go, mix, on, HUES} = K;
const nudge = n => { const t = tally(n, 3); for (const s of [1, -1]) { t[s * (n - 1)]--; t[s * (n - 2)]++; } return t; };
const FIX = nudge(9), RUNS = cutRuns(FIX, 5), BIG = tally(39, 3), T14 = tally(14, 3), T38 = tally(38, 3), PN = partitionCounts(12), at = m => FIX[m] || 0, START = {}; RUNS.forEach(r => { START[r[0][0]] = (START[r[0][0]] || 0) + 1; }); const c = m => START[m] || 0;
const X = r => 212 + r * 23, hill = (g, s, a, b) => { const p = span(8).flatMap(r => [[X(r) - 11, 300 - at(r) * 40 - 7], [X(r) + 11, 300 - at(r) * 40 - 7]]); g.grow(p, go(s, a, b), C.rust, 4.5); g.grow(p.map(([x, y]) => [424 - x, y]), go(s, a, b), C.rust, 4.5); };
const table = (g, k, rows, x0, y0, dx = 52, dy = 44) => rows.forEach(([name, vals, tone, from = 0, s = 99, gap = .5], i) => { vals.forEach((v, j) => g.fade(k * go(s, from + j * gap, from + .4 + j * gap), () => { if (v === '') return; const [f, e] = tone(j, v); g.box(x0 + j * dx, y0 + i * dy, dx - 5, dy - 7, f, e, 6, 1.8); g.text(x0 + j * dx + dx / 2 - 2.5, y0 + i * dy + dy / 2 - 3.5, minus(v), 20); })); });
return {name: 'Runs of five: the solution', poster: 40, logic: {FIX, START, BIG, T14, T38, PN}, scenes: [
  /* 1 */ [16, 'The answer', (g, s) => {
    piles(g, FIX, {cx: 212, every: 2, dx: 22, h: 20, y: 320, runs: RUNS, split: go(s, 1.4, 3.6), top: 92, rowGap: 38}); g.say(on(s, .2), 320, 38, 'Does the repaired pile always cut into runs?', {tone: 'bare', size: 20.5, w: 600});
    g.say(on(s, 3.6), 526, 116, '**Yes**, for every size $5n+4$, and with sevens for every $7n+5$.', {w: 205, tone: 'green'}); g.say(on(s, 7), 526, 234, 'Kathrin Bringmann, Siu Hang Man and Larry Rolen proved it in 2022.', {w: 205}); g.say(on(s, 11), 526, 346, 'The key is the **outline** of the pile.', {w: 205, tone: 'gold'});
  }],
  /* 2 */ [18, 'A hill', (g, s) => {
    piles(g, FIX, {cx: 212, every: 2, dx: 23, h: 40, y: 300}); hill(g, s, 1.4, 5); g.say(on(s, .2), 212, 44, 'Look at the outline of size 9.', {tone: 'bare', size: 20, w: 390});
    g.say(on(s, 2), 526, 88, 'Walk away from the middle. You go down or stay level, but **never up**.', {w: 205, tone: 'gold'}); g.say(on(s, 6), 526, 190, 'We call that a **hill**.', {w: 205, size: 20}); g.say(on(s, 8), 526, 272, '$N(m,n)\\ge N(m{+}1,n)$\nfor $m\\ge0$', {w: 215, size: 16.5, tone: 'green'});
    g.say(on(s, 11.4), 212, 376, '$N(m,n)$ is the height of the pile at rank $m$. Flipping shapes makes the left side match the right.', {w: 390, tone: 'blue', size: 17.5});
  }],
  /* 3 */ [20, 'A hill', (g, s) => {
    const small = s < 10.4, T = small ? T14 : BIG, n = small ? 14 : 39, dx = small ? 14.5 : 5.2, top = T[0] > T[1] ? T[0] : T[1], k = small ? on(s, .2, 10) : on(s, 10.6); g.fade(k, () => { for (let r = 1 - n; r < n; r++) if (T[r]) { const h = 220 * T[r] / top * (small ? 1 : go(s, 10.8, 13)); g.box(212 + r * dx - dx / 2 + .5, 320 - h, dx - 1, h, small && r === 0 ? C.blush : C.mint, small && r === 0 ? C.red : C.teal, 1, small ? 1.4 : .7); } g.line([[14, 320], [410, 320]], C.line, 2.5); g.text(212, 342, 'size ' + n, 20); });
    g.say(on(s, .4), 526, 40, 'Small sizes can wobble.', {w: 205, size: 20}); g.say(on(s, 2.6), 526, 128, 'At size 14 the middle has a **dip**: $11$ next to $13$.', {w: 205, tone: 'red', }); g.halo(on(s, 2.6, 10), 212, 124, 13, s); g.say(on(s, 6.4), 526, 228, 'The last small size with a dip is 38: $' + T38[0] + '$ next to $' + T38[1] + '$.', {w: 205, tone: 'blue'});
    g.say(on(s, 11), 526, 340, 'From 39 on, it looks like a perfect hill. **That is the key claim.**', {w: 205, tone: 'gold'});
  }],
  /* 4 */ [21, 'Why a hill is enough', (g, s) => {
    g.say(on(s, .2), 212, 40, 'Suppose the pile is a hill.', {tone: 'bare', size: 21, w: 400}); piles(g, FIX, {cx: 212, every: 2, dx: 22, h: 26, y: 330, runs: RUNS, split: 0}); g.glow(on(s, 5.6), 212 - 3 * 22 - 12, 330 - 54, 24, 54, s);
    g.say(on(s, 2), 526, 60, 'Let $c_m$ be the number of runs that **start** at rank $m$.', {w: 205, tone: 'gold'}); g.say(on(s, 5.6), 526, 184, 'Which runs cover rank $-3$? The ones that start at $-3$, or up to four places before it.', {w: 205});
    g.say(on(s, 10.6), 212, 106, '$N_m=c_m+c_{m-1}+c_{m-2}+c_{m-3}+c_{m-4}$', {w: 410, size: 19, tone: 'green'}); g.say(on(s, 14), 212, 162, '$N_m$ is the height of the pile at $m$, after the repair.', {w: 400, tone: 'bare', size: 17}); g.say(on(s, 15.6), 526, 322, 'Rank $-3$: starts at $-7$ and $-4$ both reach it. Height $2$.', {w: 205, tone: 'blue'});
  }],
  /* 5 */ [21, 'Why a hill is enough', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Now compare two neighbours.', {tone: 'bare', size: 21, w: 560}); g.say(on(s, 1.4), 320, 110, '$\\begin{aligned}N_m&=c_m+{\\color{#3b6fb5}c_{m-1}+c_{m-2}+c_{m-3}+c_{m-4}}\\\\N_{m-1}&=\\phantom{c_m+{}}{\\color{#3b6fb5}c_{m-1}+c_{m-2}+c_{m-3}+c_{m-4}}+c_{m-5}\\end{aligned}$', {w: 600, size: 22, tone: 'bare'});
    g.say(on(s, 6), 320, 200, 'The four blue ones are the same. Take one line from the other and they vanish.', {w: 560, tone: 'blue'}); g.say(on(s, 9.6), 320, 264, '$N_m-N_{m-1}=c_m-c_{m-5}$', {w: 460, size: 26, tone: 'green'});
    g.say(on(s, 13), 320, 328, '$c_m=c_{m-5}+(N_m-N_{m-1})$', {w: 460, size: 26, tone: 'green'}); g.say(on(s, 16), 320, 393, 'The runs that start here = the runs that started five places back + **the step up**.', {w: 560, size: 19, tone: 'gold'});
  }],
  /* 6 */ [25, 'Why a hill is enough', (g, s) => {
    const M = span(8).map(i => i - 7), x0 = 122, dx = 60; g.say(on(s, .2), 320, 34, 'Try it on size 9, from the left end up to the middle.', {tone: 'bare', size: 20.5, w: 580});
    M.forEach((m, j) => g.text(x0 + j * dx + 27, 78, minus(m), 18, C.soft)); g.text(66, 78, 'rank', 17, C.soft, 'center', 500); g.fade(on(s, 1), () => g.text(66, 114, 'height', 17)); g.fade(on(s, 5.2), () => g.text(66, 160, 'step up', 17)); g.fade(on(s, 10), () => g.text(66, 206, 'starts', 17));
    const mint = () => [C.mint, C.teal], step = (j, v) => v ? [C.gold, C.brown] : [C.paper, C.line], st = (j, v) => v ? [C.sky, C.blue] : [C.paper, C.line]; table(g, 1, [['', M.map(at), mint, 1, s, .2], ['', M.map(m => at(m) - at(m - 1)), step, 5.2, s, .4], ['', M.map(c), st, 10, s, 1]], x0, 96, dx, 46);
    [[-7, -2], [-6, -1], [-5, 0]].forEach(([a, b], i) => g.hop([x0 + (a + 7) * dx + 27, 232], [x0 + (b + 7) * dx + 27, 232], -16 - i * 5, go(s, 15 + i, 15.6 + i), C.blue, 3)); if (s > 14.5) g.say(on(s, 15), 190, 306, 'carried on from five back', {tone: 'blue', w: 230});
    g.say(on(s, 5.4, 10), 470, 292, 'A hill climbs here, so no step is below $0$.', {w: 270, tone: 'gold'}); g.say(on(s, 10.2), 470, 306, 'starts = five back + step up', {w: 280}); g.say(on(s, 19), 320, 380, 'We only ever **add** numbers that aren’t negative. So $c_m\\ge0$ all the way up to the middle.', {w: 520, size: 19.5, tone: 'green'});
  }],
  /* 7 */ [20, 'Why a hill is enough', (g, s) => {
    piles(g, FIX, {cx: 212, every: 2, dx: 22, h: 20, y: 320, runs: RUNS, split: 1, top: 74, rowGap: 38}); g.line([[212, 60], [212, 324]], C.rust, 2.6, [7, 6]); g.say(on(s, .2), 212, 36, 'What about the other half?', {tone: 'bare', size: 20.5, w: 390});
    RUNS.forEach((r, i) => g.fade(on(s, 2.6 + i * .3), () => g.disc(212 + r[0][0] * 22, 74 + i * 38 + 11, 4.5, C.ink))); g.say(on(s, .6), 526, 62, 'The pile is the same on both sides of the middle.', {w: 205}); g.say(on(s, 4.4), 526, 176, 'So each run has a mirror twin. A start at $m$ goes with a start at $-4-m$.', {w: 205, tone: 'blue'});
    g.say(on(s, 8.6), 526, 270, '$c_m=c_{-4-m}$', {size: 23, tone: 'green'}); g.say(on(s, 11), 212, 384, '$-7$ goes with $3$. $\\ -4$ goes with $0$. $\\ -2$ goes with itself.', {w: 400, size: 17.5}); g.say(on(s, 14), 526, 356, 'The half we checked covers the other half too.', {w: 205, tone: 'gold'});
  }],
  /* 8 */ [18, 'Why a hill is enough', (g, s) => {
    piles(g, FIX, {cx: 212, every: 2, dx: 22, h: 30, y: 220, look: r => HUES[mod(r, 5)]}); span(5).forEach(q => g.fade(go(s, 2 + q * .6, 2.5 + q * .6), () => { span(6).forEach(i => g.box(52 + q * 68 + i % 3 * 17, 278 + Math.floor(i / 3) * 17, 15, 15, ...HUES[q], 3, 1.5)); g.text(76 + q * 68, 330, '6', 21); }));
    g.say(on(s, .2), 526, 72, 'One worry is left. Do the runs stop neatly at the end?', {w: 205}); g.say(on(s, 2.6), 526, 172, 'Yes. All five colours are **equal**, which was proved in 1954.', {w: 205, tone: 'green'}); g.say(on(s, 7), 526, 276, 'Each run takes one of each colour, so nothing can be left over.', {w: 205});
    g.say(on(s, 11), 320, 386, '**A hill + equal colours = a pile that cuts into runs.**', {w: 560, size: 21, tone: 'gold'});
  }],
  /* 9 */ [21, 'Is it always a hill?', (g, s) => {
    g.say(on(s, .2), 320, 38, 'So we must show that every pile from size 39 on is a hill.', {tone: 'bare', size: 20.5, w: 600}); const x0 = 122, dx = 54, V = span(9).map(i => PN[i]); g.fade(on(s, 2), () => { span(9).forEach(i => g.text(x0 + i * dx + 25, 82, i, 16, C.soft)); g.text(66, 82, 'n', 18, C.soft); }); g.say(on(s, 2), 66, 114, '$p(n)$', {tone: 'bare', size: 19});
    table(g, 1, [['', V, () => [C.mint, C.teal], 2, s, .15]], x0, 96, dx, 44); g.fade(on(s, 5.6), () => g.text(66, 164, 'steps', 17)); table(g, 1, [['', V.slice(1).map((v, i) => v - V[i]), () => [C.gold, C.brown], 5.6, s, .25]], x0 + dx / 2, 146, dx, 44);
    g.say(on(s, 2.4, 9.4), 320, 236, '$p(n)$ is the number of partitions of $n$.', {tone: 'blue', w: 480}); g.say(on(s, 9.8), 320, 226, 'The steps never shrink here: $0,1,1,2,2,4,4,7$. The curve bends **upwards**.', {w: 560, tone: 'gold'});
    g.say(on(s, 13), 320, 294, '$p(a)-2\\,p(a+1)+p(a+2)$', {w: 480, size: 25, tone: 'green'}); g.say(on(s, 15.4), 320, 362, 'This is one step minus the step before it. It measures the bend.', {w: 500});
  }],
  /* 10 */ [23, 'Is it always a hill?', (g, s) => {
    g.say(on(s, .2), 320, 36, 'A known formula turns the drop in the hill into bends.', {tone: 'bare', size: 21, w: 600}); g.say(on(s, 2), 320, 92, '$N(m,n)-N(m+1,n)=\\text{bend}_1-\\text{bend}_2+\\text{bend}_3-\\cdots$', {w: 600, size: 20.5, tone: 'green'});
    g.say(on(s, 4.6), 320, 144, '$\\text{bend}_r$ compares $p$ at three places that are $r$ apart.', {w: 560, tone: 'blue'}); g.say(on(s, 7.4), 80, 222, 'Size 9, rank 0:', {tone: 'bare', w: 120});
    g.say(on(s, 8.4), 380, 202, '$\\text{bend}_1=p(6)-2p(7)+p(8)=11-30+22=3$', {w: 480, size: 18.5}); g.say(on(s, 11.4), 380, 250, '$\\text{bend}_2=p(0)-2p(2)+p(4)=1-4+5=2$', {w: 480, size: 18.5});
    g.say(on(s, 14.4), 320, 312, 'drop $=3-2=1$, and the heights really are $4$ and $3$.', {w: 520, size: 20, tone: 'gold'}); g.say(on(s, 18), 320, 378, 'If the first bend always beats the rest, every pile is a hill.', {w: 540, size: 20, tone: 'green'});
  }],
  /* 11 */ [23, 'Is it always a hill?', (g, s) => {
    const cx = 175, cy = 210, r = 112; g.say(on(s, .2), 320, 34, 'Near the middle the bends almost cancel. That needs a sharper tool.', {tone: 'bare', size: 19.5, w: 610}); g.fade(on(s, 2), () => { g.disc(cx, cy, r, C.paper, C.line, 3); g.line([[cx - 140, cy], [cx + 150, cy]], C.faint, 2); g.line([[cx, cy - 135], [cx, cy + 135]], C.faint, 2); });
    const th = go(s, 3, 7) * 2 * Math.PI; g.arc(cx, cy, r, -Math.PI / 2 - .0, -Math.PI / 2 + 0, C.teal, 4); g.c.save(); g.arc(cx, cy, r, 0, th, C.teal, 5); g.c.restore(); if (s > 3 && s < 7.2) g.disc(cx + r * Math.cos(th), cy + r * Math.sin(th), 9, C.rust);
    g.arc(cx, cy, r, -.32, .32, on(s, 8) > .5 ? C.gold : 'transparent', 13); g.halo(on(s, 8), cx + r, cy, 17, s); g.say(on(s, 2.6), 480, 116, '**The circle method.** Write the count as an average round a circle of complex numbers.', {w: 280, tone: 'blue'});
    g.say(on(s, 8), 480, 212, 'Almost everything comes from one short arc.', {w: 260, tone: 'gold', to: [cx + r + 22, cy]}); g.say(on(s, 12), 480, 296, 'The arc gives a main part that is positive. The rest of the circle gives a small error.', {w: 280}); g.say(on(s, 17), 320, 386, 'They worked out exact limits on every error, so the main part surely wins once $n$ is big.', {w: 540, tone: 'green'});
  }],
  /* 12 */ [25, 'Is it always a hill?', (g, s) => {
    const x = 70, y = 350, w = 330, h = 270, q = 2 / 3 * w, a = w / 3 + 10, line = k => y - 40 - k * 60; g.say(on(s, .2), 212, 34, 'Every case must be covered. (Not to scale.)', {tone: 'bare', size: 20.5, w: 390});
    const part = (k, pts, look) => g.fade(k, () => g.area(pts, look[0], look[1], 2)); part(on(s, 2.6), [[x, y], [x, y - 70], [x + a, y - 160], [x + a, y]], HUES[2]); part(on(s, 6), [[x + a, y], [x + a, line(0)], [x + q, line(.35)], [x + q, y]], HUES[2]); part(on(s, 9.6), [[x + a, line(0)], [x + a, y - 160], [x + w, y - h + 10], [x + w, line(.7)]], HUES[0]); part(on(s, 13.2), [[x + q, y], [x + q, line(.35)], [x + w, line(.7)], [x + w, y]], HUES[1]);
    g.arrow([x, y], [x + w + 14, y], C.soft, 3); g.arrow([x, y], [x, y - h], C.soft, 3); g.text(x + w - 4, y + 22, 'size n', 17, C.soft); g.text(38, y - h + 6, 'rank', 17, C.soft); g.fade(on(s, 6), () => g.text(x + a, y + 22, '11,522', 16)); g.fade(on(s, 13.2), () => g.text(x + q, y + 42, '925,275', 16));
    g.say(on(s, 2.6), 526, 62, '**Blue:** a computer checked these, one by one.', {w: 205, tone: 'blue'}); g.say(on(s, 9.6), 526, 170, '**Green:** far from the middle, the upward bend of $p(n)$ is enough.', {w: 205, tone: 'green'}); g.say(on(s, 13.2), 526, 290, '**Gold:** near the middle, the circle method works from size $925{,}276$ on.', {w: 205, tone: 'gold'});
    g.say(on(s, 18), 526, 382, 'No gaps are left.', {w: 205});
  }],
  /* 13 */ [17, 'What we know now', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Putting it together', {tone: 'big', size: 23, w: 500}); [['From size 39 on, every pile is a hill.', 'proved in 2022'], ['The five colours, or seven, are always equal.', 'proved in 1954'], ['A hill with equal colours cuts into runs.', 'the argument in this film']].forEach(([t, b], i) => { const yy = 100 + i * 66; g.fade(on(s, 1 + i * 2.2), () => { g.disc(56, yy, 20, C.mint, C.teal, 2.6); g.tick(56, yy, 9.5); }); g.say(on(s, 1 + i * 2.2), 288, yy, t, {w: 410, size: 18}); g.say(on(s, 1.6 + i * 2.2), 565, yy, b, {w: 128, size: 16.5, tone: 'bare'}); });
    g.say(on(s, 8.4), 320, 300, 'The small sizes were checked by computer, so Stanton’s conjecture is true for **every** size.', {w: 520, size: 20, tone: 'green'}); g.say(on(s, 12.4), 320, 380, 'The source used here is a preprint: a paper shared online.', {w: 540, tone: 'bare'});
  }],
  /* 14 */ [17, 'What we know now', (g, s) => {
    piles(g, FIX, {cx: 212, every: 2, dx: 22, h: 20, y: 320, runs: RUNS, split: 1 - go(s, 6.4, 8.4) * (1 - go(s, 9, 11)), top: 92, rowGap: 38}); g.say(on(s, .2), 320, 38, 'What does the proof leave out?', {tone: 'big', size: 23, w: 560});
    g.say(on(s, 1.6), 526, 128, 'It counts. It shows **how many** runs start at each rank.', {w: 205, tone: 'green'}); g.say(on(s, 5), 526, 236, 'It doesn’t say **which** partitions belong together in a run.', {w: 205, tone: 'gold'}); g.say(on(s, 9.4), 526, 350, 'A rule that builds the teams shape by shape would show even more.', {w: 205, tone: 'blue'});
  }]
]};
});
