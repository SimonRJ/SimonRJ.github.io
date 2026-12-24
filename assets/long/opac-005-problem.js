longFilms.add('opac-005-problem', K => {
const {mod, minus, span, sum, partitions, cutRuns, piles, C, go, mix, on, centred, HUES} = K;
const cells = l => l.flatMap((v, i) => span(v).map(j => [i, j])), left = l => { const n = Array(5).fill(0); cells(l).forEach(([i, j]) => n[mod(j - i, 5)]++); return n; }, score = l => { const n = left(l); return 1 + 2 * (n[0] - n[4]) + n[1] - n[3]; }, board = l => sum(cells(l).map(([i, j]) => (i + j) % 2 ? -1 : 1));
const teams = n => { const t = {}; partitions(n).forEach(l => { const b = board(l), c = score(l); t[b] ??= {}; t[b][c] = (t[b][c] || 0) + 1; }); return t; }, total = o => sum(Object.values(o)), merge = t => { const o = {}; Object.values(t).forEach(c => Object.entries(c).forEach(([k, v]) => { o[k] = (o[k] || 0) + v; })); return o; };
const T9 = teams(9), T14 = teams(14), ALL = merge(T9), RALL = cutRuns(ALL, 5), RA = cutRuns(T9[-1], 5), RB = cutRuns(T9[1], 5), R14 = [-2, 0, 2].map(b => cutRuns(T14[b], 5)), FOUR = [...partitions(4)].sort((a, b) => score(a) - score(b)), SHOW = [4, 3, 2], BIG = [5, 4], CORE = [3, 1], RIB = cells(BIG).filter(([i, j]) => j >= (CORE[i] || 0));
const DARK = '#3d5a66', nums = (g, l, x, y, z, k = () => 1, faint = () => 0) => cells(l).forEach(([i, j], q) => g.fade(k(q, i, j), () => { const v = mod(j - i, 5); g.fade(faint(i, j) ? .25 : 1, () => { g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, ...HUES[v], z / 9, z > 20 ? 2 : 1.2); if (z > 15) g.text(x + (j + .5) * z, y + (i + .5) * z, v, z * .48); }); }));
const chess = (g, l, x, y, z, k = 1) => cells(l).forEach(([i, j]) => g.box(x + j * z + .5, y + i * z + .5, z - 1, z - 1, (i + j) % 2 || k < .5 ? C.paper : DARK, DARK, z > 12 ? 3 : 0, z > 12 ? 1.8 : .7));
return {name: 'Chessboard teams: the problem', poster: 206, logic: {T9, T14, SHOW: [SHOW, left(SHOW), score(SHOW), board(SHOW)], FOUR: FOUR.map(l => [l, score(l)]), RIB, BIG, CORE, rall: RALL.map(r => r[0][0]), ra: RA.map(r => r[0][0]), rb: RB.map(r => r[0][0]), r14: R14.map(r => r.length)}, scenes: [
  /* 1 */ [18, 'A score from numbers', (g, s) => {
    g.say(on(s, .2), 320, 40, 'There are 30 ways to split 9 into whole parts. Thirty divides by 5.', {tone: 'bare', size: 19.5, w: 610}); partitions(9).forEach((l, k) => g.fade(go(s, .5 + .06 * k, .9 + .06 * k), () => centred(g, l, 50 + k % 10 * 60, 106 + Math.floor(k / 10) * 74, 5.2)));
    g.say(on(s, 4), 320, 322, 'Sizes $4, 9, 14, 19, \\dots$ always give a number in the five times table. Ramanujan found that in 1919.', {w: 560, tone: 'blue'}); g.say(on(s, 9.4), 320, 390, 'A good score should sort the shapes into five equal groups. Here is a clever one.', {w: 560, tone: 'gold'});
  }],
  /* 2 */ [23, 'A score from numbers', (g, s) => {
    const x = 70, y = 92, z = 58; cells(SHOW).forEach(([i, j]) => g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.paper, C.line, 6, 2)); nums(g, SHOW, x, y, z, q => go(s, 2.6 + q * .6, 3 + q * .6)); g.say(on(s, .2), 212, 40, 'Take $4+3+2$ and number its squares.', {tone: 'bare', size: 20, w: 400});
    g.stack(s, [[1, 'Start with $0$ in the corner. Count along the row: $0,1,2,3,4,0,1,\\dots$', {tone: 'blue'}], [5.4, 'After $4$ comes $0$ again. It is a clock with five hours.'], [9, 'One step **down** is one hour **back**. So the second row starts with $4$.', {tone: 'gold'}], [14.4, 'The square in row $i$ and column $j$ gets\n$j-i \\pmod 5$.', {tone: 'green'}]]);
  }],
  /* 3 */ [24, 'A score from numbers', (g, s) => {
    const n = left(SHOW); nums(g, SHOW, 40, 84, 44); span(5).forEach(v => g.fade(go(s, 1.4 + v * .7, 1.8 + v * .7), () => { const y = 96 + v * 34; g.box(270, y - 14, 28, 28, ...HUES[v], 4, 2); g.text(284, y, v, 17); g.text(314, y, '× ' + n[v], 20, C.ink, 'left'); })); g.say(on(s, .2), 212, 38, 'Count how often each number occurs.', {tone: 'bare', size: 20, w: 400});
    g.say(on(s, 7), 212, 312, '$1+2(R_0-R_4)+R_1-R_3$', {size: 22, tone: 'green', w: 380}); g.say(on(s, 13.4), 212, 372, '$1+2(' + n[0] + '-' + n[4] + ')+' + n[1] + '-' + n[3] + '=' + score(SHOW) + '$', {size: 22, tone: 'gold', w: 380});
    g.stack(s, [[1.4, '$R_0$ is the number of $0$s, $R_1$ the number of $1$s, and so on.', {tone: 'blue'}], [7, 'Now mix them with this recipe.', {}], [16.4, 'The score of this shape is $' + score(SHOW) + '$.', {tone: 'gold'}], [18.6, 'It is called the **5-core crank**. Frank Garvan, Dongsu Kim and Dennis Stanton found it in 1990.', {tone: 'green'}]]);
  }],
  /* 4 */ [18, 'A score from numbers', (g, s) => {
    g.say(on(s, .2), 320, 40, 'Try all five partitions of 4.', {tone: 'bare', size: 21, w: 580}); FOUR.forEach((l, i) => { const x = 80 + i * 120, k = go(s, 1.2 + i * 1.3, 1.7 + i * 1.3); g.fade(k, () => nums(g, l, x - l[0] * 12.5, 96, 25)); g.say(k, x, 236, '$' + score(l) + '$', {tone: 'gold', size: 24}); });
    g.say(on(s, 8.4), 320, 302, 'Scores $0,1,2,3,4$: one shape for each. A perfect **run of five**!', {w: 580, size: 19.5, tone: 'green'}); g.say(on(s, 12.6), 320, 374, 'But the recipe looks odd. Why should it work?', {w: 560, tone: 'bare', size: 20});
  }],
  /* 5 */ [28, 'Why the recipe works', (g, s) => {
    const x = 74, y = 96, z = 52, off = go(s, 9.6, 12); nums(g, CORE, x, y, z); RIB.forEach(([i, j]) => { const v = mod(j - i, 5), X = x + j * z + 60 * off, Y = y + i * z + 96 * off; g.box(X + 1, Y + 1, z - 2, z - 2, ...HUES[v], 6, 2); g.text(X + z / 2, Y + z / 2, v, 25); if (s > 2.4 && s < 9.6) g.box(X - 1, Y - 1, z + 2, z + 2, null, C.rust, 7, 3); });
    g.say(on(s, .2), 212, 40, 'Look at the edge of $5+4$.', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[2.4, 'A **ribbon** is a strip along the edge. This one has five squares.', {tone: 'gold'}], [6, 'Read its numbers: $1,2,3,4$ and $0$. Every ribbon of five has **each number once**.', {tone: 'blue'}], [11.6, 'Take it off. Every count $R_0,\\dots,R_4$ drops by one.'], [15.4, 'The recipe only uses differences. So the score **doesn’t change**.', {tone: 'green'}], [20, 'Go on until no ribbon of five is left. What remains is the **5-core**.', {tone: 'gold'}], [24, 'The score depends only on the core.', {}]]);
  }],
  /* 6 */ [21, 'Why the recipe works', (g, s) => {
    const k = go(s, 7, 9.4); piles(g, ALL, {cx: 160, dx: 34, h: mix(34, 26, k), y: 330, runs: RALL, split: k, top: 84, rowGap: 38}); g.say(on(s, .2), 212, 38, 'Pile up the partitions of 9 by this score.', {tone: 'bare', size: 19.5, w: 400}); g.stack(s, [[1, 'All 30 of them, from score $-2$ to $6$.', {tone: 'blue'}], [7, 'The pile cuts into **six runs of five**.', {tone: 'green'}], [11, 'Four runs start at $0$. The other two start at $-2$ and $2$.'], [15.4, 'So far this is like the older puzzles with ranks and cranks. Now comes the twist.', {tone: 'gold'}]]);
  }],
  /* 7 */ [23, 'The chessboard', (g, s) => {
    const x = 70, y = 92, z = 58; chess(g, SHOW, x, y, z, go(s, 1.4, 1.8)); g.say(on(s, .2), 212, 40, 'Colour the shape like a chessboard.', {tone: 'bare', size: 20, w: 400}); g.say(on(s, 7), 212, 316, 'black $-$ white $=4-5=-1$', {size: 21, tone: 'gold', w: 380});
    g.stack(s, [[1.2, 'The corner square is black.', {tone: 'blue'}], [4, 'Count the black squares: 4. Count the white ones: 5.'], [7.4, 'The difference is the **BG-rank**, named after Alexander Berkovich and Frank Garvan.', {tone: 'green'}], [13, 'Shapes with the same BG-rank form a **team**.', {tone: 'gold'}], [17, 'This shape is in team $-1$.']]);
  }],
  /* 8 */ [22, 'The chessboard', (g, s) => {
    const A = partitions(9).filter(l => board(l) === -1), B = partitions(9).filter(l => board(l) === 1); g.say(on(s, .2), 320, 34, 'All 30 partitions of 9, in teams', {tone: 'bare', size: 21, w: 580}); A.forEach((l, i) => g.fade(go(s, 1 + i * .1, 1.4 + i * .1), () => chess(g, l, 26 + i % 5 * 50, 104 + Math.floor(i / 5) * 78, 5.3))); B.forEach((l, i) => g.fade(go(s, 4 + i * .08, 4.4 + i * .08), () => chess(g, l, 326 + i % 6 * 51, 92 + Math.floor(i / 6) * 62, 5.3)));
    g.line([[298, 66], [298, 330]], C.line, 2.4, [7, 6]); g.say(on(s, 1), 150, 74, 'team $-1$: 10 shapes', {tone: 'blue'}); g.say(on(s, 4), 470, 66, 'team $1$: 20 shapes', {tone: 'gold'}); g.say(on(s, 8.4), 320, 362, 'Ten and twenty: each team is in the five times table by itself.', {w: 600, tone: 'green', size: 19}); g.say(on(s, 13), 320, 408, 'Does each team cut into runs by itself?', {w: 560, tone: 'bare', size: 20});
  }],
  /* 9 */ [23, 'The chessboard', (g, s) => {
    const k = go(s, 3, 5), m = go(s, 10, 12); g.fade(1, () => piles(g, T9[-1], {cx: 60, dx: 26, h: 24, y: 330, runs: RA, split: k, top: 150, rowGap: 60})); g.fade(on(s, 7), () => piles(g, T9[1], {cx: 258, dx: 24, h: 24, y: 330, runs: RB, split: m, top: 130, rowGap: 46})); g.say(on(s, .2), 110, 88, 'team $-1$', {tone: 'blue'}); g.say(on(s, 7), 300, 88, 'team $1$', {tone: 'gold'});
    g.stack(s, [[1, 'Pile up each team by its score.'], [3.4, 'Team $-1$ cuts into **2 runs**.', {tone: 'blue'}], [10, 'Team $1$ cuts into **4 runs**.', {tone: 'gold'}], [14, 'They start at $-2$, $0$, $0$ and $2$.'], [17.6, 'Each team works on its own!', {tone: 'green', size: 20}]]);
  }],
  /* 10 */ [21, 'The chessboard', (g, s) => {
    const k = go(s, 7, 9); [[-2, 26, 13, 0], [0, 176, 15, 1], [2, 326, 12.5, 2]].forEach(([b, cx, dx, i]) => g.fade(on(s, .4 + i * 1.8), () => { piles(g, T14[b], {cx, dx, h: 12, y: 330, runs: R14[i], split: k, top: 86, rowGap: i === 1 ? 10.8 : 42, every: i === 1 ? 2 : 2, size: 14}); g.text(cx + 2 * dx, 366, 'team ' + minus(b), 17, C.soft); })); g.say(on(s, .2), 212, 40, 'Size 14 has three teams.', {tone: 'bare', size: 20, w: 400});
    g.stack(s, [[2, 'They have $5$, $110$ and $20$ shapes.', {tone: 'blue'}], [7, 'They cut into $1$, $22$ and $4$ runs. Nothing is left over.', {tone: 'green'}], [12.4, 'The teams have very different sizes. Yet every one is made of full runs.', {tone: 'gold'}]]);
  }],
  /* 11 */ [24, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 38, 'In 2019 Dennis Stanton asked if it is **always** so.', {tone: 'bare', size: 21, w: 600}); g.say(on(s, 2.4), 175, 122, '$\\dfrac{\\operatorname{cc}_{5n+4}(z)}{1+z+z^2+z^3+z^4}$', {size: 22, tone: 'green', w: 280}); g.say(on(s, 5), 465, 122, '$\\dfrac{\\operatorname{cc}_{5n+4,\\,j}(z)}{1+z+z^2+z^3+z^4}$', {size: 22, tone: 'green', w: 280});
    g.say(on(s, 3), 175, 190, 'everybody together', {tone: 'bare'}); g.say(on(s, 5.6), 465, 190, 'only team $j$', {tone: 'bare'}); g.stack(s, [[8, '$\\operatorname{cc}(z)$ is the pile written as algebra: a power $z^k$ for each shape with score $k$. The bracket is one run.', {tone: 'blue'}], [14, 'Conjecture: after dividing, there is **never a minus sign**, for any $n$ and any team $j$.', {tone: 'gold', size: 19.5}], [19.4, 'It is OPAC-005 on the list of Open Problems in Algebraic Combinatorics.', {}]], {x: 320, w: 570, top: 220, bottom: 424, gap: 8});
  }],
  /* 12 */ [21, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 320, 38, 'Why is it hard?', {tone: 'big', size: 24, w: 500}); g.stack(s, [[1.6, 'Equal groups are not enough. A pile can have five equal groups and still have holes that spoil the runs.', {tone: 'red'}], [6.6, 'The older puzzles were solved with the outline of the pile: a smooth hill has no holes.', {tone: 'blue'}], [11.4, 'But here the pile is split up by a chessboard. Score and colour have to be watched **at the same time**.'], [16.4, 'And every team must work, for every size.', {tone: 'gold', size: 20}]], {x: 320, w: 540, top: 80, gap: 14});
  }],
  /* 13 */ [18, 'Stanton’s question', (g, s) => {
    g.say(on(s, .2), 212, 36, 'The problem in one picture', {tone: 'big', size: 21, w: 400}); chess(g, SHOW, 40, 84, 34); nums(g, SHOW, 230, 84, 34); g.say(on(s, 1), 108, 212, 'gives the **team**', {tone: 'bare'}); g.say(on(s, 2), 298, 212, 'gives the **score**', {tone: 'bare'}); piles(g, T9[1], {cx: 170, dx: 24, h: 20, y: 390, runs: RB, split: go(s, 4, 6), top: 250, rowGap: 33, axis: 0});
    g.stack(s, [[1, 'Two scores for every shape: one from the chessboard, one from the clock.'], [5, 'Does every team **always** cut into runs of five?', {tone: 'gold'}], [9, 'A preprint by Huan Xiong of October 2026 says yes. **The next film shows how.**', {tone: 'green'}]]);
  }]
]};
});
