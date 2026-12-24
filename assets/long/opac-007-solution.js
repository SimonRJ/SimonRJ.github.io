longFilms.add('opac-007-solution', K => {
const {span, minus, dice, chip, sum, C, go, mix, on, between, years, HUES} = K;
// One game of numbered chips on a line. need: how many chips a move takes. A move sends the smaller ones left and the larger ones right (with three, the middle one stays).
// order: the spots to fire, one after another. limit: how often each spot may fire. Otherwise the choices come from the seed.
function game({n, need, seed = 1, first = [], start, order, limit}) {
  const roll = dice(seed), where = (start || Array(n).fill(0)).slice(), moves = [], states = [where.slice()], used = {}, half = need >> 1;
  for (let t = 0; t < 999; t++) {
    const here = p => span(n).filter(c => where[c] === p), spots = [...new Set(where)].filter(p => here(p).length >= need && (!limit || (used[p] || 0) < limit(p))); if (!spots.length || order && t >= order.length) break;
    const p = order ? order[t] : spots[Math.floor(roll() * spots.length)], pick = first[t]?.map(c => c - 1) ?? here(p).map(c => [roll(), c]).sort((a, b) => a[0] - b[0]).slice(0, need).map(a => a[1]).sort((a, b) => a - b);
    pick.forEach((c, i) => { where[c] += i < half ? -1 : i >= need - half ? 1 : 0; }); used[p] = (used[p] || 0) + 1; moves.push({p, pick}); states.push(where.slice());
  }
  return {n, need, moves, states};
}
const cut = (G, a, b = G.moves.length) => ({...G, moves: G.moves.slice(a, b), states: G.states.slice(a, b + 1)}), log = G => [G.n, G.need, G.states[0], G.moves.map(m => m.pick.map(c => c + 1)), G.states.at(-1)];
const at = (st, c, o) => [o.cx + st[c] * o.dx, o.base - st.slice(0, c).filter(p => p === st[c]).length * o.r * 2.06 - o.r - 3];
function board(g, reach, o) { g.line([[o.cx - (reach + .5) * o.dx, o.base], [o.cx + (reach + .5) * o.dx, o.base]], C.line, 3); span(2 * reach + 1).forEach(i => g.text(o.cx + (i - reach) * o.dx, o.base + 19, minus(i - reach), 17, C.soft, 'center', 500)); }
// The board s seconds into a game with one move every o.each seconds. It gives back how many moves are done.
function play(g, G, s, o) {
  const k = Math.min(G.moves.length, Math.max(0, Math.floor(s / o.each))), m = G.moves[k], f = m && s >= 0 ? (s - k * o.each) / o.each : 0, a = G.states[k], b = G.states[k + 1] || a, slide = go(f, .4, .88);
  span(G.n).forEach(c => { const p = at(a, c, o), q = at(b, c, o), hot = m && f > .04 && f < .95 && m.pick.includes(c), end = !m && o.sorted, l = o.look?.(c); chip(g, mix(p[0], q[0], slide), mix(p[1], q[1], slide) - (hot && b[c] !== a[c] ? Math.sin(Math.PI * slide) * 24 : 0), o.r, o.blank ? '' : c + 1, hot ? C.gold : end ? C.deep : l ? l[0] : C.mint, hot ? C.brown : l && !end ? l[1] : C.teal, end ? '#fff' : C.ink); });
  return k + (slide > .5 ? 1 : 0);
}
const fires = (G, upto = 999) => { const f = {}; G.moves.slice(0, upto).forEach(m => { f[m.p] = (f[m.p] || 0) + 1; }); return f; };
const tally = (g, f, reach, o, y = 60) => span(2 * reach + 1).forEach(i => { const p = i - reach, x = o.cx + p * o.dx; g.box(x - 22, y - 18, 44, 36, C.sand, C.rust, 8, 2); g.text(x, y, f[p] || 0, 21, C.brown); });
// The last moves as a diamond. The move (x, y) is at spot x − y, and the last of all, (0, 0), is at the bottom.
function diamond(g, m, cx, y, dx, dy, k, lit = () => 0) { const at = (a, b) => [cx + (a - b) * dx, y - (a + b) * dy]; for (let a = 0; a < m; a++) for (let b = 0; b < m; b++) [[a + 1, b], [a, b + 1]].forEach(([u, v]) => { if (u < m && v < m) g.fade(k, () => { const p = at(u, v), q = at(a, b), t = between(p, q, .3), w = between(p, q, .72); g.arrow(t, w, C.line, 3); }); }); for (let a = 0; a < m; a++) for (let b = 0; b < m; b++) { const l = lit(a, b); g.fade(k, () => { g.disc(...at(a, b), 17, l ? C.gold : C.mint, l ? C.brown : C.teal, 2.4); g.text(...at(a, b), minus(a - b), 16); }); } }

const TRI = n => n * (n + 1) / 2, M = 3, ONE = game({n: 8, need: 4, seed: 2, first: [[1, 3, 4, 6]]}), FULL = game({n: 12, need: 4, seed: 11}), WAIT = game({n: 12, need: 4, seed: 33, limit: p => Math.max(0, TRI(M - Math.abs(p)) - M + Math.abs(p))}), ORDER = span(M).flatMap(t => span(M).map(i => t - i)), SWEEP = game({n: 12, need: 4, seed: 1, start: WAIT.states.at(-1), order: ORDER});
const S = {cx: 212, dx: 80, r: 16, base: 352, each: 2}, L = {cx: 212, dx: 57, r: 14.5, base: 336, each: 1.5}, pair = c => HUES[[2, 1, 3, 0, 0, 0][c >> 1]];
return {name: 'Sorting four at a time: the solution', poster: 150, logic: {games: [ONE, FULL, WAIT, SWEEP].map(log), ORDER, fires: fires(FULL)}, scenes: [
  /* 1 */ [18, 'The answer', (g, s) => {
    board(g, 2, S); play(g, ONE, s - 1, {...S, sorted: true}); g.say(on(s, .2), 212, 40, 'Does a pile of $4,8,12,\\dots$ always sort?', {tone: 'bare', size: 19, w: 400}); g.stack(s, [[1.4, '**Yes.** Every game ends in order, with two chips on each spot.', {tone: 'green'}], [6, 'Caroline Klivans and Patrick Liscio proved it in 2020.'], [9.6, 'It came out in a refereed journal in 2022.', {tone: 'blue'}], [13, 'Once again, the secret is in the **last** moves.', {tone: 'gold'}]]);
  }],
  /* 2 */ [25, 'First, forget the numbers', (g, s) => {
    const o = {...L, r: 10.6, base: 350, blank: true, each: 16 / FULL.moves.length}; board(g, 3, o); tally(g, fires(FULL, play(g, FULL, s - 1.4, o)), 3, o, 60); g.say(on(s, .2), 212, 22, 'Twelve blank chips', {tone: 'bare', size: 18.5, w: 400}); g.stack(s, [[1.4, 'The boxes count how often each spot fires.', {tone: 'blue'}], [7, 'Blank chips don’t care about the order of the moves. The end is always the same.'], [18, 'The counts are always the same too: $1,3,6,3,1$.', {tone: 'gold'}]]);
  }],
  /* 3 */ [25, 'First, forget the numbers', (g, s) => {
    const o = {...L, base: 230}; board(g, 3, o); [-3, -2, -1, 1, 2, 3].forEach(p => span(2).forEach(i => g.disc(o.cx + p * o.dx, o.base - 17 - i * 30, 14.5, p > 0 && s > 5 ? C.gold : C.mint, p > 0 && s > 5 ? C.brown : C.teal, 2))); g.fade(on(s, 5), () => g.line([[240, 140], [240, 242]], C.rust, 3, [6, 5]));
    g.fade(on(s, 12.4), () => span(4).forEach(i => span(i).forEach(a => span(a + 1).forEach(b => g.disc(60 + (i - 1) * 100 + (b - a / 2) * 20 + 30, 292 + a * 18, 8, C.sand, C.rust, 1.8))))); g.fade(on(s, 12.4), () => [1, 3, 6].forEach((v, i) => g.text(90 + i * 100, 362, v, 21, C.brown))); g.say(on(s, .2), 212, 40, 'Where do $1$, $3$ and $6$ come from?', {tone: 'bare', size: 20, w: 400});
    g.stack(s, [[1.4, 'This is how twelve chips end: a pair on each spot, and none on $0$.', {tone: 'blue'}], [5, 'Three pairs crossed the line. So spot $0$ fired $3$ times more than spot $1$.'], [9.4, 'Spot $1$ fired $2$ times more than spot $2$, and spot $2$ fired once.'], [12.4, '$1$, $1+2$, $1+2+3$: the **triangle numbers**.', {tone: 'gold'}], [17, 'With $4m$ chips, spot $k$ fires\n$1+\\cdots+(m{-}|k|)$ times.', {tone: 'green'}]]);
  }],
  /* 4 */ [27, 'The last moves', (g, s) => {
    diamond(g, M, 200, 356, 62, 62, on(s, 1), (a, b) => s > 8.4 && s < 12.6 ? !a && !b : 0); g.say(on(s, .2), 200, 36, 'Run the game backwards.', {tone: 'bare', size: 20.5, w: 380}); g.stack(s, [[1, 'At spot $k$ keep only the last $m-|k|$ moves. Here $m=3$: that is $1,2,3,2,1$.', {tone: 'blue'}], [6, 'They form a **diamond**. The number is the spot where the move happens.', {tone: 'gold'}], [9, 'The last move at spot $0$ is at the bottom. It needs four chips, and only four can be there.'], [15, 'Going up the diamond, the same is true each time: **exactly four** chips.', {tone: 'green'}], [21, 'Four chips, and you must take four. So there is **no choice** left!', {tone: 'gold'}]]);
  }],
  /* 5 */ [20, 'The last moves', (g, s) => {
    board(g, 3, L); play(g, WAIT, 999, {...L, blank: s < 7.4}); g.say(on(s, .2), 212, 40, 'The picture just before the diamond', {tone: 'bare', size: 19.5, w: 400}); g.stack(s, [[1, 'All the free choices can be played first.', {tone: 'blue'}], [4.4, 'Then there are $4$ chips on spot $0$, and $2$ on each spot around it.', {tone: 'green'}], [9.4, 'The numbers may be in a muddle.'], [12.6, 'From here on the game plays itself.', {tone: 'gold'}]]);
  }],
  /* 6 */ [28, 'Small chips stay left', (g, s) => {
    board(g, 3, L); play(g, WAIT, s - 3.4, {...L, r: 11.4, look: pair, each: 2.2}); g.say(on(s, .2), 212, 26, 'How bad can the muddle be?', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Paint pairs: **group 1** is $1,2$ (blue), **group 2** is $3,4$ (gold), **group 3** is $5,6$ (purple).', {tone: 'blue'}], [8, 'To step right, a chip needs two smaller chips in the same move.', {tone: 'green'}], [12.6, 'Chip $2$ has only one smaller chip in the world. So group 1 **never** steps right.', {tone: 'gold'}], [18.6, 'Then group 2 can never get past spot $1$, and group 3 never past spot $2$.'], [23.4, 'Group $g$ is always at spot $g-1$ or further left.', {tone: 'green'}]]);
  }],
  /* 7 */ [31, 'The broom', (g, s) => {
    const o = {...L, look: pair, each: 2.6}; board(g, 3, o); play(g, SWEEP, s - 2.4, o); if (s > 2.4 && s < 2.4 + 9 * 2.6) { const p = ORDER[Math.min(8, Math.floor((s - 2.4) / 2.6))]; g.glow(1, L.cx + p * L.dx - 24, 341, 48, 26, s); } g.say(on(s, .2), 212, 36, 'Play the diamond in sweeps, right to left.', {tone: 'bare', size: 19.5, w: 400});
    g.stack(s, [[1, 'Each sweep carries the two smallest chips it has met.', {tone: 'blue'}], [2.6, '**Sweep 1** starts at spot $0$. It meets all of group 1, and drops it on $-3$.', {tone: 'gold'}], [10.2, '**Sweep 2** starts at spot $1$. It meets all of group 2, and drops it on $-2$.', {tone: 'gold'}], [18, '**Sweep 3** starts at spot $2$. It drops group 3 on $-1$.', {tone: 'gold'}], [26, 'The left half is in perfect order.', {tone: 'green'}]]);
  }],
  /* 8 */ [20, 'The broom', (g, s) => {
    board(g, 3, L); play(g, SWEEP, 999, {...L, look: c => c < 6 ? HUES[2] : HUES[1]}); g.line([[212, 180], [212, 350]], C.rust, 2.6, [7, 6]); g.say(on(s, .2), 212, 40, 'And the right half?', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'There are no choices in the diamond. So any order of its moves gives the **same** ending.', {tone: 'green'}], [6, 'Sweep from left to right instead. By the mirror image, the largest chips land on $3$, then $2$, then $1$.', {tone: 'blue'}], [13, 'Both halves are in order. So the whole pile is sorted.', {tone: 'gold'}]]);
  }],
  /* 9 */ [18, 'The broom', (g, s) => {
    board(g, 3, L); play(g, SWEEP, 999, {...L, sorted: true}); g.say(on(s, .2), 212, 40, 'Only one ending', {tone: 'big', size: 22, w: 400}); g.stack(s, [[1.4, 'The size of each pile is fixed: two chips.', {tone: 'blue'}], [5, 'And the chips must be in order.'], [8.4, 'So $1,2$ are on the first spot, $3,4$ on the next, and so on. Nothing else is possible.', {tone: 'gold'}]]);
  }],
  /* 10 */ [20, 'What we know now', (g, s) => {
    g.say(on(s, .2), 320, 38, 'The proof in four steps', {tone: 'big', size: 23, w: 500}); ['Every spot fires a fixed number of times.', 'The last moves form a diamond with no choices.', 'Group $g$ never gets past spot $g-1$.', 'Each sweep takes one group home.'].forEach((t, i) => { const y = 94 + i * 52; g.fade(on(s, 1 + i * 2.6), () => { g.disc(90, y, 19, C.mint, C.teal, 2.6); g.text(90, y, i + 1, 18, C.deep); }); g.say(on(s, 1 + i * 2.6), 350, y, t, {w: 460, size: 18.5}); });
    g.say(on(s, 12), 320, 322, 'So with $4m$ chips, **every** game ends the same way, in order.', {w: 560, size: 20, tone: 'green'}); g.say(on(s, 15.6), 320, 388, 'It is true for the whole four times table.', {w: 600, tone: 'bare', size: 19});
  }],
  /* 11 */ [22, 'What we know now', (g, s) => {
    g.say(on(s, .2), 320, 38, 'It works for bigger moves too', {tone: 'big', size: 23, w: 560}); [[1, 2], [2, 4], [3, 6]].forEach(([r, n], i) => g.fade(on(s, 1.4 + i * 1.6), () => { const x = 120 + i * 200; span(n).forEach(c => { const left = c < r; g.disc(x + (left ? -1 : 1) * (37 + (r - 1) * 10) + ((c % r) - (r - 1) / 2) * 20, 108, 9, ...HUES[left ? 2 : 1], 2); }); g.arrow([x - 5, 108], [x - 24, 108], C.rust, 3); g.arrow([x + 5, 108], [x + 24, 108], C.rust, 3); g.text(x, 146, r + ' each way', 17, C.soft); }));
    g.stack(s, [[7, 'Move $r$ chips left and $r$ chips right, for any $r$. The same proof works.', {tone: 'blue', size: 19}], [11, 'Start with $2rm$ chips, and the pile always sorts, with $r$ chips on each spot.', {tone: 'green', size: 19}], [15.6, 'With $r=1$ this is the old two-chip game. With $r=2$ it is our problem.', {tone: 'gold', size: 19}]], {x: 320, w: 560, top: 184, bottom: 420, gap: 14});
  }],
  /* 12 */ [16, 'What we know now', (g, s) => {
    board(g, 3, L); play(g, FULL, s - 1, {...L, r: 11.4, sorted: true, each: 9 / FULL.moves.length}); g.say(on(s, .2), 212, 26, 'One more time, at random', {tone: 'bare', size: 20, w: 400}); g.stack(s, [[1, 'Twelve chips. Every choice is free.'], [6, 'You can’t lose this game.', {tone: 'blue'}], [11, 'Always sorted.', {tone: 'gold', size: 21}]]);
  }]
]};
});
