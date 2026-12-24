longFilms.add('opac-006-solution', K => {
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

const ONE = game({n: 7, need: 3, seed: 1, first: [[2, 4, 6]]}), TWO = game({n: 7, need: 3, seed: 5, first: [[1, 2, 3]]}), M = 3, SQ = p => (M - Math.abs(p)) ** 2, ORDER = span(M).flatMap(t => span(M).map(i => t - i)), wrong = st => sum(st.map((p, i) => st.slice(i + 1).filter(q => q < p).length)), LIMIT = p => Math.max(0, SQ(p) - M + Math.abs(p)), home = st => st.slice(0, 3).filter(p => p <= -2).length;
// Of many random games, one with a good muddle before the sweeps, in which the small chips come home one by one.
const PLAYS = span(600).map(k => { const w = game({n: 11, need: 3, seed: k, limit: LIMIT}); return {w, s: game({n: 11, need: 3, seed: 1, start: w.states.at(-1), order: ORDER})}; }), GOOD = PLAYS.filter(({s}) => s.states.slice(0, 7).every((st, i, a) => !i || home(st) >= home(a[i - 1])) && home(s.states[0]) === 1 && home(s.states[3]) === 2).sort((a, b) => wrong(b.w.states.at(-1)) - wrong(a.w.states.at(-1)))[0], WAIT = GOOD.w, SWEEP = GOOD.s;
const S = {cx: 212, dx: 80, r: 16.5, base: 350, each: 1.5}, L = {cx: 212, dx: 57, r: 15, base: 330, each: 1.7}, small = c => c < 3 ? HUES[2] : null, HOME = [0, 3, 6].map(i => home(SWEEP.states[i]));
return {name: 'The pile that sorts itself: the solution', poster: 135, logic: {games: [ONE, TWO, WAIT, SWEEP].map(log), ORDER, HOME, fires: [fires(ONE), fires(TWO)]}, scenes: [
  /* 1 */ [18, 'The answer', (g, s) => {
    board(g, 2, S); play(g, TWO, s - 1, {...S, sorted: true}); g.say(on(s, .2), 212, 40, 'Does a pile of $3,7,11,\\dots$ chips always sort?', {tone: 'bare', size: 18.5, w: 400}); g.stack(s, [[1.4, '**Yes.** Every game ends in the same picture, in order.', {tone: 'green'}], [6, 'Caroline Klivans and Patrick Liscio proved it in 2020.'], [9.6, 'It came out in a refereed journal in 2022.', {tone: 'blue'}], [13, 'The trick is to look at the **last** moves of the game.', {tone: 'gold'}]]);
  }],
  /* 2 */ [23, 'First, forget the numbers', (g, s) => {
    const h = 10.6, a = s < h, G = a ? ONE : TWO, t = a ? s - 1.4 : s - h - .6, o = {...S, blank: true, each: 1.4, base: 356}; board(g, 2, o); tally(g, fires(G, play(g, G, t, o)), 2, o, 92); g.say(on(s, .2), 212, 36, a ? 'First game: count the moves at each spot.' : 'Second game: count again.', {tone: 'bare', size: 19, w: 400});
    g.stack(s, [[1.4, 'The boxes count how often each spot has fired.', {tone: 'blue'}], [h, 'The moves come in another order …'], [h + 9, '… but the counts are the same: $1,4,1$.', {tone: 'gold', size: 19.5}]]);
  }],
  /* 3 */ [27, 'First, forget the numbers', (g, s) => {
    const o = {cx: 212, dx: 57, r: 14, base: 250}; board(g, 3, o); [[-3, 1], [-2, 2], [-1, 2], [0, 1], [1, 2], [2, 2], [3, 1]].forEach(([p, n]) => span(n).forEach(i => g.fade(on(s, 1.4), () => g.disc(o.cx + p * o.dx, o.base - 17 - i * 29, 14, p > 0 && s > 6 ? C.gold : C.mint, p > 0 && s > 6 ? C.brown : C.teal, 2)))); if (s > 6) g.fade(on(s, 6), () => g.line([[240, 150], [240, 262]], C.rust, 3, [6, 5]));
    g.fade(on(s, 13), () => span(7).forEach(i => { const p = i - 3; g.box(o.cx + p * o.dx - 22, 290, 44, 34, C.sand, C.rust, 7, 2); g.text(o.cx + p * o.dx, 307, SQ(p), 20, C.brown); })); g.say(on(s, .2), 212, 40, 'Eleven chips: how often does each spot fire?', {tone: 'bare', size: 18.5, w: 400}); g.say(on(s, 13), 212, 350, 'moves at each spot', {tone: 'bare', size: 16.5, w: 300});
    g.stack(s, [[1.4, 'This is how eleven blank chips always end.', {tone: 'blue'}], [6, 'Count the chips right of the line: **five**. They all crossed it.'], [9.4, 'So spot $0$ fired five times more than spot $1$.'], [13, 'Spots further out: $3$ more, then $1$ more. So $1$, $1+3$, $1+3+5$.', {tone: 'green'}], [18, 'Adding odd numbers gives **squares**: $1,4,9,4,1$.', {tone: 'gold'}], [22, 'With $4m-1$ chips, spot $k$ fires $(m-|k|)^2$ times.', {tone: 'green'}]]);
  }],
  /* 4 */ [31, 'The last moves', (g, s) => {
    diamond(g, M, 200, 356, 62, 62, on(s, 1), (a, b) => s > 9 && s < 14 ? !a && !b : 0); g.say(on(s, .2), 200, 36, 'Run the game backwards.', {tone: 'bare', size: 20.5, w: 380}); g.stack(s, [[1, 'At spot $k$ keep only the last $m-|k|$ moves. For eleven chips $m=3$: that is $1,2,3,2,1$.', {tone: 'blue'}], [7, 'They form a **diamond**. The number is the spot where the move happens.', {tone: 'gold'}], [9.6, 'The very last move at spot $0$ is at the bottom.'], [14, 'An arrow means “must come before”.'], [17.6, 'Count the chips that come and go. At each of these moves there are **exactly three** chips on the spot.', {tone: 'green'}], [23.6, 'Three chips, and you must take three. So there is **no choice** left!', {tone: 'gold'}]]);
  }],
  /* 5 */ [20, 'The last moves', (g, s) => {
    board(g, 3, L); play(g, WAIT, 999, {...L, blank: s < 8}); g.say(on(s, .2), 212, 40, 'The picture just before the diamond', {tone: 'bare', size: 19.5, w: 400}); g.stack(s, [[1, 'All the messy moves can be played first. They never have to wait for a diamond move.', {tone: 'blue'}], [5.6, 'Then there are $3$ chips on spot $0$, and $2$ on each spot around it.', {tone: 'green'}], [10, 'The numbers may still be in a muddle.'], [13.4, 'Now only the diamond is left. It has to tidy up.', {tone: 'gold'}]]);
  }],
  /* 6 */ [27, 'The last moves', (g, s) => {
    board(g, 3, L); const o = {...L, each: 2.4}, k = play(g, SWEEP, s - 1.6, o); if (s > 1.6 && s < 1.6 + 9 * 2.4) { const p = ORDER[Math.min(8, Math.floor((s - 1.6) / 2.4))]; g.glow(1, L.cx + p * L.dx - 24, 336, 48, 26, s); } g.say(on(s, .2), 212, 36, 'Play the diamond in **sweeps**, like a broom.', {tone: 'bare', size: 19.5, w: 400});
    g.stack(s, [[1.6, 'Sweep 1: spots $0,-1,-2$.', {tone: 'blue'}], [4, 'The broom carries a small chip along to the left.'], [8.8, 'Sweep 2: spots $1,0,-1$.', {tone: 'blue'}], [16, 'Sweep 3: spots $2,1,0$.', {tone: 'blue'}], [23.4, 'Everything is in order.', {tone: 'gold', size: 20}]]);
  }],
  /* 7 */ [25, 'The small chips', (g, s) => {
    board(g, 3, L); play(g, WAIT, s - 3, {...L, r: 12, look: small, each: 1.15}); g.say(on(s, .2), 212, 26, 'Why can’t a small chip get lost?', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Paint the three smallest chips blue. Watch them.', {tone: 'blue'}], [5.4, 'A small chip steps right only if it is the **largest** of the three. So all three must be small.', {tone: 'green'}], [12, 'So the small chips can never spread further than if they were alone.', {tone: 'gold'}], [17.6, 'Three chips alone reach only spot $1$. So no blue chip ever passes spot $1$.', {}]]);
  }],
  /* 8 */ [27, 'The small chips', (g, s) => {
    const o = {...L, look: small, each: 2.4}; board(g, 3, o); g.fade(on(s, .8), () => g.box(L.cx - 3.5 * L.dx + 2, 262, 2 * L.dx - 4, 66, null, C.blue, 8, 2.4)); const k = play(g, cut(SWEEP, 0, 6), s - 5.4, o); g.say(on(s, .2), 212, 36, 'The blue chips belong on spots $-3$ and $-2$.', {tone: 'bare', size: 19, w: 400}); g.say(on(s, 3), 110, 206, 'home: ' + home(SWEEP.states[Math.min(6, k)]) + ' of 3', {size: 19, tone: 'gold'});
    g.stack(s, [[1, 'Their **home** has room for exactly three chips.', {tone: 'blue'}], [5.4, 'A sweep passes the gate of the home from right to left.'], [9, 'It always carries the smallest chip it has met. So it brings a blue chip in.', {tone: 'green'}], [14, 'In some games a blue chip is thrown out again. But then another has just come in.'], [20, 'So each sweep raises what we can be **sure** of by one: $1$, then $2$, then $3$.', {tone: 'gold'}]]);
  }],
  /* 9 */ [25, 'The small chips', (g, s) => {
    const o = {...L, base: 300}; board(g, 3, o); play(g, SWEEP, 999, {...o, look: c => HUES[[2, 0, 0, 1, 1, 3, 1, 1, 0, 0, 2][c]]}); const F = [[1, -3, 1], [4, -2, 3], [7, -1, 5]]; F.forEach(([a, p, n], i) => g.fade(on(s, a + 1, i < 2 ? F[i + 1][0] + 1 : undefined), () => g.box(L.cx - 3.5 * L.dx + 2, 216, (p + 4) * L.dx - 4, 88, null, C.blue, 9, 2.6))); g.say(on(s, .2), 212, 36, 'Do this for every group of small chips.', {tone: 'bare', size: 19.5, w: 400});
    g.stack(s, [[1.4, 'The smallest chip is on spot $-3$.', {tone: 'blue'}], [4.6, 'The three smallest are on $-3$ and $-2$.', {tone: 'blue'}], [7.8, 'The five smallest are on $-3$, $-2$ and $-1$.', {tone: 'blue'}], [12, 'So the left half is in order. The mirror image sorts the right half.', {tone: 'green'}], [16.4, 'The middle chip is the only one left. It is on spot $0$.', {tone: 'gold'}]]);
  }],
  /* 10 */ [23, 'What we know now', (g, s) => {
    g.say(on(s, .2), 320, 38, 'The proof in four steps', {tone: 'big', size: 23, w: 500}); ['Every spot fires a fixed number of times: a square.', 'The last moves form a diamond with no choices.', 'Small chips can never stray far to the right.', 'Each sweep carries them one step closer to home.'].forEach((t, i) => { const y = 94 + i * 52; g.fade(on(s, 1 + i * 2.6), () => { g.disc(62, y, 19, C.mint, C.teal, 2.6); g.text(62, y, i + 1, 18, C.deep); }); g.say(on(s, 1 + i * 2.6), 344, y, t, {w: 500, size: 18.5}); });
    g.say(on(s, 12.6), 320, 322, 'So with $4m-1$ chips, **every** game ends the same way, in order.', {w: 560, size: 20, tone: 'green'}); g.say(on(s, 16.6), 320, 388, 'This works for $3,7,11,15,\\dots$ and for every later size in the list.', {w: 600, tone: 'bare'});
  }],
  /* 11 */ [24, 'What we know now', (g, s) => {
    const o = {...L, base: 330}; board(g, 3, o); play(g, SWEEP, 999, {...o, sorted: true}); g.say(on(s, .2), 212, 38, 'And the other sizes?', {tone: 'big', size: 22, w: 400}); g.stack(s, [[1.4, 'With $5$, $9$, $13,\\dots$ chips some games go wrong.', {tone: 'red'}], [5, 'With an even number, the last moves can find **four** chips on a spot. Then there is a choice, and it can be a bad one.', {tone: 'blue'}], [11, 'Bundles work as well: move $r$ chips each way at a time, and start with $r(4m-1)$ chips.', {tone: 'gold'}]]);
  }]
]};
});
