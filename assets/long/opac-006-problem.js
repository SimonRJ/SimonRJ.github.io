longFilms.add('opac-006-problem', K => {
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

const ONE = game({n: 7, need: 3, seed: 1, first: [[2, 4, 6]]}), TWO = game({n: 7, need: 3, seed: 5, first: [[1, 2, 3]]}), FIVE = span(400).map(k => game({n: 5, need: 3, seed: k})).find(G => G.states.at(-1)[2] > G.states.at(-1)[3]), BIG = game({n: 11, need: 3, seed: 8});
const S = {cx: 212, dx: 80, r: 16.5, base: 350, each: 2.1, sorted: true}, L = {cx: 212, dx: 56, r: 13.5, base: 360, each: .85, sorted: true}, ENDS = [[3, 1], [4, 3], [5, 3], [6, 13], [7, 1], [8, 29], [9, 4]];
return {name: 'The pile that sorts itself: the problem', poster: 88, logic: {games: [ONE, TWO, FIVE, BIG].map(log), ENDS}, scenes: [
  /* 1 */ [19, 'Chips on a line', (g, s) => {
    board(g, 2, S); span(7).forEach(c => { const p = at(Array(7).fill(0), c, S), k = go(s, 1.4 + c * .35, 1.9 + c * .35); g.fade(k, () => g.disc(p[0], p[1] - 60 * (1 - k), S.r, C.mint, C.teal, 2)); }); g.say(on(s, .2), 212, 40, 'A pile of chips on a number line', {tone: 'big', size: 22, w: 400});
    g.stack(s, [[1.4, 'Put some chips on spot $0$. If a spot gets too crowded, chips move to the neighbours.', {tone: 'blue'}], [6.4, 'This is called **chip-firing**. It is a model of how sand slides and how crowding spreads.'], [12, 'Will it ever settle? And does the order of the moves matter?', {tone: 'gold'}]]);
  }],
  /* 2 */ [22, 'Chips on a line', (g, s) => {
    const G = cut(TWO, 0, 3); board(g, 2, S); play(g, G, s - 2.4, {...S, blank: true, each: 4.2, sorted: false}); g.say(on(s, .2), 212, 40, 'The rule in this problem', {tone: 'bare', size: 20.5, w: 400});
    g.stack(s, [[1, 'A spot with **three or more** chips can fire.', {tone: 'gold'}], [4.4, 'Take three chips. One steps left, one steps right, and one stays.', {tone: 'blue'}], [9.6, 'Stop when no spot has three chips.'], [14.4, 'With blank chips it is known that every game stops, always with the **same** picture.', {tone: 'green'}]]);
  }],
  /* 3 */ [25, 'Numbers on the chips', (g, s) => {
    board(g, 2, S); const G = cut(ONE, 0, 1); play(g, G, s - 6, {...S, each: 9, sorted: false}); g.say(on(s, .2), 212, 40, 'Now write a number on each chip.', {tone: 'bare', size: 20.5, w: 400});
    g.stack(s, [[1, 'Pick any three chips on the same spot. Call them $a<b<c$.', {tone: 'blue'}], [5.6, 'Here we pick $2$, $4$ and $6$.', {tone: 'gold'}], [9, 'The **smallest** steps left:\n$a:\\ k\\to k-1$', {tone: 'green'}], [12, 'The **largest** steps right:\n$c:\\ k\\to k+1$', {tone: 'green'}], [15, 'The middle one, $b$, stays on spot $k$.'], [19, 'You choose which three. So there are many different games.', {tone: 'gold'}]]);
  }],
  /* 4 */ [22, 'Numbers on the chips', (g, s) => {
    board(g, 2, S); play(g, cut(ONE, 1), s - 1, {...S, each: 2.5}); g.say(on(s, .2), 212, 40, 'Play on until nothing can move.', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Every move needs three chips on one spot.'], [6, 'Small numbers drift left. Large numbers drift right.', {tone: 'blue'}], [14.6, 'Stop. No spot has three chips.', {}], [17, 'Read from left to right: the chips are **in order**!', {tone: 'gold'}]]);
  }],
  /* 5 */ [21, 'Numbers on the chips', (g, s) => {
    board(g, 2, S); play(g, ONE, 999, S); const st = ONE.states.at(-1); g.say(on(s, .2), 212, 40, 'What does “in order” mean?', {tone: 'bare', size: 20.5, w: 400}); g.halo(on(s, 5), ...at(st, 1, S), 21, s, C.blue); g.halo(on(s, 5), ...at(st, 2, S), 21, s, C.blue);
    g.stack(s, [[1, 'No chip has a smaller chip further to its right.', {tone: 'green'}], [5, 'Two chips may share a spot, like $2$ and $3$. Then neither is first.', {tone: 'blue'}], [10, 'Mathematicians say **weakly sorted**: if $a<b$, then $a$ is not to the right of $b$.', {tone: 'gold'}]]);
  }],
  /* 6 */ [22, 'Does the order matter?', (g, s) => {
    board(g, 2, S); play(g, TWO, s - 2, {...S, each: 2.5}); g.say(on(s, .2), 212, 40, 'Start again. Choose differently.', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'This time the first move takes $1$, $2$ and $3$.', {tone: 'blue'}], [6, 'The chips take other paths.'], [17.4, 'But they end in **exactly the same place**.', {tone: 'gold', size: 19.5}]]);
  }],
  /* 7 */ [23, 'Does the order matter?', (g, s) => {
    board(g, 2, S); play(g, FIVE, s - 2, {...S, each: 3, sorted: false}); const st = FIVE.states.at(-1), t = 2 + FIVE.moves.length * 3; g.say(on(s, .2), 212, 40, 'Try it with five chips.', {tone: 'bare', size: 20.5, w: 400}); [2, 3].forEach(c => g.halo(on(s, t + .6), ...at(st, c, S), 21, s, C.red));
    g.stack(s, [[1, 'The same rule, with a smaller pile.'], [t + .6, 'Look: $3$ is to the right of $4$. This game did **not** sort.', {tone: 'red'}], [t + 5, 'Other games with five chips do sort. So here your choices matter.', {tone: 'gold'}]]);
  }],
  /* 8 */ [26, 'Does the order matter?', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Play **every** possible game. Count the different endings.', {tone: 'bare', size: 21, w: 610}); ENDS.forEach(([n, e], i) => g.fade(go(s, 2 + i * 1.1, 2.5 + i * 1.1), () => { const x = 76 + i * 81, win = e === 1; g.box(x - 34, 78, 68, 42, C.paper, C.line, 8, 2); g.text(x, 99, n, 21); g.box(x - 34, 128, 68, 60, win ? C.gold : C.mint, win ? C.brown : C.teal, 8, 2.2); g.text(x, 158, e, 27); }));
    g.say(on(s, 2), 100, 218, 'top: number of chips', {tone: 'bare', size: 16.5, w: 200}); g.say(on(s, 2.6), 330, 218, 'below: number of endings', {tone: 'bare', size: 16.5, w: 220}); g.say(on(s, 10.6), 320, 266, 'Only $3$ and $7$ have a single ending. For $8$ chips there are 29!', {w: 580, size: 19, tone: 'blue'}); g.say(on(s, 15), 320, 334, '$3,\\ 7,\\ 11,\\ 15,\\ 19,\\ \\dots$', {w: 400, size: 25, tone: 'gold'}); g.say(on(s, 18), 320, 392, 'Going up in fours. Could these be the sizes that always sort?', {w: 580, tone: 'bare', size: 19});
  }],
  /* 9 */ [25, 'The question', (g, s) => {
    board(g, 3, L); play(g, BIG, s - 1, L); g.say(on(s, .2), 212, 32, 'Eleven chips, played at random', {tone: 'bare', size: 20, w: 400}); g.stack(s, [[1, '$11=4\\times2+3$, so this pile should sort.', {tone: 'blue'}], [6, 'There are 19 moves, and many of them are free choices.'], [18.4, 'In order again!', {tone: 'gold', size: 21}]]);
  }],
  /* 10 */ [21, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 40, 'Sam Hopkins, Thomas McConville and James Propp asked it in 2016.', {tone: 'bare', size: 19.5, w: 610}); g.stack(s, [[2, 'Start with $n$ numbered chips on spot $0$.', {tone: 'blue', size: 19.5}], [4.6, 'Suppose $n\\equiv 3\\pmod 4$. That means $n=3,7,11,15,\\dots$', {size: 19.5}], [8.6, 'Is the final picture **always the same**, whatever you choose?', {tone: 'gold', size: 20.5}], [12, 'And are the chips **always in order**?', {tone: 'gold', size: 20.5}], [16, 'It is OPAC-006 on the list of Open Problems in Algebraic Combinatorics.', {}]], {x: 320, w: 540, top: 84, gap: 14});
  }],
  /* 11 */ [26, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Why is it hard?', {tone: 'big', size: 24, w: 500}); g.stack(s, [[1.4, 'With **blank** chips, two moves can swap places and nothing changes. That is why the picture is always the same.', {tone: 'green'}], [7.4, 'With numbers, that breaks. If four chips share a spot, taking $1,2,3$ or $2,3,4$ leads to different futures.', {tone: 'red'}], [13.4, 'One wrong step could put two chips out of order for ever. With five chips, it does.'], [18.4, 'So why should it never go wrong with $7$, $11$ or $15$?', {tone: 'gold', size: 20}]], {x: 320, w: 540, top: 76, gap: 14});
  }],
  /* 12 */ [20, 'The question', (g, s) => {
    board(g, 2, S); play(g, ONE, s - 1, {...S, each: 1.3}); g.say(on(s, .2), 212, 36, 'The problem in one picture', {tone: 'big', size: 21, w: 400}); g.stack(s, [[1, 'Three chips on a spot: smallest left, largest right, middle stays.'], [5, 'Does a pile of $3,7,11,\\dots$ chips **always** sort itself?', {tone: 'gold'}], [10, 'Yes. Caroline Klivans and Patrick Liscio proved it in 2020. **The next film shows how.**', {tone: 'green'}]]);
  }]
]};
});
