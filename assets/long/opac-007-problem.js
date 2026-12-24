longFilms.add('opac-007-problem', K => {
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

const TWOS = game({n: 4, need: 2, seed: 3}), SIXES = game({n: 6, need: 2, seed: 4}), ONE = game({n: 8, need: 4, seed: 2, first: [[1, 3, 4, 6]]}), TWO = game({n: 8, need: 4, seed: 9, first: [[2, 5, 7, 8]]}), SA = game({n: 6, need: 4, seed: 1, first: [[1, 2, 3, 4]]}), SB = game({n: 6, need: 4, seed: 1, first: [[1, 2, 5, 6]]}), BIG = game({n: 16, need: 4, seed: 4});
const S = {cx: 212, dx: 80, r: 16, base: 352, each: 2.2, sorted: true}, L = {cx: 212, dx: 44, r: 9.8, base: 374, each: .95, sorted: true}, T = {cx: 212, dx: 57, r: 18, base: 330, each: 1.1, sorted: true}, ENDS = [[4, 1], [5, 5], [6, 15], [7, 35], [8, 1], [9, 25]];
return {name: 'Sorting four at a time: the problem', poster: 100, logic: {games: [TWOS, SIXES, ONE, TWO, SA, SB, BIG].map(log), ENDS}, scenes: [
  /* 1 */ [20, 'A game that sorts', (g, s) => {
    board(g, 3, T); play(g, SIXES, 0, T); g.say(on(s, .2), 212, 40, 'Six numbered chips on one spot', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Here is a simple game. Pick any **two** chips on the same spot.', {tone: 'blue'}], [5, 'The smaller one steps left. The larger one steps right.', {tone: 'gold'}], [9.4, 'Go on until no two chips share a spot.'], [13, 'It is called **labelled chip-firing**.', {}]]);
  }],
  /* 2 */ [26, 'A game that sorts', (g, s) => {
    board(g, 3, T); play(g, SIXES, s - 1, {...T, each: 19 / SIXES.moves.length}); g.say(on(s, .2), 212, 40, 'Play it with any choices you like.', {tone: 'bare', size: 20, w: 400}); g.stack(s, [[1, 'It takes ' + SIXES.moves.length + ' moves.'], [8, 'The chips cross over and turn back.', {tone: 'blue'}], [20.4, 'At the end they stand **in order**, one on each spot.', {tone: 'gold'}]]);
  }],
  /* 3 */ [21, 'A game that sorts', (g, s) => {
    board(g, 3, T); play(g, SIXES, 999, T); g.say(on(s, .2), 212, 40, 'Is that luck?', {tone: 'big', size: 23, w: 400}); g.stack(s, [[1.4, 'No. Sam Hopkins, Thomas McConville and James Propp proved it in 2016:', {tone: 'blue'}], [5.4, 'With an **even** number of chips, this game always sorts, whatever you choose.', {tone: 'green'}], [10, 'With three chips it can already go wrong.', {tone: 'red'}], [14, 'Then they changed the rules, and tested new games. Some seemed to sort too.', {tone: 'gold'}]]);
  }],
  /* 4 */ [24, 'Four at a time', (g, s) => {
    board(g, 2, S); play(g, cut(ONE, 0, 1), s - 6, {...S, each: 8, sorted: false}); g.say(on(s, .2), 212, 40, 'The new game: eight chips', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Pick any **four** chips on the same spot. Call them $a<b<c<d$.', {tone: 'blue'}], [5.8, 'Here: $1$, $3$, $4$ and $6$.', {tone: 'gold'}], [8.4, 'The two smallest step left:\n$a,b:\\ k\\to k-1$', {tone: 'green'}], [11.6, 'The two largest step right:\n$c,d:\\ k\\to k+1$', {tone: 'green'}], [17, 'Stop when no spot has four chips.']]);
  }],
  /* 5 */ [20, 'Four at a time', (g, s) => {
    board(g, 2, S); play(g, cut(ONE, 1), s - 1, S); const t = 1 + (ONE.moves.length - 1) * S.each; g.say(on(s, .2), 212, 40, 'Play on.', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'Every move takes four chips from one spot.'], [t + .4, 'Two chips on each spot, and nothing on spot $0$.', {tone: 'blue'}], [t + 3.6, 'Read from left to right: $1,2\\,|\\,3,4\\,|\\,5,6\\,|\\,7,8$. **In order!**', {tone: 'gold'}]]);
  }],
  /* 6 */ [20, 'Four at a time', (g, s) => {
    board(g, 2, S); play(g, TWO, s - 1.4, S); const t = 1.4 + TWO.moves.length * S.each; g.say(on(s, .2), 212, 40, 'Again, with other choices', {tone: 'bare', size: 20.5, w: 400}); g.stack(s, [[1, 'The first move takes $2$, $5$, $7$ and $8$.', {tone: 'blue'}], [t + .4, 'Exactly the same ending!', {tone: 'gold', size: 20}]]);
  }],
  /* 7 */ [25, 'When it goes wrong', (g, s) => {
    const a = {...S, base: 176, r: 12.5, dx: 70, sorted: false, each: 3}, b = {...a, base: 366}; board(g, 1, a); play(g, SA, s - 4, a); g.fade(on(s, 9), () => { board(g, 1, b); play(g, SB, s - 11, b); }); g.say(on(s, .2), 80, 60, 'first game', {tone: 'bare', size: 17, w: 130}); g.say(on(s, 9), 80, 250, 'second game', {tone: 'bare', size: 17, w: 130});
    g.stack(s, [[.6, 'Now try **six** chips.', {size: 20}], [3.6, 'First game: take $1,2,3,4$. Then nothing can move. The chips $5$ and $6$ are stuck behind.', {tone: 'red'}], [10.6, 'Second game: take $1,2,5,6$. This one is in order.', {tone: 'green'}], [17, 'Two games, two endings. With six chips your choices matter.', {tone: 'gold'}]]);
  }],
  /* 8 */ [24, 'When it goes wrong', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Play **every** possible game. Count the different endings.', {tone: 'bare', size: 21, w: 610}); ENDS.forEach(([n, e], i) => g.fade(go(s, 2 + i * 1.2, 2.5 + i * 1.2), () => { const x = 95 + i * 90, win = e === 1; g.box(x - 36, 78, 72, 42, C.paper, C.line, 8, 2); g.text(x, 99, n, 21); g.box(x - 36, 128, 72, 60, win ? C.gold : C.mint, win ? C.brown : C.teal, 8, 2.2); g.text(x, 158, e, 27); }));
    g.say(on(s, 2), 110, 218, 'top: number of chips', {tone: 'bare', size: 16.5, w: 200}); g.say(on(s, 2.6), 350, 218, 'below: number of endings', {tone: 'bare', size: 16.5, w: 220}); g.say(on(s, 10), 320, 266, 'With $4$ and $8$ chips there is only one ending.', {w: 580, size: 19, tone: 'blue'}); g.say(on(s, 14), 320, 332, '$4,\\ 8,\\ 12,\\ 16,\\ 20,\\ \\dots$', {w: 400, size: 25, tone: 'gold'}); g.say(on(s, 17.4), 320, 392, 'Is it the whole four times table?', {w: 580, tone: 'bare', size: 19.5});
  }],
  /* 9 */ [27, 'The question', (g, s) => {
    board(g, 4, L); play(g, BIG, s - 1, L); g.say(on(s, .2), 212, 24, 'Sixteen chips, played at random', {tone: 'bare', size: 19, w: 400}); g.stack(s, [[1, '$16=4\\times4$, so this pile should sort.', {tone: 'blue'}], [6, 'It takes ' + BIG.moves.length + ' moves, and most of them are free choices.'], [1 + BIG.moves.length * L.each + .5, 'In order again, in pairs!', {tone: 'gold', size: 20}]]);
  }],
  /* 10 */ [21, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 40, 'The question of Hopkins, McConville and Propp', {tone: 'bare', size: 21, w: 600}); g.stack(s, [[1.6, 'Start with $n$ numbered chips on spot $0$, where $n$ is in the four times table: $n\\equiv0\\pmod4$.', {tone: 'blue', size: 19}], [6.4, 'Is the final picture **always the same**?', {tone: 'gold', size: 20.5}], [9.6, 'Is it always in order? If $a<b$, then $a$ is never to the right of $b$.', {tone: 'gold', size: 20.5}], [14.4, 'It is OPAC-007 on the list of Open Problems in Algebraic Combinatorics.', {}]], {x: 320, w: 540, top: 90, gap: 16});
  }],
  /* 11 */ [26, 'The question', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Isn’t it just the two-chip game, doubled?', {tone: 'big', size: 23, w: 580}); [[150, [[1, 2], [3, 4]], 1.6], [470, [[1, 3], [4, 6]], 7]].forEach(([x, B, a], q) => g.fade(on(s, a), () => B.forEach((b, i) => { const X = x + (i ? 58 : -58); g.box(X - 44, 84, 88, 58, null, q ? C.red : C.teal, 12, 2.4); b.forEach((v, j) => chip(g, X + (j ? 20 : -20), 113, 17, v, ...HUES[q ? 4 : 0])); })));
    g.say(on(s, 1.6), 150, 190, 'If chips always moved in fixed pairs, yes.', {w: 260, tone: 'green'}); g.say(on(s, 7), 470, 194, 'But a move can break up the pairs: here $1$ goes with $3$.', {w: 270, tone: 'red'}); g.stack(s, [[12, 'So the partners keep changing. A proof for two chips doesn’t simply carry over.', {tone: 'blue'}], [17, 'And one bad choice could spoil the order for ever, as it does with six chips.'], [21.4, 'Something must protect the four times table.', {tone: 'gold', size: 20}]], {x: 320, w: 560, top: 246, bottom: 426, gap: 8});
  }],
  /* 12 */ [19, 'The question', (g, s) => {
    board(g, 2, S); play(g, ONE, s - 1, {...S, each: 1.6}); g.say(on(s, .2), 212, 36, 'The problem in one picture', {tone: 'big', size: 21, w: 400}); g.stack(s, [[1, 'Four chips on a spot: two smallest left, two largest right.'], [5, 'Does a pile of $4,8,12,\\dots$ chips **always** sort itself?', {tone: 'gold'}], [9.4, 'Yes. Caroline Klivans and Patrick Liscio proved it in 2020. **The next film shows how.**', {tone: 'green'}]]);
  }]
]};
});
