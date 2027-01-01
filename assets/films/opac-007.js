films.short('opac-007', ({minus, sum, span, choose, dice, C, go, mix, card, list}) => {
  // A move picks 2r chips on one spot: the r smallest step left, and the r largest step right.
  function game(n, r, seed, first = []) {
    const roll = dice(seed), where = Array(n).fill(0), moves = [], states = [where.slice()];
    for (;;) {
      const spots = [...new Set(where)].filter(p => where.filter(q => q === p).length >= 2 * r); if (!spots.length) return {n, r, moves, states};
      const p = spots[Math.floor(roll() * spots.length)], here = span(n).filter(c => where[c] === p), pick = first[moves.length]?.map(c => c - 1) ?? here.map(c => [roll(), c]).sort((a, b) => a[0] - b[0]).slice(0, 2 * r).map(a => a[1]).sort((a, b) => a - b);
      pick.forEach((c, i) => { where[c] += i < r ? -1 : 1; }); moves.push({p, pick}); states.push(where.slice());
    }
  }
  const ONE = game(8, 2, 2, [[1, 3, 4, 6]]), TWO = game(8, 2, 9, [[2, 5, 7, 8]]), SIXA = game(6, 2, 1, [[1, 2, 3, 4]]), SIXB = game(6, 2, 1, [[1, 2, 5, 6]]), BASE = game(4, 1, 3), BIG = game(16, 2, 4), log = g => [g.n, g.r, g.moves.map(m => m.pick.map(c => c + 1)), g.states.at(-1)];
  const spot = (state, c, o) => [290 + state[c] * o.dx, o.base - state.slice(0, c).filter(p => p === state[c]).length * Math.min(o.r * 2.08, 310 / state.filter(p => p === state[c]).length) - o.r - 4];
  const board = (g, reach, o) => { g.line([[290 - (reach + .5) * o.dx, o.base], [290 + (reach + .5) * o.dx, o.base]], C.line, 3); span(2 * reach + 1).forEach(i => g.text(290 + (i - reach) * o.dx, o.base + 20, minus(i - reach), 19, C.soft, 'center', 500)); };
  function play(g, G, s, o) {
    const k = Math.min(G.moves.length, Math.max(0, Math.floor(s / o.each))), m = G.moves[k], f = m && s >= 0 ? (s - k * o.each) / o.each : 0, a = G.states[k], b = G.states[k + 1] || a, slide = go(f, .35, .85);
    span(G.n).forEach(c => { const p = spot(a, c, o), q = spot(b, c, o), hot = m && f > .02 && f < .95 && m.pick.includes(c), done = !m && o.sorted; tile(g, mix(p[0], q[0], slide), mix(p[1], q[1], slide) - (hot ? Math.sin(Math.PI * slide) * 26 : 0), o.r, c + 1, hot ? C.gold : done ? C.deep : C.mint, hot ? C.brown : C.teal, done ? '#fff' : C.ink); });
  }
  const S = {dx: 100, r: 19, base: 350, each: 1.2, sorted: true}, cut = (G, a, b = G.moves.length) => ({...G, moves: G.moves.slice(a, b), states: G.states.slice(a, b + 1)});
  const tile = (g, x, y, r, ...a) => card(g, x, y, r * 1.94, ...a);
  return {name: 'Sorting four at a time', facts: {games: [ONE, TWO, SIXA, SIXB, BASE, BIG].map(log), endings: 15}, scenes: [
    [5, 'p', ['Eight numbered chips at place $0$ of a line'], (g, s) => { board(g, 2, S); span(8).forEach(c => { const p = spot(Array(8).fill(0), c, S), k = go(s, .3 + c * .28, .8 + c * .28); g.fade(k, () => tile(g, p[0], p[1] - 60 * (1 - k), S.r, c + 1)); }); }],
    [8, 'p', ['A move: choose four chips at the same place.', [2, 'The two smallest go left, the two largest go right.', '']], (g, s) => { board(g, 2, S); play(g, cut(ONE, 0, 1), s - 1, {...S, each: 3.6, sorted: false}); g.fade(go(s, 1.4, 1.8), () => g.text(120, 60, 'pick 1, 3, 4 and 6', 22, C.brown)); g.fade(go(s, 4.8, 5.2), () => { g.text(170, 250, '1 and 3 go left', 20, C.soft); g.text(420, 250, '4 and 6 go right', 20, C.soft); }); }],
    [8.5, 'p', ['Go on until no place has four chips: sorted, in pairs.'], (g, s) => { board(g, 2, S); play(g, cut(ONE, 1), s - .3, S); }],
    [10, 'p', ['With six chips it can fail: $15$ different ends are possible.', [4, 'The problem: does it always work when $4\\mid n$?', 'gold']], (g, s) => { const o = {...S, each: 2.4, sorted: false}, first = s < 4.6; board(g, 2, S); play(g, first ? SIXA : SIXB, first ? s - .5 : s - 5.1, o); g.text(110, 60, first ? 'one way' : 'another way', 23, C.brown); }],
    [9.5, 's', ['First a simpler game: two chips meet, one goes each way.', [4, 'It always ends sorted, with one chip at each place.', '']], (g, s) => { const o = {...S, r: 26, base: 330, each: 7 / BASE.moves.length}; board(g, 2, o); play(g, BASE, s - .8, o); }],
    [10, 's', ['The game with four chips is the same game, doubled.', [4, 'It ends with two chips at each place.', '']], (g, s) => { const a = {...S, r: 17, base: 130}, b = {...S, r: 17, base: 330}; board(g, 2, a); board(g, 2, b); g.fade(go(s, .3, .8), () => { play(g, BASE, 99, a); g.text(290, 28, 'two chips meet', 20, C.soft); }); g.fade(go(s, 3, 3.5), () => { play(g, ONE, 99, b); g.text(290, 216, 'four chips meet', 20, C.soft); }); }],
    [9.5, 's', ['No smaller chip ends to the right of a larger one.', [3, 'So only one arrangement is left, for every $n=4k$.', ''], [5, 'Yes: Klivans and Liscio, refereed, 2022', 'green']], (g, s) => { board(g, 2, S); [-2, -1, 1, 2].forEach((p, i) => { [0, 1].forEach(q => { const x = 290 + p * 100, y = S.base - S.r - 4 - q * S.r * 2.08; g.box(x - S.r * .97, y - S.r * .97, S.r * 1.94, S.r * 1.94, C.paper, C.teal, 7, 2); g.fade(go(s, 2.4 + i * .8 + q * .3, 2.8 + i * .8 + q * .3), () => tile(g, x, y, S.r, 2 * i + q + 1, C.deep, C.teal, '#fff')); }); }); g.fade(go(s, 6.6, 7.1), () => g.text(290, 160, 'no other choice', 27, C.deep)); }]
  ]};
});
