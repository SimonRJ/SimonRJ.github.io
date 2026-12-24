films.add('opac-006', ({mod, minus, sum, span, choose, dice, C, go, mix, chip, list}) => {
  // One game: from the pile, pick three chips on a crowded spot until there is none. where[c] is the spot of chip c + 1.
  function game(n, seed, first = []) {
    const roll = dice(seed), where = Array(n).fill(0), moves = [], states = [where.slice()];
    for (;;) {
      const all = [...new Set(where)].flatMap(p => choose(span(n).filter(c => where[c] === p), 3).map(three => ({p, three})));
      if (!all.length) return {n, moves, states};
      const m = first[moves.length] ? all.find(a => String(a.three) === String(first[moves.length].map(c => c - 1))) : all[Math.floor(roll() * all.length)];
      where[m.three[0]]--; where[m.three[2]]++; moves.push(m); states.push(where.slice());
    }
  }
  const ONE = game(7, 1, [[2, 4, 6]]), TWO = game(7, 5, [[1, 2, 3]]), FIVE = span(400).map(k => game(5, k)).find(g => g.states.at(-1)[2] > g.states.at(-1)[3]), BIG = game(11, 8);
  const fires = (g, upto) => { const f = {}; g.moves.slice(0, upto).forEach(m => { f[m.p] = (f[m.p] || 0) + 1; }); return f; };
  const place = (state, c, o) => [290 + state[c] * o.dx, o.base - state.slice(0, c).filter(p => p === state[c]).length * o.r * 2.08 - o.r - 4];
  function board(g, reach, o) { g.line([[290 - (reach + .5) * o.dx, o.base], [290 + (reach + .5) * o.dx, o.base]], C.line, 3); span(2 * reach + 1).forEach(i => g.text(290 + (i - reach) * o.dx, o.base + 20, minus(i - reach), 19, C.soft, 'center', 500)); }
  // The board s seconds into a game with one move every o.each seconds.
  function play(g, G, s, o) {
    const k = Math.min(G.moves.length, Math.max(0, Math.floor(s / o.each))), m = G.moves[k], f = m && s >= 0 ? (s - k * o.each) / o.each : 0, a = G.states[k], b = G.states[k + 1] || a, slide = go(f, .35, .85);
    span(G.n).forEach(c => { const p = place(a, c, o), q = place(b, c, o), hot = m && f > .02 && f < .95 && m.three.includes(c), done = !m && o.sorted; const lift = hot && b[c] !== a[c] ? Math.sin(Math.PI * slide) * 26 : 0;
      chip(g, mix(p[0], q[0], slide), mix(p[1], q[1], slide) - lift, o.r, c + 1, hot ? C.gold : done ? C.deep : C.mint, hot ? C.brown : C.teal, done ? '#fff' : C.ink); });
    return k + (slide > .5 ? 1 : 0);
  }
  const S = {dx: 100, r: 19, base: 350, each: 1.25, sorted: true}, L = {dx: 80, r: 15, base: 355, each: .42, sorted: true};
  const tally = (g, f) => [-1, 0, 1].forEach(p => { const x = 290 + p * 100; g.box(x - 28, 24, 56, 46, C.sand, C.rust, 8, 2); g.text(x, 47, f[p] || 0, 28, C.brown, 'center', 700); });
  const ENDS = ONE.states.at(-1), COUNT = span(5).map(i => ENDS.filter(p => p === i - 2).length);
  return {name: 'The pile that sorts itself', facts: {ends: [ONE, TWO, FIVE, BIG].map(g => g.states.at(-1)), fires: [fires(ONE), fires(TWO)], games: [ONE, TWO, FIVE, BIG].map(g => [g.n, g.moves.map(m => m.three.map(c => c + 1))]), count: COUNT}, scenes: [
    [5, 'p', 'Put seven numbered chips in one pile, on spot 0 of a number line.', (g, s) => { board(g, 2, S); span(7).forEach(c => { const p = place(Array(7).fill(0), c, S), k = go(s, .3 + c * .3, .8 + c * .3); g.fade(k, () => chip(g, p[0], p[1] - 60 * (1 - k), S.r, c + 1)); }); }],
    [7.5, 'p', 'One move: pick any three chips on the same spot. The smallest steps left, the largest steps right, and the middle one stays.', (g, s) => { board(g, 2, S); play(g, {...ONE, moves: ONE.moves.slice(0, 1), states: ONE.states.slice(0, 2)}, s - 1.2, {...S, each: 3.4, sorted: false}); g.fade(go(s, 1.6, 2), () => { g.text(120, 60, 'pick 2, 4 and 6', 22, C.brown); }); g.fade(go(s, 4.6, 5), () => { g.text(190, 270, '2 goes left', 20, C.soft); g.text(400, 270, '6 goes right', 20, C.soft); }); }],
    [9, 'p', 'Keep going until no spot holds three chips. Now read from left to right: every chip is in order.', (g, s) => { board(g, 2, S); play(g, {...ONE, moves: ONE.moves.slice(1), states: ONE.states.slice(1)}, s - .3, S); }],
    [9.5, 'p', 'Start again and choose differently. The chips take other paths, but they end in exactly the same place!', (g, s) => { board(g, 2, S); play(g, TWO, s - .4, S); }],
    [7, 'p', 'It is not always so tidy. With five chips, this game leaves chip 3 to the right of chip 4.', (g, s) => { board(g, 2, S); const k = play(g, FIVE, s - .5, {...S, each: 1.6, sorted: false}); if (k >= FIVE.moves.length) g.fade(go(s, 4.2, 4.7), () => { const a = place(FIVE.states.at(-1), 2, S), b = place(FIVE.states.at(-1), 3, S); g.disc(a[0], a[1], 24, null, C.red, 4); g.disc(b[0], b[1], 24, null, C.red, 4); g.text(290, 180, '3 and 4 are the wrong way round', 22, C.red); }); }],
    [8, 'p', 'So which piles always sort? Tests pointed to 3, 7, 11, 15 and so on, going up in fours. Is that true for ever?', (g, s) => { [3, 7, 11, 15, 19].forEach((n, i) => g.fade(go(s, .4 + i * .6, .9 + i * .6), () => { const x = 70 + i * 110; span(n).forEach(c => g.disc(x + (c % 3 - 1) * 24, 250 - Math.floor(c / 3) * 24, 10, C.mint, C.teal)); g.text(x, 290, n, 30); if (i) g.hop([x - 90, 318], [x - 20, 318], -12, 1, C.rust, 2.5); if (i) g.text(x - 55, 352, '+4', 19, C.brown); })); }],
    [9.5, 's', 'Caroline Klivans and Patrick Liscio proved it. First, count how often each spot is used. These two games both give 1, 4, 1.', (g, s) => { const half = 4.4, G = s < half ? ONE : TWO, o = {...S, each: .55, sorted: false}, t = s < half ? s - .5 : s - half - .4; board(g, 2, S); tally(g, fires(G, play(g, G, t, o))); g.text(90, 47, s < half ? 'first game' : 'second game', 20, C.soft); }],
    [7.5, 's', 'The counts never depend on your choices. So the sizes of the final piles are fixed too: 1, 2, 1, 2 and 1.', (g, s) => { board(g, 2, S); tally(g, {'-1': 1, 0: 4, 1: 1}); COUNT.forEach((n, i) => g.fade(go(s, 1 + i * .6, 1.5 + i * .6), () => { const x = 290 + (i - 2) * 100; span(n).forEach(q => g.disc(x, S.base - S.r - 4 - q * S.r * 2.08, S.r, C.paper, C.teal, 2.5)); g.text(x, 236, n, 32, C.deep, 'center', 700); })); }],
    [10, 's', 'But which chip goes where? Chips 1 and 2 can never step right, because they are never the largest of three. Small chips drift left.', (g, s) => { board(g, 2, S); const k = Math.min(1, s / 8), G = TWO, o = {...S, each: 1.2, sorted: false}; play(g, G, s - 1.2, o); const n = Math.min(G.moves.length, Math.max(0, Math.floor((s - 1.2) / 1.2))); const f = go((s - 1.2) / 1.2 - n, .35, .85), a = G.states[n], b = G.states[n + 1] || a; [0, 1].forEach(c => { const p = place(a, c, S), q = place(b, c, S); g.disc(mix(p[0], q[0], f), mix(p[1], q[1], f), 24, null, C.blue, 4); }); g.fade(k * 3, () => g.text(120, 60, 'watch 1 and 2', 22, C.blue)); }],
    [11, 's', 'The proof follows the small chips through the last moves, and shows that each one is carried home. Here are 11 chips, played at random.', (g, s) => { board(g, 3, L); play(g, BIG, s - .5, {...L, each: 9 / BIG.moves.length}); }],
    [8, 's', 'So with 3, 7, 11, 15 or any later number in the list, every game ends sorted. The proof is published in a refereed journal.', (g, s) => { [['Every order of moves', 'ends in the same place'], ['Every chip ends', 'in sorted order']].forEach((t, i) => list(g, s - i * .9, [[t, true]], {y: 110 + i * 96, x: 110, size: 25})); g.fade(go(s, 2.8, 3.4), () => g.text(290, 330, '3,  7,  11,  15,  19,  …', 34, C.deep, 'center', 700)); }]
  ]};
});
