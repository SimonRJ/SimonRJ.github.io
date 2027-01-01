films.short('opac-006', ({mod, minus, sum, span, choose, dice, C, go, mix, card, list}) => {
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
  const chip = (g, x, y, r, ...a) => card(g, x, y, r * 1.94, ...a);
  return {name: 'Sorting by chip-firing', facts: {ends: [ONE, TWO, FIVE, BIG].map(g => g.states.at(-1)), fires: [fires(ONE), fires(TWO)], games: [ONE, TWO, FIVE, BIG].map(g => [g.n, g.moves.map(m => m.three.map(c => c + 1))]), count: COUNT}, scenes: [
    [5.5, 'p', ['Seven numbered chips at place $0$ of a line'], (g, s) => { board(g, 2, S); span(7).forEach(c => { const p = place(Array(7).fill(0), c, S), k = go(s, .3 + c * .3, .8 + c * .3); g.fade(k, () => chip(g, p[0], p[1] - 60 * (1 - k), S.r, c + 1)); }); }],
    [8.5, 'p', ['A move: choose three chips at the same place.', [2, 'The smallest goes left, the largest goes right.', '']], (g, s) => { board(g, 2, S); play(g, {...ONE, moves: ONE.moves.slice(0, 1), states: ONE.states.slice(0, 2)}, s - 1.2, {...S, each: 3.4, sorted: false}); g.fade(go(s, 1.6, 2), () => { g.text(120, 60, 'pick 2, 4 and 6', 22, C.brown); }); g.fade(go(s, 4.6, 5), () => { g.text(190, 270, '2 goes left', 20, C.soft); g.text(400, 270, '6 goes right', 20, C.soft); }); }],
    [10, 'p', ['Go on until no place has three chips: they are sorted.'], (g, s) => { board(g, 2, S); play(g, {...ONE, moves: ONE.moves.slice(1), states: ONE.states.slice(1)}, s - .3, S); }],
    [10, 'p', ['Other choices on the way, but the same end', [6, 'The problem: is it sorted for every $n\\equiv3\\pmod4$?', 'gold']], (g, s) => { board(g, 2, S); play(g, TWO, s - .4, S); }],
    [9.5, 's', ['First: each place always has the same number of moves.', [3, 'So the final piles always have the same sizes.', '']], (g, s) => { const half = 4.4, G = s < half ? ONE : TWO, o = {...S, each: .55, sorted: false}, t = s < half ? s - .5 : s - half - .4; board(g, 2, S); tally(g, fires(G, play(g, G, t, o))); g.text(90, 47, s < half ? 'first game' : 'second game', 20, C.soft); }],
    [10, 's', ['Second: small chips can only drift to the left.', [3, 'Chips $1$ and $2$ are never the largest of three.', '']], (g, s) => { board(g, 2, S); const k = Math.min(1, s / 8), G = TWO, o = {...S, each: 1.2, sorted: false}; play(g, G, s - 1.2, o); const n = Math.min(G.moves.length, Math.max(0, Math.floor((s - 1.2) / 1.2))); const f = go((s - 1.2) / 1.2 - n, .35, .85), a = G.states[n], b = G.states[n + 1] || a; [0, 1].forEach(c => { const p = place(a, c, S), q = place(b, c, S);  }); g.fade(k * 3, () => g.text(120, 60, 'watch 1 and 2', 22, C.blue)); }],
    [10, 's', ['The small chips always end in their places. So do the rest.', [4, 'Yes: Klivans and Liscio, refereed', 'green']], (g, s) => { board(g, 3, L); play(g, BIG, s - .5, {...L, each: 9 / BIG.moves.length}); }]
  ]};
});
