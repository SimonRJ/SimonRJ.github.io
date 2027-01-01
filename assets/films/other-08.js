films.short('other-08', ({mod, span, C, go, mix, list, unsolved}) => {
  const TURN = 2 * Math.PI, HUES = [C.blue, C.rust, C.plum], at = (cx, cy, r, u) => [cx + r * Math.sin(TURN * u), cy - r * Math.cos(TURN * u)];
  const SPEED = [1, 2, 4], gap = (a, b) => { const d = mod(a - b, 1); return Math.min(d, 1 - d); };
  // The nearest other runner, in laps, at time t minutes.
  const nearest = (v, i, t) => Math.min(...v.filter((_, j) => j !== i).map(w => gap(v[i] * t, w * t)));
  function track(g, cx, cy, r) { g.disc(cx, cy, r, null, C.faint, 26); g.disc(cx, cy, r + 13, null, C.line, 2); g.disc(cx, cy, r - 13, null, C.line, 2); g.line([[cx, cy - r - 13], [cx, cy - r + 13]], C.ink, 3); }
  const wedge = (g, cx, cy, r, u, w, colour) => g.arc(cx, cy, r, TURN * (u - w) - Math.PI / 2, TURN * (u + w) - Math.PI / 2, colour, 24);
  // t in minutes. who: the runner whose clear stretch is shown.
  function race(g, t, who = -1, show = 1) {
    track(g, 200, 200, 150); const near = who >= 0 ? nearest(SPEED, who, t) : 0, clear = near >= 1 / 3 - 1e-9;
    if (who >= 0) g.fade(show, () => wedge(g, 200, 200, 150, SPEED[who] * t, 1 / 3, clear ? '#35dcb480' : '#ff9d5c70'));
    SPEED.map((v, i) => i).reverse().forEach(i => { const p = at(200, 200, 150, SPEED[i] * t); g.disc(...p, i === who ? 19 : 15, HUES[i], '#fff', 2.5); g.text(p[0], p[1], SPEED[i], i === who ? 21 : 17, '#fff', 'center', 700); });
    g.text(200, 190, Math.round(60 * t) + ' s', 38); g.text(200, 226, 'after the start', 18, C.soft, 'center', 500);
    if (who >= 0) g.fade(show, () => { g.text(476, 70, 'nearest runner', 20, C.soft, 'center', 500); g.text(476, 112, near.toFixed(2), 44, clear ? C.deep : C.red, 'center', 700); g.text(476, 148, 'of a lap', 20, C.soft, 'center', 500); g.text(476, 218, 'needs ⅓ ≈ 0.33', 21, C.brown); if (clear) { g.box(406, 262, 140, 50, C.mint, C.teal, 25, 2.5); g.text(476, 288, 'lonely!', 25, C.deep, 'center', 700); } });
  }
  const moment = (from, to) => (g, s, d) => mix(from, to, Math.min(1, s / d));
  const stop = (who, from, to, d) => (g, s) => race(g, mix(from, to, go(s, .6, d)), who, go(s, 0, .5));
  // A crowd of k runners for the picture of the general question, at a time when runner 0 is lonely.
  const crowd = (g, cx, cy, r, k) => { track(g, cx, cy, r); wedge(g, cx, cy, r, 0, 1 / k, '#35dcb480'); span(k - 1).forEach(i => { const u = 1 / k + i * (1 - 2 / k) / Math.max(1, k - 2); g.disc(...at(cx, cy, r, k === 2 ? .5 : u), 9, C.rust, '#fff', 2); }); g.disc(cx, cy - r, 12, C.deep, '#fff', 2); };
  const PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29];
  const LONELY = [[2, 1 / 6], [1, 1 / 3], [0, 1 / 2]];
  return {name: 'The lonely runner', facts: {speed: SPEED, lonely: LONELY.map(([i, t]) => [SPEED[i], t, nearest(SPEED, i, t)]), product: PRIMES.reduce((a, b) => a * b)}, scenes: [
    [7, 'p', ['Three runners on a circle, with constant speeds $1$, $2$ and $4$'], (g, s) => { race(g, Math.max(0, s - 1.6) / 60); SPEED.forEach((v, i) => g.fade(go(s, .3 + i * .5, .8 + i * .5), () => { g.disc(428, 120 + i * 62, 17, HUES[i]); g.text(428, 120 + i * 62, v, 20, '#fff', 'center', 700); g.text(456, 120 + i * 62, v > 1 ? 'laps a minute' : 'lap a minute', 18, C.soft, 'left', 500); })); }],
    [9.5, 'p', ['Lonely: no other runner within $\\frac13$ of the circle', [4, 'After $10$ seconds the fastest one is lonely.', '']], stop(2, 5.4 / 60, LONELY[0][1], 6.5)],
    [7.5, 'p', ['After $20$ seconds the middle one is lonely.'], stop(1, LONELY[0][1], LONELY[1][1], 5.5)],
    [9, 'p', ['For $n$ runners the distance is $\\frac1n$.', [3, 'The conjecture: everyone is lonely at some time, for all speeds.', 'gold']], (g, s) => { [[3, '⅓'], [5, '⅕'], [10, '¹⁄₁₀']].forEach(([k, w], i) => g.fade(go(s, .3 + i * 1.4, .8 + i * 1.4), () => { const x = 104 + i * 186; crowd(g, x, 150, 66, k); g.text(x, 152, w, 32); g.text(x, 262, k + ' runners', 21, C.soft); })); g.fade(go(s, 5.4, 6), () => g.text(290, 340, 'any number of runners, any speeds?', 27, C.brown)); }],
    [9, 'k', ['Proved for up to $15$ runners', [3, 'From $8$ on with the help of a computer', '']], (g, s) => { span(14).forEach(i => { const n = i + 2, x = 34 + i * 38, k = go(s, .3 + i * .28, .7 + i * .28), hand = n <= 7; g.fade(k, () => { g.box(x, 210 - i * 9, 33, 60 + i * 9, hand ? C.mint : C.sky, hand ? C.teal : C.blue, 4, 2); g.text(x + 16, 190 - i * 9, n, 19); g.tick(x + 16, 245, 8, hand ? C.deep : C.blue, 4); }); }); g.line([[24, 271], [560, 271]], C.line, 3); g.fade(go(s, 2.2, 2.7), () => g.text(146, 300, 'done by 2008', 19, C.deep)); g.fade(go(s, 4.4, 4.9), () => g.text(412, 300, 'with computers, since 2025', 19, C.blue)); g.fade(go(s, 6, 6.5), () => g.text(290, 356, '14 and 15 are from a 2026 preprint by Jaan Allikvere.', 19, C.soft, 'center', 500)); }],
    [11, 'k', ['If some speeds never worked, many primes would divide', [.1, 'their product. But another bound says it is not that large.', ''], [5, 'So for these $n$ such speeds cannot exist.', 'green']], (g, s) => { g.line([[340, 60], [340, 150]], C.red, 5); g.text(352, 78, 'the most it can be', 20, C.red, 'left'); PRIMES.forEach((p, i) => { const k = go(s, .8 + i * .55, 1.2 + i * .55), w = 50; g.fade(k, () => { g.box(40 + i * w, 96, w - 3, 44, i * w >= 300 ? C.blush : C.gold, i * w >= 300 ? C.red : C.brown, 4, 2); g.text(40 + i * w + w / 2 - 1, 119, '×' + p, 19); }); }); g.fade(go(s, 7, 7.5), () => { g.cross(290, 220, 20, C.red, 7); g.text(290, 278, 'too big: impossible!', 28, C.red); }); g.fade(go(s, 8, 8.5), () => g.text(290, 350, 'the real proof uses dozens of primes, in this way', 18, C.soft, 'center', 500)); }],
    [9, 'l', ['Left to do: one proof for every number of runners', [3, '$16$ and $17$: claimed in two reports, not confirmed', '']], (g, s) => span(20).forEach(i => g.fade(go(s, .1 + i * .15, .5 + i * .15), () => { const n = i + 2, x = 20 + i % 10 * 58, y = 60 + Math.floor(i / 10) * 110, a = n <= 15 ? 2 : n <= 17 ? 1 : 0; g.box(x, y, 50, 74, [C.paper, C.gold, C.mint][a], [C.rust, C.brown, C.teal][a], 7, 2.5); g.text(x + 25, y + 24, n === 21 ? '…' : n, 24); if (a === 2) g.tick(x + 25, y + 53, 10, 4, C.teal); else g.text(x + 25, y + 54, '?', 24, C.brown); }))]
  ]};
});
