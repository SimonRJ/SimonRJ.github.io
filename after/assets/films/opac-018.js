films.add('opac-018', ({C, go, mix}) => {
// Arrows from the middle, with y up. SMALL_SET and BIG_SET list the arrows in the order in which the mirrors make them.
const H3 = Math.sqrt(3) / 2, dot = (a, b) => a[0] * b[0] + a[1] * b[1], size = v => Math.hypot(...v);
const flip = (v, m, k = 1) => { const c = 2 * k * dot(v, m) / dot(m, m); return [v[0] - c * m[0], v[1] - c * m[1]]; };
function mirrored(start) {
  const all = start.map(v => ({v}));
  for (let i = 0; i < all.length; i++) for (let j = 0; j <= i; j++) for (const [a, b] of [[i, j], [j, i]]) {
    const v = flip(all[a].v, all[b].v);
    if (!all.some(x => size([x.v[0] - v[0], x.v[1] - v[1]]) < 1e-9)) all.push({v, from: all[a].v, mirror: all[b].v});
  }
  return all;
}
const SMALL_SET = mirrored([[1, 0], [-.5, H3]]), BIG_SET = mirrored([[1, 0], [-1.5, H3]]);
const stretchOf = (a, b) => Math.abs(dot(a, b)) / dot(a, a);                 // the shadow of b on the line of a, in lengths of a
const stepsOf = (a, b) => Math.abs(2 * dot(a, b) / dot(b, b));               // flipping a across the mirror of b moves it by this many b
const doubled = (a, b) => 2 * dot(a, b) ** 2 / dot(a, a) / dot(b, b);        // twice the square of shadow over length
const BETA = [1.5, H3], CASES = [[[1, 0], BETA], [[1, 1], [1, 0]], [[2 * H3, 0], [H3, .5]]];
const E8 = 59 / 30;
const ALPHA = C.blue, tidy = v => String(Math.round(v * 100) / 100);
const place = (o, u, v) => [o[0] + v[0] * u, o[1] - v[1] * u];
function arrow(g, a, b, colour, w = 5) {
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]); if (d < 1) return;
  const x = (b[0] - a[0]) / d, y = (b[1] - a[1]) / d, h = Math.min(w * 3, d), c = [b[0] - x * h, b[1] - y * h];
  g.line([a, [b[0] - x * h * .8, b[1] - y * h * .8]], colour, w); g.area([b, [c[0] - y * h * .45, c[1] + x * h * .45], [c[0] + y * h * .45, c[1] - x * h * .45]], colour);
}
const hue = v => size(v) > 1.2 ? C.rust : C.teal;
function mirrorLine(g, o, u, m, reach) { const n = size(m), d = [-m[1] / n * reach, m[0] / n * reach]; g.line([place(o, u, d), place(o, u, [-d[0], -d[1]])], C.plum, 3, [3, 10]); }
// The arrows of a set, made one at a time: s seconds after the start, each flip taking the given time.
function grow(g, set, o, u, s, each, w) {
  set.forEach(({v, from, mirror}, i) => { if (!from) { const k = go(s, i * .5, i * .5 + .5); arrow(g, o, place(o, u, [v[0] * k, v[1] * k]), hue(v), w); return; }
    const k = go(s, 1.4 + (i - 2) * each, 1.4 + (i - 1.25) * each); if (s < 1.4 + (i - 2) * each) return;
    if (k < 1) mirrorLine(g, o, u, mirror, 1.9); arrow(g, o, place(o, u, flip(from, mirror, k)), hue(v), w); });
}
const tips = set => { const far = Math.max(...set.map(x => size(x.v))); return set.map(x => x.v).filter(v => size(v) > far - 1e-9).sort((a, b) => Math.atan2(a[1], a[0]) - Math.atan2(b[1], b[0])); };
const bar = (g, x, y, w, h, fill, edge) => g.box(x, y, w, h, fill, edge, 3, 1.6);
// The line of stretches from 1 to 2, with a wall at 2.
const along = v => 60 + 440 * (v - 1);
function stretches(g, y, marks) {
  g.line([[along(1), y], [along(2), y]], C.line, 3); g.line([[along(2), y - 48], [along(2), y + 20]], C.red, 6); g.text(along(2), y + 42, '2', 24, C.red); g.text(along(1), y + 42, '1', 24, C.soft); g.text(along(1.5), y + 42, '1.5', 24, C.soft);
  for (const [v, words, k] of marks) g.fade(k, () => { g.disc(along(v), y, 10, C.gold, C.brown); g.text(along(v) - (v > 1.9 ? 10 : 0), y - 28, words, 20, C.ink, v > 1.9 ? 'right' : 'center'); });
}
// α, its mirror flip across β, and the whole steps of β between the two.
function steps(g, [a, b], x, y, u, s) {
  const f = flip(a, b), n = Math.round(stepsOf(a, b)), xs = [0, a[0], b[0], f[0]], ys = [0, a[1], b[1], f[1]];
  const o = [x - u * (Math.min(...xs) + Math.max(...xs)) / 2, y + u * (Math.min(...ys) + Math.max(...ys)) / 2];
  mirrorLine(g, o, u, b, 1.25); arrow(g, o, place(o, u, b), C.rust, 5); arrow(g, o, place(o, u, a), ALPHA, 5);
  const k = go(s, .8, 1.8); if (k > 0) g.fade(.55, () => arrow(g, o, place(o, u, flip(a, b, k)), ALPHA, 5));
  for (let i = 0; i < n; i++) { const p = [f[0] + i * b[0], f[1] + i * b[1]], q = go(s, 2.1 + i * .4, 2.5 + i * .4); if (q > 0) arrow(g, place(o, u, p), place(o, u, [p[0] + b[0] * q, p[1] + b[1] * q]), C.gold, 4); }
}
const TYPES = ['A', 'B', 'C', 'D', 'E6', 'E7', 'E8', 'F4', 'G2'];
return {name: 'Shadows that never double', logic: {SMALL_SET, BIG_SET, BETA, CASES, E8, flip, stretchOf, stepsOf, doubled, size}, scenes: [
  [9, 'p', 'Start with two arrows. Flip each one in the mirror that stands across the other. Keep going until nothing new appears.', (g, s) => {
    const o = [290, 200], u = 160; g.fade(go(s, 6.4, 7.2), () => g.area(tips(SMALL_SET).map(v => place(o, u, v)), C.mint, C.teal, 2)); grow(g, SMALL_SET, o, u, s - .3, 1.15, 7);
    g.fade(go(s, 1.6, 2) * (1 - go(s, 6, 6.3)), () => g.text(18, 24, 'mirror', 20, C.plum, 'left')); g.fade(go(s, 7.2, 7.7), () => g.text(18, 24, '6 arrows', 22, C.ink, 'left'));
  }],
  [9.5, 'p', 'A short and a long arrow make a bigger set of 12 arrows, called G₂. Sets like these are called root systems.', (g, s) => {
    const o = [290, 200], u = 104; g.fade(go(s, 7, 7.7), () => g.area(tips(BIG_SET).map(v => place(o, u, v)), C.mint, C.teal, 2)); grow(g, BIG_SET, o, u, s - .3, .5, 6);
    g.fade(go(s, 7.6, 8.1), () => g.text(18, 24, '12 arrows', 22, C.ink, 'left'));
  }],
  [9, 'p', 'Pick one short arrow, in blue. Shine a light straight down onto its line. The shadow of the shape sticks out past the blue arrow.', (g, s) => {
    const o = [290, 160], u = 84, y = 340, far = go(s, 2.6, 4.2); g.area(tips(BIG_SET).map(v => place(o, u, v)), C.mint, C.teal, 2);
    BIG_SET.forEach(({v}) => arrow(g, o, place(o, u, v), v[1] ** 2 < 1e-9 && size(v) < 1.2 ? ALPHA : hue(v), 5));
    for (const x of [-1.5, 0, 1.5]) if (x) g.line([place(o, u, [x, 0]), [o[0] + x * u, mix(160, y, far)]], C.rust, 2.5, [3, 9]);
    g.line([[140, y + 7], [424, y + 7]], C.line, 2);
    const k = go(s, 4, 5.2); if (k > 0) bar(g, 290 - 1.5 * u * k, y, 3 * u * k, 15, C.gold, C.brown); g.fade(go(s, 5, 5.5), () => g.text(290 + 1.5 * u + 12, y + 8, 'shadow', 20, C.brown, 'left'));
    const b = go(s, 5.8, 6.8); if (b > 0) { bar(g, 290 - u * b, y - 24, 2 * u * b, 15, ALPHA, ALPHA); g.fade(go(s, 6.7, 7.1), () => g.text(290 + 1.5 * u + 12, y - 16, 'blue arrows', 20, ALPHA, 'left')); }
  }],
  [9.5, 'p', 'How far? The long arrow is two short arrows in a row. One has shadow 1. The other is a side of an equal-sided triangle, so it has shadow ½.', (g, s) => {
    const o = [70, 250], u = 215, P = v => place(o, u, v), one = go(s, .4, 1.2), two = go(s, 1.6, 2.4);
    g.fade(go(s, 2.8, 3.4), () => { g.area([P([1, 0]), P([2, 0]), P(BETA)], C.sand); g.line([P([1, 0]), P([2, 0]), P(BETA)], C.line, 2.5, [3, 9]); });
    g.line([[50, 250], [530, 250]], C.line, 2); g.fade(go(s, 3.4, 3.9), () => g.line([P(BETA), P([1.5, 0])], C.rust, 2.5, [3, 9]));
    arrow(g, P([0, 0]), P([one, 0]), ALPHA, 7); if (two > 0) arrow(g, P([1, 0]), P([1 + .5 * two, H3 * two]), C.teal, 7); arrow(g, P([0, 0]), P(BETA), C.rust, 7);
    const a = go(s, 4.2, 4.9), b = go(s, 5.2, 5.9); if (a > 0) bar(g, 70, 275, u * a, 18, C.gold, C.brown); if (b > 0) bar(g, 70 + u, 275, u / 2 * b, 18, C.gold, C.brown);
    g.fade(go(s, 4.8, 5.2), () => g.text(70 + u / 2, 318, '1', 28)); g.fade(go(s, 5.8, 6.2), () => g.text(70 + u * 1.25, 318, '½', 28)); g.fade(go(s, 6.8, 7.3), () => g.text(290, 366, '1 + ½ = 1.5', 32, C.brown));
  }],
  [10, 'p', 'So the blue arrow must stretch 1.5 times to cover the shadow. A set of 240 arrows in 8 dimensions, called E₈, needs about 1.97.', (g, s) => {
    const u = 130, k = 1 + .5 * go(s, .8, 2.6); g.text(290, 34, 'stretch ' + k.toFixed(2), 26, ALPHA); bar(g, 290 - 1.5 * u, 104, 3 * u, 18, C.gold, C.brown); bar(g, 290 - u * k, 70, 2 * u * k, 18, ALPHA, ALPHA);
    g.fade(go(s, 3, 3.4), () => stretches(g, 270, [[1, '6 arrows', go(s, 3.4, 3.8)], [stretchOf([1, 0], BETA), 'G₂', go(s, 4.2, 4.6)], [E8, 'E₈', go(s, 5.8, 6.2)]]));
    g.fade(go(s, 6.8, 7.3), () => g.text(290, 366, 'E₈’s shadow falls on a bigger slice, not only a line', 18, C.soft, 'center', 500));
  }],
  [9, 'p', 'Does it ever reach 2? Sam Hopkins and Alexander Postnikov proved in 2018 that it never does, type by type. Is there one reason for all?', (g, s) => {
    TYPES.forEach((n, i) => g.fade(go(s, .3 + i * .1, .7 + i * .1), () => { const x = 18 + i * 61, on = s > 1.8 + i * .4; g.box(x, 60, 54, 54, on ? C.mint : C.paper, on ? C.teal : C.line, 8, 2); g.text(x + 27, 88, n, 23); if (on) g.text(x + 27, 138, '✓', 24, C.deep); }));
    g.fade(go(s, 6, 6.5), () => { g.text(290, 235, 'stretch < 2', 50, C.brown, 'center', 700); g.text(290, 315, 'why?', 44, C.red, 'center', 700); });
  }],
  [9.5, 's', 'In 2026 Alex Chengyu Li found one. Compare an arrow’s shadow with its length. An arrow that leaves the line always has a shorter shadow.', (g, s) => {
    const o = [50, 250], u = 190, P = v => place(o, u, v), a = go(s, .3, 1.1), y = 275;
    g.line([[30, 250], [380, 250]], C.line, 2); arrow(g, P([0, 0]), P([BETA[0] * a, BETA[1] * a]), C.rust, 7); g.fade(go(s, 1.2, 1.7), () => g.line([P(BETA), P([1.5, 0])], C.rust, 2.5, [3, 9]));
    const b = go(s, 1.8, 2.6); if (b > 0) bar(g, 50, y, 1.5 * u * b, 18, C.gold, C.brown); g.fade(go(s, 2.5, 2.9), () => g.text(50 + .75 * u, y + 44, 'shadow 1.5', 22, C.brown)); g.fade(go(s, 1.2, 1.7), () => g.text(120, 130, 'length √3 ≈ 1.73', 22, C.rust));
    g.fade(go(s, 4, 4.5), () => { g.text(465, 130, 'shadow ÷ length', 20, C.soft, 'center', 500); g.text(465, 172, '1.5 ÷ 1.73', 27); }); g.fade(go(s, 5.2, 5.7), () => { g.text(465, 222, '= ' + (1.5 / size(BETA)).toFixed(2), 34, C.deep, 'center', 700); g.text(465, 264, 'less than 1', 20, C.soft, 'center', 500); });
  }],
  [10.5, 's', 'Square that fraction and double it. A fraction below 1 has a square below 1, so the doubled square is always below 2.', (g, s) => {
    const turn = s < 2 ? 75 : s < 6 ? 75 - 67 * go(s, 2, 5.4) : 8 + 22 * go(s, 6, 7.6), t = turn * Math.PI / 180, r = Math.cos(t), v = 2 * r * r, o = [40, 225], u = 210, tip = place(o, u, [r, Math.sin(t)]);
    g.line([[20, 225], [265, 225]], C.line, 2); g.line([tip, [tip[0], 225]], C.rust, 2.5, [3, 9]); arrow(g, o, tip, C.rust, 7); bar(g, 40, 244, u * r, 18, C.gold, C.brown);
    g.text(425, 80, 'shadow ÷ length', 20, C.soft, 'center', 500); g.text(425, 115, r.toFixed(2), 32); g.text(425, 165, 'squared, then doubled', 20, C.soft, 'center', 500); g.text(425, 202, v.toFixed(2), 40, C.brown, 'center', 700);
    bar(g, 40, 312, 480, 24, C.paper, C.line); bar(g, 40, 312, 240 * v, 24, C.gold, C.brown); g.line([[520, 298], [520, 350]], C.red, 6); g.text(520, 374, '2', 24, C.red); g.text(280, 374, '1', 22, C.soft); g.text(40, 374, '0', 22, C.soft);
  }],
  [9.5, 's', 'Why does that cover the stretch? Flip blue in another arrow’s mirror. In a root system, it always moves by whole copies of that arrow, such as 1, 2 or 3.', (g, s) => {
    CASES.forEach((c, i) => g.fade(go(s, .3 + i * 2, .7 + i * 2), () => { const x = [92, 290, 484][i], n = Math.round(stepsOf(...c)); steps(g, c, x, 150, 70, s - .3 - i * 2); g.fade(go(s, 3.4 + i * 2, 3.8 + i * 2), () => g.text(x, 300, n + (n > 1 ? ' steps' : ' step'), 24, C.brown)); }));
  }],
  [10.5, 's', 'The stretch times those steps is exactly the doubled square. So the stretch can’t be bigger, and it stays below 2.', (g, s) => {
    CASES.forEach((c, i) => { const [a, b] = c, x = [92, 290, 484][i], n = Math.round(stepsOf(a, b)), t = stretchOf(a, b), f = i * 1.6;
      const u = 74, o = [x - u * Math.max(a[0], b[0]) / 2, 116 + (i === 1 ? 15 : 0)], foot = [a[0] * t, a[1] * t];
      arrow(g, o, place(o, u, a), ALPHA, 5); arrow(g, o, place(o, u, b), C.rust, 5); g.fade(go(s, .4 + f, .8 + f), () => { g.line([place(o, u, b), place(o, u, foot)], C.rust, 2, [3, 7]); g.line([o, place(o, u, foot)], C.gold, 9); arrow(g, o, place(o, u, a), ALPHA, 3); });
      g.fade(go(s, .8 + f, 1.2 + f), () => { g.text(x, 172, 'stretch ' + tidy(t), 22, C.brown); }); g.fade(go(s, 1.2 + f, 1.6 + f), () => g.text(x, 206, '× ' + n + (n > 1 ? ' steps' : ' step'), 22, C.soft)); g.fade(go(s, 1.7 + f, 2.1 + f), () => { g.box(x - 62, 230, 124, 50, C.sand, C.brown, 8, 2); g.text(x, 256, '= ' + tidy(doubled(a, b)), 28); }); });
    g.fade(go(s, 6.2, 6.7), () => g.text(290, 318, 'doubled square', 20, C.soft, 'center', 500)); g.fade(go(s, 7, 7.5), () => g.text(290, 360, 'stretch ≤ doubled square < 2', 28, C.deep, 'center', 700));
  }],
  [9.5, 's', 'Li uses whole numbers in a similar way for bigger slices of every root system. Li reports a Lean check of the proof, and it awaits peer review.', (g, s) => {
    TYPES.forEach((n, i) => { const k = go(s, .8, 2.4), x = mix(18 + i * 61, 263, k), y = mix(60, 120, k); g.fade(1 - go(s, 2, 2.6), () => { g.box(x, y, 54, 54, C.mint, C.teal, 8, 2); g.text(x + 27, y + 28, n, 23); }); });
    g.fade(go(s, 2.3, 3), () => { g.text(290, 150, 'stretch < 2', 66, C.brown, 'center', 700); g.text(290, 220, 'for every root system, by one argument', 23, C.soft, 'center', 500); }); g.fade(go(s, 3.6, 4.1), () => stretches(g, 320, [[E8, '', 1]]));
  }]
]};
});
