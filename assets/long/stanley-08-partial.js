longFilms.add('stanley-08-partial', K => {
const {span, sum, go, mix, between, project, HUES, C, on, solid, shape} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pi = Math.PI, SG = [-1, 1], up3 = (p, cx, cy, u, t) => { const q = project(p, t, .4); return [cx + q[0] * u, cy + q[1] * u]; };
// k chambers in a row, with every wall between them: corners, and how many loops there are around each corner.
const ROOMS = [1, 2, 3, 4].map(k => ({corners: 4 * (k + 1), loops: 8 + 4 * (k - 1) * 2, squares: 5 * k + 1}));
const wall = (g, x, k, cx, cy, u, t, hue, a = 1) => { const P = [[-1, -1], [-1, 1], [1, 1], [1, -1]].map(([y, z]) => up3([x * 1 - k / 2, y / 2, z / 2], cx, cy, u, t)); g.fade(a, () => g.area(P, ...hue, 3)); return P; };
const rooms = (g, k, cx, cy, u, t) => { SG.forEach(y => SG.forEach(z => g.line([up3([-k / 2, y / 2, z / 2], cx, cy, u, t), up3([k / 2, y / 2, z / 2], cx, cy, u, t)], C.teal, 3.4))); span(k + 1).forEach(i => { const P = [[-1, -1], [-1, 1], [1, 1], [1, -1]].map(([y, z]) => up3([i - k / 2, y / 2, z / 2], cx, cy, u, t)); g.fade(.55, () => g.area(P, C.mint, null)); g.line([...P, P[0]], C.teal, 3.4); }); };
const corner = (i, m, k) => [i - k / 2, SG[m & 1] / 2, SG[m >> 1] / 2];
// Shapes of dimension four: corners, edges; and the numbers in the list. Made from one, two, three or four cells that share a corner of a five-dimensional cube.
const FOUR = [[16, 32], [24, 52], [28, 64], [30, 70]], floor4 = n => 2.5 * n - 8, list4 = ([n, e]) => [8, n - 8, n - 8 + 2 * e - 5 * n + 16, n - 8, 8], LISTS4 = FOUR.map(list4), SIX = [[64, 192, 240], [96, 304, 400], [120, 404, 570], [126, 434, 630]], g3 = ([a, b, c]) => 4 * c - 12 * b + 22 * a - 64;
const HC = span(16).map(m => span(4).map(i => m >> i & 1)), HE = HC.flatMap((a, i) => span(4).filter(k => !a[k]).map(k => [i, i | 1 << k])), black = p => sum(p) % 2 === 0, hyper = (p, cx, cy, u, t) => { const w = p[3] ? 1 : .46; return up3(p.slice(0, 3).map(v => (v - .5) * 2 * w), cx, cy, u, t); };
const CC = span(8).map(m => span(3).map(i => m >> i & 1)), CE = CC.flatMap((a, i) => span(3).filter(k => !a[k]).map(k => [i, i | 1 << k])), STEPS = {4: [1, 1], 5: [1, 1], 6: [1, 1, 0], 7: [1, 1, 1], 8: [1, 1, 0, 0], 9: [1, 1, 0, 0], 10: [1, 1, 0, 0, 0]};
const dotc = (g, p, b, r = 9) => g.disc(...p, r, b ? C.deep : C.paper, C.deep, 3);
return {name: 'The rising list of a cube shape: the partial solution', poster: 215, logic: {ROOMS, FOUR, LISTS4, SIX, G3: SIX.map(g3), HC, HE, STEPS, floor4: FOUR.map(f => floor4(f[0]))}, scenes: [
  /* 1 */ [24, 'What is settled', (g, s) => {
    const X = i => 62 + i * 64, k = i => go(s, .8 + i * .3, 1.4 + i * .3); span(9).forEach(i => { const ok = i < 2 || i > 6; g.fade(k(i), () => { g.box(X(i) - 26, 82, 52, 44, ...(ok ? HUES[0] : [C.paper, C.red]), 6, 3); g.text(X(i), 104, i, 20, ok ? C.deep : C.red, 'center', 700); }); }); span(5).forEach(i => { const f = go(s, 9 + i * .5, 9.6 + i * .5), h = 26 + i * 14; g.fade(f, () => { g.box(X(i) - 26, 262 - h, 52, h, ...(i < 3 ? HUES[0] : [C.paper, C.red]), 6, 3); g.text(X(i), 262 - h / 2, i, 19, i < 3 ? C.deep : C.red, 'center', 700); }); }); if (s < 9) { const i = Math.floor(s / .9) % 9; g.glow(1, X(i) - 29, 79, 58, 50, s, i < 2 || i > 6 ? C.rust : C.red); } else { const i = Math.floor(s / 1.2) % 4, a = [X(i), 262 - 26 - i * 14 - 14], b = [X(i + 1), 262 - 26 - i * 14 - 28], f = lap(s, 0, 1.2); ball(g, [mix(a[0], b[0], f), mix(a[1], b[1], f) - 20 * Math.sin(pi * f)], 9, HUES[i < 2 ? 1 : 4]); }
    g.say(on(s, .2), 320, 28, 'Adin’s two questions, here for a list with nine places', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2), 320, 60, 'Question one: is no number below zero?', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 5), 490, 166, 'green: proved · red: open', {w: 270, tone: 'green', size: 17.5});
    g.say(on(s, 9.4), 496, 222, 'Question two: does it never go down before the middle?', {w: 260, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 306, 'One: the first two, the last and the last but one are settled.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 17), 320, 361, 'Two: the first two steps are settled, for all solids whose sides are cubes. The second step is from December $2026$.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 2 */ [24, 'The last but one', (g, s) => {
    const t = .5 + .25 * Math.sin(s * .5), O = [150, 170], u = 104; rooms(g, 1, ...O, u, t); const n = Math.floor(s / 1.1) % 8, V = CC.map(p => up3(p.map(v => v - .5), ...O, u, t)); CC.forEach((p, i) => { const nb = span(3).map(k => V[i ^ 1 << k]), R = nb.map(q => between(V[i], q, .3)), lit = i === n; g.line([...R, R[0]], lit ? C.red : C.rust, lit ? 6 : 3); g.disc(...V[i], 7, C.gold, C.brown, 2.4); if (lit) { const f = lap(s, 0, 1.1) * 3, a = Math.floor(f); ball(g, between(R[a], R[(a + 1) % 3], f - a), 6, HUES[4]); g.halo(1, ...V[i], 13, s); } }); const c = Math.min(8, Math.floor(go(s, 2, 9) * 8)); span(8).forEach(i => { if (i < c) g.disc(366 + i * 32, 118, 11, null, C.red, 4); }); if (s > 10) { g.box(366, 164, 60, 60, C.sky, C.blue, 5, 3); g.text(452, 194, '× 4', 22, C.blue, 'left', 700); }
    g.say(on(s, .2), 320, 28, 'Look at the last but one number.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 478, 70, 'Walk around each corner: $8$ loops.', {w: 320, tone: 'red', size: 17.5});
    g.say(on(s, 10), 558, 194, 'chambers', {w: 120, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 300, 'last but one $\\;=\\;$ loops $\\;-\\;4\\,\\times$ chambers $\\;=\\;8-4=4$', {w: 600, tone: 'gold', size: 18.5});
    g.say(on(s, 18), 320, 350, 'Can there be more to subtract than loops?', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 3 */ [24, 'The last but one', (g, s) => {
    const k = 1 + Math.min(3, Math.floor(s / 5)), t = .32 + .1 * Math.sin(s * .8), O = [196, 154], u = [100, 88, 78, 64][k - 1], R = ROOMS[k - 1]; rooms(g, k, ...O, u, t); const n = Math.floor(s / .7) % (k + 1); span(4).forEach(m => { const p = up3(corner(n, m, k), ...O, u, t), two = n > 0 && n < k; g.disc(...p, 13, null, C.red, 4); if (two) g.disc(...p, 20, null, C.red, 4); g.disc(...p, 5, C.gold, C.brown, 2); }); g.halo(1, ...up3(corner(n, 1, k), ...O, u, t), n > 0 && n < k ? 23 : 16, s); [['loops', R.loops, C.red], ['chambers', k, C.blue], ['loops − 4 × chambers', R.loops - 4 * k, C.deep]].forEach(([w, v, c], i) => { g.text(590, 92 + i * 54, v, 30, c, 'center', 700); g.text(560, 92 + i * 54, w, 17.5, C.soft, 'right'); });
    g.say(on(s, .2), 320, 28, 'Build more chambers, wall to wall.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 272, 'At an inner wall two chambers meet. So each corner there has **two** loops.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 8), 320, 328, '$k$ chambers have $8k$ loops, and $8k-4k=4k$ is left.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 14), 320, 370, 'But that’s one kind of shape. What about all the others?', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 4 */ [26, 'The last but one', (g, s) => {
    const k = 3, t = .32 + .08 * Math.sin(s * .8), O = [222, 150], u = 90; rooms(g, k, ...O, u, t); const OWN = [[0, [[0, -1, -1], [0, -1, 1], [0, 1, 1], [0, 1, -1]]], [1, [[1, 1, -1], [1, 1, 1], [2, 1, 1], [2, 1, -1]]], [2, [[3, -1, -1], [3, -1, 1], [3, 1, 1], [3, 1, -1]]]], now = Math.floor(s / 2) % 3; OWN.forEach(([c, P], i) => { const f = go(s, 3 + i * 1.6, 4 + i * 1.6), Q = P.map(([x, y, z]) => up3([x - k / 2, y / 2, z / 2], ...O, u, t)); g.fade(f, () => { g.area(Q, ...HUES[[1, 4, 2][i]], 5); if (s > 11) Q.forEach((p, q) => { g.disc(...p, 9, null, C.red, 4); }); }); if (f === 1 && i === now) Q.forEach(p => g.halo(1, ...p, 13, s)); }); if (s > 11) span(12).forEach(i => { if (s > 11 + i * .3) g.disc(470 + i % 4 * 38, 120 + Math.floor(i / 4) * 38, 12, HUES[[1, 4, 2][Math.floor(i / 4)]][0], C.red, 3.4); });
    g.say(on(s, .2), 320, 28, 'The trick: every chamber gets its **own** square.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 320, 268, 'Pick a wall square that belongs to no other chamber of your list.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 10.4), 526, 76, 'loops at its $4$ corners', {w: 210, tone: 'red', size: 17.5});
    g.say(on(s, 14), 320, 324, 'At each of its corners, the chamber gives a loop through this square. No other chamber uses it, so the loop is a **new** one.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 21), 320, 393, 'So there are at least $4$ loops for each chamber. The result can’t be negative.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 5 */ [23, 'The last but one', (g, s) => {
    const D = [2, 3, 4, 5, 6], i = Math.floor(s / 2.2) % 5; D.forEach((d, q) => { const x = 40 + q * 118, n = 2 ** (d - 1), k = go(s, .8 + q, 1.8 + q), w = n > 16 ? 8 : n > 4 ? 4 : 2, z = n > 16 ? 11 : n > 4 ? 18 : 28; span(n).forEach(m => { if (k * n > m) g.disc(x + 45 + (m % w - (w - 1) / 2) * z, 150 + (Math.floor(m / w) - (n / w - 1) / 2) * z, z * .36, C.gold, C.red, 2.2); }); g.text(x + 45, 96, n, 24, C.ink, 'center', 700); g.text(x + 45, 212, ['segment', 'square', 'cube', '4-cube', '5-cube'][q], 17, C.soft); if (q === i) g.glow(1, x - 2, 78, 96, 148, s); });
    g.say(on(s, .2), 320, 28, 'The same count works in every dimension.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 320, 62, 'One piece has twice as many corners each time.', {w: 600, tone: 'bare', size: 17});
    g.say(on(s, 7), 320, 254, 'Instead of loops, you count hollow spheres around a corner.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 310, '**Christos Athanasiadis** proved it in $2011$, for all shapes without weak points.', {w: 600, tone: 'green', size: 17.5});
    g.say(on(s, 16), 320, 376, 'He used another way, which also works for shapes with other pieces than cubes.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 6 */ [25, 'The second step', (g, s) => {
    const O = [150, 172], t = s * .22, V = HC.map(p => hyper(p, ...O, 52, t)), n = Math.min(32, Math.floor(go(s, 1.6, 7) * 32)); HE.forEach(([a, b], i) => g.line([V[a], V[b]], i < n ? C.teal : C.faint, i < n ? 3.4 : 2)); V.forEach(p => g.disc(...p, 5.5, C.gold, C.brown, 2)); { const [a, b] = HE[Math.floor(s * 2) % 32]; g.line([V[a], V[b]], C.red, 6); ball(g, between(V[a], V[b], lap(s, 0, .5)), 6, HUES[4]); g.halo(1, ...V[b], 10, s); } const X = v => 340 + (v - 16) * 17, Y = e => 258 - (e - 28) * 3.8; if (s > 8) { g.line([[332, 262], [600, 262]], C.ink, 2.4); g.grow([[X(16), Y(32)], [X(30), Y(67)]], go(s, 8.4, 10), C.red, 5); FOUR.forEach(([v, e], i) => g.fade(go(s, 10 + i, 10.6 + i), () => { g.disc(X(v), Y(e), 9, C.mint, C.teal, 3.4); g.text(X(v), 278, v, 17, C.soft); g.text(X(v) - 22, Y(e) - 12, e, 18, C.deep, 'center', 700); })); const [v, e] = FOUR[Math.floor(s / 1.3) % 4]; if (s > 14) g.halo(1, X(v), Y(e), 14, s); }
    g.say(on(s, .2), 320, 28, 'Now question two, for solids with cube-like sides', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8), 144, 68, '$16$ corners, $32$ edges', {w: 280, tone: 'blue', size: 17});
    g.say(on(s, 8.6), 452, 68, 'red: $2.5\\cdot$ corners $-\\,8$', {w: 290, tone: 'red', size: 17});
    g.say(on(s, 13), 320, 319, 'The second step just says: there are never fewer edges than the red line.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 376, '**William Jockusch** guessed it in $1993$, for all dimensions.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 7 */ [23, 'The second step', (g, s) => {
    const O = [156, 162], t = s * .22, V = HC.map(p => hyper(p, ...O, 58, t)), n = Math.floor(go(s, 1.4, 7) * 16); HE.forEach(([a, b]) => g.line([V[a], V[b]], C.line, 3)); { const i = Math.floor(s / .7) % 32, [a, b] = HE[(i * 7) % 32]; g.line([V[a], V[b]], C.rust, 6); g.halo(1, ...V[a], 12, s); g.halo(2, ...V[b], 12, s); } V.forEach((p, i) => i < n ? dotc(g, p, black(HC[i])) : g.disc(...p, 7, C.line, C.soft, 2)); span(8).forEach(i => { if (s > 7.6 + i * .2) { dotc(g, [386 + i * 28, 130], true); dotc(g, [386 + i * 28, 204], false); } });
    g.say(on(s, .2), 320, 28, 'Step one: colour the corners black and white.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 482, 80, 'Every edge joins black to white.', {w: 280, tone: 'blue', size: 17.5});
    g.say(on(s, 8), 482, 166, '$8$ black, $8$ white', {w: 280, tone: 'bare', size: 17.5});
    g.say(on(s, 11), 320, 308, 'It always works: every way around is glued from squares, so it has an even number of steps.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 364, 'Now each edge has one black and one white end. We use that.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 8 */ [25, 'The second step', (g, s) => {
    const b = [170, 154], W = [[330, 92], [330, 216], [60, 92], [60, 216]], a = s * .9, U = [Math.cos(a), Math.sin(a)]; W.forEach((w, i) => { g.line([b, w], i === Math.floor(s / 1.4) % 4 ? C.rust : C.line, 5); }); W.forEach((w, i) => { dotc(g, w, false, 20); g.text(...w, ['3', '1', '4', '2'][i], 18, C.ink, 'center', 700); }); dotc(g, b, true, 26); g.arrow(b, [b[0] + 58 * U[0], b[1] + 58 * U[1]], C.gold, 6); { const i = Math.floor(s / 1.4) % 4, f = lap(s, 0, 1.4); ball(g, between(b, W[i], f), 7, HUES[4]); g.halo(1, ...W[i], 24, s); } if (s > 8) { [['black', 8, 4, C.deep], ['white', 8, 1, C.soft]].forEach(([w, n, m, c], i) => { g.text(400, 150 + i * 40, w, 18, C.soft, 'left'); g.text(604, 150 + i * 40, n + ' × ' + m + ' = ' + n * m, 21, c, 'right', 700); }); g.line([[400, 212], [606, 212]], C.ink, 2.4); g.text(604, 232, 40, 24, C.rust, 'right', 700); g.text(400, 232, 'numbers', 18, C.soft, 'left'); }
    g.say(on(s, .2), 320, 28, 'Step two: every corner gets numbers.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 494, 92, 'Black: an arrow. In four dimensions that’s $4$ numbers. White: $1$ number.', {w: 280, tone: 'gold', size: 17.5});
    g.say(on(s, 6), 320, 284, 'Every edge is one equation between its two ends.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 12), 320, 326, 'The four-dimensional cube: $40$ numbers, $32$ equations.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 17), 320, 378, 'So at least $40-32=8$ numbers can be chosen freely.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 9 */ [26, 'The second step', (g, s) => {
    const t = .32 + .08 * Math.sin(s * .8), O = [176, 160], u = 100, P = (i, m) => up3(corner(i, m, 2), ...O, u, t), k = go(s, 8, 9.4), k2 = go(s, 12, 13.4), isB = (i, m) => (i + (m & 1) + (m >> 1)) % 2 === 0; span(2).forEach(i => span(4).forEach(m => g.line([P(i, m), P(i + 1, m)], i ? C.line : C.teal, 4))); span(3).forEach(i => [[0, 1], [1, 3], [3, 2], [2, 0]].forEach(([a, b]) => g.line([P(i, a), P(i, b)], i < 2 ? C.teal : C.line, 4))); if (k > 0) span(4).filter(m => isB(2, m)).forEach(m => { g.grow([P(1, m), P(2, m)], k, C.rust, 7); }); if (k2 > 0) [[0, 1], [1, 3], [3, 2], [2, 0]].forEach(([a, b]) => g.grow(isB(2, a) ? [P(2, a), P(2, b)] : [P(2, b), P(2, a)], k2, C.rust, 7)); span(3).forEach(i => span(4).forEach(m => { const p = P(i, m), b = isB(i, m), on = i < 2 || (b ? k === 1 : k2 === 1); if (on) dotc(g, p, b, 10); else g.disc(...p, 10, C.paper, C.line, 3); })); { const i = Math.floor(s / .8) % 8; if (s < 8) g.halo(1, ...P(i >> 2, i & 3), 14, s); else { const m = span(4).filter(m => s < 12 ? isB(2, m) : !isB(2, m))[Math.floor(s / .8) % 2]; g.halo(1, ...P(2, m), 14, s); } }
    g.say(on(s, .2), 320, 28, 'Step three: know one cell, and you know them all.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.6), 484, 92, 'Fix the numbers on one cell. Its $8$ corners leave $8$ free choices.', {w: 280, tone: 'blue', size: 17.5});
    g.say(on(s, 7.6), 484, 172, 'Then a black neighbour has only one arrow left …', {w: 280, tone: 'red', size: 17.5});
    g.say(on(s, 11.8), 484, 238, '… and its white neighbours follow.', {w: 280, tone: 'red', size: 17.5});
    g.say(on(s, 15), 320, 292, 'So it spreads from cell to cell, over the whole solid.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 19), 320, 348, 'Why only one arrow? The corners around a corner form a **stiff frame** of rods, with triangles only. Max Dehn knew that in $1916$.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 10 */ [26, 'The second step', (g, s) => {
    const X = [40, 184, 328, 472]; FOUR.forEach(([n, e], i) => { const x = X[i], k = go(s, 1 + i * 1.6, 2.4 + i * 1.6), h = v => v * 1.8; g.box(x, 244 - h(2.5 * n) * k, 46, h(2.5 * n) * k, ...HUES[1], 4, 2.6); g.box(x + 52, 244 - h(e) * k, 46, h(e) * k, ...HUES[2], 4, 2.6); g.fade(k, () => { g.text(x + 23, 232, 2.5 * n, 18, C.ink, 'center', 700); g.text(x + 75, 232, e, 18, C.ink, 'center', 700); g.text(x + 49, 260, n + ' corners', 16.5, C.soft); g.line([[x + 52, 244 - h(2.5 * n)], [x + 98, 244 - h(2.5 * n)]], C.brown, 2.4, [5, 5]); g.text(x + 120, 244 - (h(2.5 * n) + h(e)) / 2, 2.5 * n - e, 20, C.red, 'center', 700); }); }); { const i = Math.floor(s / 1.6) % 4, [n, e] = FOUR[i]; if (s > 7) g.glow(1, X[i] + 106, 244 - (2.5 * n + e) * .9 - 16, 28, 32, s, C.red); else g.glow(1, X[Math.min(3, Math.floor(Math.max(0, s - 1) / 1.6))] - 3, 60, 104, 188, s); }
    g.say(on(s, .2), 320, 28, 'Put it together: numbers minus edges is at most $8$.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 7), 150, 68, 'gold: numbers · blue: edges', {w: 280, tone: 'gold', size: 17});
    g.say(on(s, 5), 320, 298, 'Swap black and white and take the average: $2.5$ numbers for each corner.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 355, 'red: what’s left over. It’s $8$, $8$, $6$, $5$, never more than $8$.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 16), 320, 397, 'That’s the red line: edges $\\ge2.5\\cdot$ corners $-\\,8$. **Caius Folkerts**, $2026$', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 11 */ [23, 'The second step', (g, s) => {
    const i = Math.min(3, Math.floor(s / 4.4)), f = go(s % 4.4, 0, 1), L = LISTS4[s < 17.6 ? i : 3], P = LISTS4[Math.max(0, i - 1)]; span(5).forEach(q => { const v = i ? mix(P[q], L[q], s < 17.6 ? f : 1) : L[q] * go(s, .4, 1.4), h = v * 5.4, x = 78 + q * 98; g.box(x, 250 - h, 80, h, ...(q < 3 ? HUES[0] : [C.paper, C.line]), 4, 3); g.text(x + 40, 250 - h - 14, Math.round(v), 22, C.ink, 'center', 700); g.text(x + 40, 268, q, 17, C.soft); }); { const a = Math.floor(s / .9) % 2, k = lap(s, 0, .9), y = q => 250 - L[q] * 5.4 - 34; ball(g, [mix(118 + a * 98, 216 + a * 98, k), mix(y(a), y(a + 1), k) - 12 * Math.sin(pi * k)], 9, HUES[1]); g.halo(1, 118 + a * 98 + 98, 268, 12, s); }
    g.say(on(s, .2), 320, 28, 'The lists of four solids in dimension four', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 508, 72, 'up, up, then back down', {w: 220, tone: 'green', size: 17.5});
    g.say(on(s, 6), 320, 302, 'The right half is a mirror image. So only the first two steps count.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 356, 'The first step: such a solid has at least as many corners as the cube. **Gerd Blind** and **Roswitha Blind** proved it in $1990$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 17), 320, 406, 'In dimensions four and five, that’s all of question two.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 12 */ [25, 'How far does it reach?', (g, s) => {
    const Ds = Object.keys(STEPS).map(Number); Ds.forEach((d, i) => { const y = 72 + i * 26, k = go(s, .8 + i * .7, 1.6 + i * .7); g.text(74, y, 'd = ' + d, 18, C.ink, 'center', 700); STEPS[d].forEach((ok, q) => g.fade(k, () => { g.box(124 + q * 92, y - 11, 84, 22, ...(ok ? (q === 1 ? HUES[1] : HUES[0]) : HUES[4]), 5, 2.4); if (ok) g.tick(166 + q * 92, y, 6); else g.text(166 + q * 92, y, '?', 17, C.red, 'center', 700); })); if (k === 1 && STEPS[d].every(v => v)) g.text(606, y, '✓', 20, C.teal, 'center', 700); }); { const i = Math.floor(s / 1.2) % 7, y = 72 + i * 26; g.glow(1, 118, y - 14, 92 * STEPS[i + 4].length + 4, 28, s, STEPS[i + 4].every(v => v) ? C.rust : C.red); }
    g.say(on(s, .2), 320, 28, 'Which steps up to the middle are proved?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 271, 'gold: the new step, in all dimensions from four on', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 8), 320, 328, '$d=7$: **Steven Klee** had already done the third step in $2011$. So it’s complete.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 14), 320, 384, '$d=6$ and everything from $d=8$ on still have open steps.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 13 */ [25, 'What is left', (g, s) => {
    const T = [['4 ×', 'squares', '+', HUES[2], 2], ['12 ×', 'edges', '−', HUES[4], 1], ['22 ×', 'corners', '+', HUES[1], 0], ['64', '', '−', HUES[3], -1]], i = Math.min(3, Math.floor(s / 5) % 4), F = SIX[i], V = [4 * F[2], 12 * F[1], 22 * F[0], 64], sc = 116 / 5300; g.line([[30, 150], [500, 150]], C.ink, 2.4); let lvl = 0; T.forEach(([a, b, sg, hue], q) => { const v = V[q], lo = sg === '+' ? lvl : lvl - v, x = 40 + q * 112, y = 150 - lo * sc, h = v * sc; g.box(x, y - h, 92, Math.max(3, h), ...hue, 4, 3); g.text(x + 46, y - h / 2 - (h < 24 ? 16 : 0), sg + ' ' + v, 19, C.ink, 'center', 700); g.text(x + 46, 246, a + ' ' + b, 17, C.soft); lvl += sg === '+' ? v : -v; }); g.text(560, 150, '= ' + g3(F), 32, C.deep, 'center', 700); { const q = Math.floor(s / 1.25) % 4; g.glow(1, 36 + q * 112, 232, 100, 28, s); g.halo(1, 560, 150, 34, s); }
    g.say(on(s, .2), 320, 28, 'Dimension six: the third step', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 4), 320, 286, 'You add and subtract, and the result must never fall below zero.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 331, 'Our four examples give $0$, $0$, $8$, $20$. But what about **all** solids?', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15), 320, 386, 'The new method compares only corners and edges. **Squares** are missing.', {w: 600, tone: 'red', size: 17.5});
  }],
  /* 14 */ [20, 'What is left', (g, s) => {
    const X = [110, 245, 395, 540], a = s * 2.4; { const t = s * .3; rooms(g, 1, X[0], 150, 62, t); const V = CC.map(p => hyper([...p, 1], X[1], 150, 40, t)); CE.forEach(([p, q]) => g.line([V[p], V[q]], C.brown, 3)); V.forEach((p, i) => dotc(g, p, black(CC[i]), 6)); [X[2], X[3]].forEach((x, i) => { g.disc(x, 150, 48, null, C.red, 3); g.text(x, 152, '?', 42, C.red, 'center', 700); ball(g, [x + 60 * Math.cos(a + i), 150 + 60 * Math.sin(a + i)], 6, HUES[4]); }); } ['last but one', 'second step', 'in between', 'later steps'].forEach((t, i) => g.text(X[i], 236, t, 17, i > 1 ? C.red : C.deep)); g.halo(1, X[Math.floor(s / 1.6) % 4], 150, 64, s, Math.floor(s / 1.6) % 4 > 1 ? C.red : C.rust);
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 176, 286, '**Solved**', {w: 290, tone: 'green', size: 17.5});
    g.say(on(s, 5), 468, 286, '**Open**', {w: 290, tone: 'red', size: 17.5});
    g.say(on(s, 8), 320, 340, 'Question one: the numbers in between. Question two: the third step and all later ones.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 13), 320, 396, 'The second step is a preprint. No referee has checked it yet.', {w: 600, tone: 'blue', size: 17.5});
  }],
]};
});
