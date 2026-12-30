longFilms.add('opac-001-solution', K => {
const {mod, minus, span, sum, partitions, C, go, mix, on, spot, centred, shape, chip, between, HUES} = K;
const rank = p => p[0] - p.length, hour = (p, m = 5) => mod(rank(p), m), flip = p => span(p[0]).map(i => p.filter(v => v > i).length), num = r => minus(r);
// Size 9: the six shapes at hour 0 and at hour 1, and the wires between their tickets, as the Lean function labelledMatch gives them.
const A = [[7, 2], [5, 1, 1, 1, 1], [4, 3, 1, 1], [4, 2, 2, 1], [3, 3, 3], [2, 2, 1, 1, 1, 1, 1]], B = [[8, 1], [5, 2, 1, 1], [4, 3, 2], [4, 4, 1], [2, 2, 2, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1]];
const WIRE = [[[0, 2], [1, 3], [0, 0], [2, 2], [1, 1]], [[4, 0], [5, 3], [1, 0], [0, 4], [1, 2]], [[2, 1], [3, 2], [2, 0], [3, 4], [3, 1]], [[5, 1], [4, 3], [4, 1], [4, 2], [4, 4]], [[2, 3], [0, 3], [3, 0], [1, 4], [2, 4]], [[5, 2], [3, 3], [5, 4], [0, 1], [5, 0]]];
// Round one: the lowest ticket that brings an offer from a ticket 0 wins. After that, a refused shape walks on.
const FIRST = {}; span(6).forEach(c => { for (const i of span(5)) { const r = WIRE.findIndex(w => w[0][0] === c && w[0][1] === i); if (r >= 0) { FIRST[r] = c; break; } } });
const walk = r => { const legs = []; let [c, i] = WIRE[r][0]; legs.push([[0, r, 0], [1, c, i]]); for (;;) { const back = Object.keys(FIRST).find(q => FIRST[q] === c); if (back === undefined) return legs; legs.push([[1, c, i], [0, +back, i]]); [c, i] = WIRE[back][i]; legs.push([[0, +back, legs.at(-1)[1][2]], [1, c, i]]); } };
const LATE = [4, 5].map(walk), PAIR = {...FIRST, 4: LATE[0].at(-1)[1][1], 5: LATE[1].at(-1)[1][1]};
const RING = [[7, 2], [8, 1], [6, 1, 1, 1], [3, 2, 2, 1, 1], [4, 2, 1, 1, 1]], SEVEN = [[3, 1, 1], [3, 2], [4, 1], [1, 1, 1, 1, 1], [5], [2, 1, 1, 1], [2, 2, 1]];
const CIRCLES = ['72 81 6111 32211 42111', '63 51111 222111 22221 54', '333 441 321111 621 3222', '4221 3111111 111111111 33111 3321', '4311 432 522 9 711', '2211111 5211 531 411111 21111111'].map(c => c.split(' ').map(s => [...s].map(Number)));
const STRIP = [[5, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [6, 1, 1, 1], [4, 1, 1, 1, 1, 1], [7, 1, 1]];
/* ---- the two columns with their tickets ---- */
const Y = r => 74 + r * 63, T = ([side, r, i]) => [side ? 312 : 96, Y(r) + (i - 2) * 11], NAME = p => { let t = ''; for (let i = 0; i < p.length;) { let j = i; while (p[j] === p[i]) j++; t += (t ? ',' : '') + p[i] + (j - i > 1 ? '^' + (j - i) : ''); i = j; } return '(' + t + ')'; };
function wire(g, p, q, k, colour, w = 2.4) { if (k <= 0) return; const n = 24; g.line(span(n + 1).map(j => { const u = j / n * Math.min(1, k); return [mix(p[0], q[0], u), mix(p[1], q[1], u * u * (3 - 2 * u))]; }), colour, w); if (k < 1) { const u = k; g.disc(mix(p[0], q[0], u), mix(p[1], q[1], u * u * (3 - 2 * u)), w + 2.5, colour); } }
function sides(g, k, {dim = [], tickets = 1, done = []} = {}) {
  A.forEach((p, r) => g.fade(k * (dim.includes(r) ? .25 : 1), () => { centred(g, p, 46, Y(r), 6.6, ...(done.includes(r) ? HUES[r] : HUES[0])); g.fade(tickets, () => span(5).forEach(i => g.disc(...T([0, r, i]), 4, C.paper, C.teal, 1.6))); }));
  B.forEach((p, c) => { const r = done.find(q => PAIR[q] === c); g.fade(k, () => { centred(g, p, 364, Y(c), 6.6, ...(r !== undefined ? HUES[r] : HUES[0])); g.fade(tickets, () => span(5).forEach(i => g.disc(...T([1, c, i]), 4, C.paper, C.teal, 1.6))); }); });
}
const heads = (g, k) => { g.say(k, 60, 22, 'hour 0', {tone: 'bare', size: 17.5}); g.say(k, 350, 22, 'hour 1', {tone: 'bare', size: 17.5}); };
const tag = (g, k, t, colour = C.deep) => g.fade(k, () => { const [tx, y] = T(t), x = tx + (t[2] % 2 ? 17 : 0) * (t[0] ? -1 : 1); g.disc(x, y, 10, colour, '#fff', 1.5); g.text(x, y, t[2], 14, '#fff', 'center', 700); });
const pairs = (g, k, rs) => g.fade(k, () => rs.forEach(r => wire(g, T([0, r, 2]), T([1, PAIR[r], 2]), 1, HUES[r][1], 6)));
function path(g, s, legs, from, each) { legs.forEach(([p, q], j) => { const k = go(s, from + j * each, from + j * each + each * .85), back = p[0] === 1; wire(g, T(p), T(q), k, back ? C.blue : C.rust, 3.6); }); legs.forEach(([p, q], j) => { if (!j) tag(g, on(s, from - .5), p, C.rust); if (s > from + j * each + each * .85) tag(g, 1, q, p[0] ? C.blue : C.rust); }); }
/* ---- shapes that change square by square ---- */
function morph(g, from, to, k, x, y, z) { const cells = p => p.flatMap((v, i) => span(v).map(j => [i, j])), has = (p, [i, j]) => (p[i] || 0) > j; for (const [i, j] of cells(from)) if (has(to, [i, j])) g.box(x + j * z + 1, y + i * z + 1, z - 2, z - 2, C.mint, C.teal, 3); const out = cells(from).filter(c => !has(to, c)), into = cells(to).filter(c => !has(from, c)); out.forEach(([i, j], q) => { const [a, b] = into[q]; g.box(x + mix(j, b, k) * z + 1, y + mix(i, a, k) * z + 1 - Math.sin(Math.PI * k) * 10, z - 2, z - 2, C.gold, C.brown, 3); }); }
function dial(g, cx, cy, r, m, hand, lit = () => 0, size = 17) { g.disc(cx, cy, r, C.paper, C.line, 2.4); if (hand !== null) { g.line([[cx, cy], spot(cx, cy, r - size * 1.5, hand, m)], C.rust, size / 4); g.disc(cx, cy, size / 4, C.deep); } span(m).forEach(h => { const l = lit(h); g.disc(...spot(cx, cy, r, h, m), size, l ? C.deep : C.paper, l ? C.deep : C.line); g.text(...spot(cx, cy, r, h, m), h, size * 1.05, l ? '#fff' : C.ink); }); }
/* ---- plus and minus terms: one walk of eight, and a loop of four that no walk visits ---- */
const WALK = [[60, 128], [140, 214], [204, 108], [276, 206], [380, 118], [372, 232], [210, 290], [70, 360]], LOOP = [[318, 318], [388, 326], [366, 396], [284, 388]];
/* ---- the paper by Li, Lin and Zang (arXiv:2612.39290). Each state of their machine for (5): shape, 1 if a row leaves, x, w, d, shelf, threshold ---- */
const MACHINE = [[[5], 1, 2, 7, 0, [], 3], [[1], 0, 8, 7, 1, [], 3], [[2], 1, 1, 0, 0, [8], 0], [[1], 1, 9, 0, 1, [8], -1], [[1], 0, 11, 0, 2, [8], 1], [[], 0, -1, 0, 1, [8], 4], [[2], 0, -8, -1, 0, [], 4], [[3, 1], 1, -2, -1, -1, [], -2]], GOAL = [2, 1, 1, 1];
const RINGMATCH = [[[5, 3, 2, 1, 1], 1], [[6, 3, 3], 2], [[4, 4, 2, 2], 1], [[3, 2, 2, 2, 1, 1, 1], 0]];     // a ring for size 12: shape, height of the join after it
const THEIRS = [[7, 2], [3, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 1], [9], [2, 1, 1, 1, 1, 1, 1, 1]], CRANKS = [[5, 1], [2, 2, 2], [4, 2], [6], [3, 1, 1, 1], [4, 1, 1], [3, 2, 1], [3, 3], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1]];
const crank = p => { const w = p.filter(v => v === 1).length; return w ? p.filter(v => v > w).length - w : p[0]; };
// The move: a row leaves and a column comes (up), or the other way round.
function theta(p, s) { if ((p[0] || 0) - p.length >= s) { const mu = p.slice(1); while (mu.length < p[0] - s - 1) mu.push(0); return mu.map(v => v + 1); } const mu = p.filter(v => v > 1).map(v => v - 1), i = p.length + s - 2; return i ? [i, ...mu] : mu; }
function turn(g, p, s, k, x, y, z) {
  const up = (p[0] || 0) - p.length >= s, q = theta(p, s), cells = l => l.flatMap((v, i) => span(v).map(j => [i, j])), old = cells(p), out = old.filter(([i, j]) => up ? !i : !j), stay = old.filter(([i, j]) => up ? i : j), into = cells(q).filter(([i, j]) => up ? !j : !i), late = go(k, .25, .85);
  stay.forEach(([i, j]) => g.box(x + (j + (up ? late : -late)) * z + 1, y + (i + (up ? -late : late)) * z + 1, z - 2, z - 2, C.mint, C.teal, 3));
  span(Math.max(out.length, into.length)).forEach(n => { const a = out[n], b = into[n], f = a || b, t = b || a; g.fade(a && b ? 1 : a ? 1 - late : late, () => g.box(x + mix(f[1], t[1], late) * z + 1, y + mix(f[0], t[0], late) * z + 1 - Math.sin(Math.PI * late) * 26, z - 2, z - 2, C.gold, C.brown, 3)); });
}
return {name: 'Ranks on a clock: the two solutions', poster: 8.4, logic: {rank, hour, flip, A, B, WIRE, FIRST, LATE, PAIR, RING, SEVEN, CIRCLES, STRIP, MACHINE, GOAL, RINGMATCH, THEIRS, CRANKS, crank, theta}, scenes: [
  /* 1 */ [16, 'Two answers', (g, s) => {
    g.say(on(s, .2), 320, 38, 'December 2026: the problem is solved, **twice, on the same day**.', {w: 580, size: 21, tone: 'bare'});
    centred(g, [7, 2], 100, 200, 17); g.say(on(s, 1.4), 100, 262, 'rank $5$, hour $0$', {tone: 'bare'});
    const a = go(s, 3, 4.2), b = go(s, 6.4, 7.6); g.hop([176, 180], [330, 122], 14, a, C.rust, 4); g.fade(go(s, 3.8, 4.4), () => centred(g, [8, 1], 418, 118, 16, C.gold, C.brown)); g.hop([176, 220], [360, 262], -14, b, C.teal, 4); g.fade(go(s, 7.2, 7.8), () => centred(g, THEIRS[1], 398, 270, 13));
    g.say(on(s, 4.2), 562, 118, '**Simon Watts**', {tone: 'gold', w: 140}); g.say(on(s, 7.6), 536, 250, '**Mohan Li, Hongshu Lin, Wenston Zang**', {tone: 'green', w: 176});
    g.say(on(s, 9.6), 320, 354, '$\\operatorname{rank}(f(\\lambda))\\equiv\\operatorname{rank}(\\lambda)+1\\pmod 5,\\qquad f^5=\\mathrm{id}$', {size: 21, w: 600, tone: 'blue'});
    g.say(on(s, 12), 320, 404, 'The same laws, but not the same rule. Let’s see how each one works.', {w: 580, tone: 'bare', size: 19});
  }],
  /* 2 */ [25, 'One shared idea', (g, s) => {
    const D = s - 10, each = 1.15;
    span(4).forEach(i => g.grow([WALK[2 * i], WALK[2 * i + 1]], go(s, 4, 5), C.blue, 4)); span(3).forEach(i => g.grow([WALK[2 * i + 1], WALK[2 * i + 2]], go(s, 7, 8), C.rust, 4));
    [0, 2].forEach(i => g.grow([LOOP[i], LOOP[i + 1]], go(s, 4, 5), C.blue, 4)); [1, 3].forEach(i => g.grow([LOOP[i], LOOP[(i + 1) % 4]], go(s, 7, 8), C.rust, 4));
    if (D > 0) { const n = Math.min(7, D / each), i = Math.min(6, Math.floor(n)); for (let q = 0; q <= i; q++) { const k = q < i ? 1 : go(n - i, 0, .8); g.fade(.3, () => g.grow([WALK[q], WALK[q + 1]], k, C.gold, 17)); } }
    WALK.forEach((p, i) => g.fade(go(s, .6 + i * .15, 1 + i * .15), () => { const end = !i || i === 7; g.disc(...p, 19, i % 2 ? C.blush : C.mint, i % 2 ? C.red : C.teal, 2.6); g.text(...p, i % 2 ? '−' : '+', 27, i % 2 ? C.red : C.deep, 'center', 700); if (end) g.box(p[0] - 25, p[1] - 25, 50, 50, null, C.ink, 9, 2.6); }));
    LOOP.forEach((p, i) => g.fade(go(s, 1.6 + i * .15, 2 + i * .15), () => { g.disc(...p, 15, i % 2 ? C.blush : C.mint, i % 2 ? C.red : C.teal, 2.2); g.text(...p, i % 2 ? '−' : '+', 22, i % 2 ? C.red : C.deep, 'center', 700); }));
    g.say(on(s, .2), 200, 38, 'Both papers use this idea by Garsia and Milne (1981): objects with $+$ and $-$.', {w: 350, tone: 'bare', size: 19});
    g.say(on(s, 1.6, 9.6), 524, 74, 'The two boxed ones are what we want to pair.', {w: 212});
    g.say(on(s, 4, 9.6), 524, 170, '**Blue:** a first rule pairs them all, each $+$ with a $-$.', {w: 212, tone: 'blue'});
    g.say(on(s, 7, 9.6), 524, 280, '**Orange:** a second rule pairs all but the boxed ones.', {w: 212, tone: 'gold'});
    g.say(on(s, 10), 524, 66, 'Start in a box. Go along blue, then orange, then blue …', {w: 212, tone: 'gold'});
    g.say(on(s, 13.4), 524, 184, 'Each one in the middle has one join of each colour, so there is always **one way on**.', {w: 212});
    g.say(on(s, 17.8), 524, 306, 'The walk can’t loop back, so it must end in the other box.', {w: 212, tone: 'green'});
    g.say(on(s, 21), 524, 390, 'Go backwards to undo it.', {w: 212, tone: 'blue'});
  }],
  /* 3 */ [15, 'First way: tickets', (g, s) => {
    heads(g, on(s, .3)); sides(g, on(s, .3), {tickets: go(s, 5.8, 6.8)});
    g.say(on(s, .8), 518, 58, '**Watts** first pairs the shapes at hour 0 with those at hour 1.', {w: 222});
    g.say(on(s, 3), 518, 158, 'He doesn’t use that both hours have six. **The rule will prove it.**', {w: 222, tone: 'blue'});
    g.say(on(s, 6), 518, 272, 'Give every shape five **tickets**, numbered $0,1,2,3,4$.', {w: 222, tone: 'gold'}); g.glow(on(s, 6.2, 10.6), 86, Y(0) - 30, 20, 60, s);
    if (s > 7.2) span(5).forEach(i => tag(g, on(s, 7.2 + i * .5, 7.7 + i * .5, .2), [0, 0, i]));
    g.say(on(s, 10.6), 518, 374, 'Then join tickets, not shapes:\n$A_0\\times[5]\\to A_1\\times[5]$', {w: 222, tone: 'green', size: 17.5});
  }],
  /* 4 */ [14, 'First way: tickets', (g, s) => {
    heads(g, 1); let q = 0; WIRE.forEach((row, r) => row.forEach((w, i) => { const a = .4 + q++ * .11; g.fade(s > 6.5 && r ? .16 : .85, () => wire(g, T([0, r, i]), T([1, ...w]), go(s, a, a + .7), HUES[r][1], r ? 2 : 2.8)); })); sides(g, 1);
    if (s > 6.5) { WIRE[0].forEach((w, i) => { const k = on(s, 6.8 + i * .7); tag(g, k, [0, 0, i], C.deep); tag(g, k, [1, ...w], C.deep); }); g.glow(on(s, 6.5), 16, Y(0) - 20, 58, 40, s); }
    g.say(on(s, .4), 518, 72, 'Each ticket walks. Here are all 30 walks. Every ticket on the left meets exactly one on the right.', {w: 222});
    g.say(on(s, 3.8), 518, 166, '$\\Phi_0:A_0\\times[5]\\to A_1\\times[5]$', {w: 230, size: 17.5, tone: 'green'});
    g.say(on(s, 6.5), 518, 244, 'The five tickets of $(7,2)$ go to **three** different shapes.', {w: 222, tone: 'gold'});
    g.say(on(s, 9.6), 518, 350, 'We want one partner, not five tickets. So the tickets must be taken off again.', {w: 222, tone: 'blue'});
  }],
  /* 5 */ [23, 'First way: tickets', (g, s) => {
    heads(g, 1); pairs(g, on(s, 17), [0, 1, 2, 3]); WIRE.forEach((row, r) => { const lost = r > 3 && s > (r === 4 ? 9 : 13.4); g.fade(s > 17 ? .25 : lost ? .35 : 1, () => wire(g, T([0, r, 0]), T([1, ...row[0]]), go(s, 1.2 + r * .5, 2.2 + r * .5), HUES[r][1], 3.4)); }); sides(g, 1, {done: s > 17 ? [0, 1, 2, 3] : []});
    WIRE.forEach((row, r) => { tag(g, on(s, .8 + r * .5, 17), [0, r, 0], HUES[r][1]); tag(g, on(s, 2.2 + r * .5, 17), [1, ...row[0]], HUES[r][1]); });
    g.say(on(s, .3), 518, 66, '**Round 1.** Each shape on the left makes an offer with its ticket 0.', {w: 222, tone: 'gold'});
    g.halo(on(s, 6.4, 11), 364, Y(2), 27, s); g.say(on(s, 6.4, 11.4), 518, 186, 'Shape $(4,3,2)$ gets two offers, on its tickets $1$ and $3$.', {w: 222, to: [394, Y(2)]});
    g.say(on(s, 9, 11.4), 518, 288, '**Lowest ticket wins:** it says yes to ticket $1$.', {w: 222, tone: 'green'});
    g.halo(on(s, 12, 16.4), 364, Y(5), 30, s); g.say(on(s, 12, 16.6), 518, 200, '$(3,1^6)$ gets two as well, on tickets $1$ and $2$. Ticket $1$ wins again.', {w: 222, to: [396, Y(5) - 10], bend: 10});
    g.say(on(s, 17), 518, 186, 'Four pairs are settled.', {w: 222, tone: 'green', size: 20}); g.say(on(s, 19), 518, 284, 'Two shapes on the left were refused. Nobody asked two shapes on the right.', {w: 222});
    [4, 5].forEach(r => g.glow(on(s, 19), 20, Y(r) - 25, 52, 50, s, C.red)); [1, 3].forEach(c => g.glow(on(s, 20.2), 340, Y(c) - 22, 48, 44, s, C.red));
  }],
  /* 6 */ [17, 'First way: tickets', (g, s) => {
    heads(g, 1); g.fade(.3, () => pairs(g, 1, [0, 1, 2, 3])); sides(g, 1, {done: s > 11 ? [0, 1, 2, 3, 4] : [0, 1, 2, 3]}); const at = [2, 5, 8];
    LATE[0].forEach(([p, q], j) => { const k = go(s, at[j], at[j] + 1.6), back = p[0]; wire(g, T(p), T(q), k, back ? C.blue : C.rust, 4); }); LATE[0].forEach(([p, q], j) => { if (!j) tag(g, 1, p, C.rust); if (s > at[j] + 1.6) tag(g, 1, q, p[0] ? C.blue : C.rust); });
    g.say(on(s, .3), 518, 62, '**Round 2.** The square $(3,3,3)$ was refused, so it walks on.', {w: 222, tone: 'gold'});
    g.say(on(s, 2.4, 4.6, .5), 518, 150, 'Its offer reached ticket $3$ of $(4,3,2)$.', {w: 222});
    g.say(on(s, 5), 518, 184, 'That shape is taken. Go back to **its partner**, to the ticket with the same number, $3$.', {w: 222, tone: 'blue'});
    g.say(on(s, 8), 518, 304, 'Follow that ticket’s own walk. It ends at $(4,4,1)$.', {w: 222}); g.halo(on(s, 9.6), 364, Y(3), 28, s);
    g.say(on(s, 11), 518, 386, '$(4,4,1)$ is free: **a new pair**.', {w: 222, tone: 'green'});
  }],
  /* 7 */ [13, 'First way: tickets', (g, s) => {
    heads(g, 1); g.fade(on(s, 0, undefined, .8), () => span(6).forEach(r => wire(g, T([0, r, 2]), T([1, PAIR[r], 2]), 1, HUES[r][1], 6))); sides(g, 1, {done: span(6), tickets: 1 - go(s, .5, 1.5)});
    g.say(on(s, .6), 518, 80, 'The last shape finds its partner too. The tickets are gone: a rule $g_0$ from hour 0 to hour 1.', {w: 222, tone: 'green'});
    g.say(on(s, 3.6), 518, 212, '**Does it always finish?** Every round settles at least one pair, so yes.', {w: 222, tone: 'gold'});
    g.say(on(s, 7.4), 518, 316, 'In the end nobody is left on either side. So $|A_0|=|A_1|$.', {w: 222});
  }],
  /* 8 */ [26, 'First way: tickets', (g, s) => {
    const at = span(5).map(h => spot(196, 222, 140, h, 5)), CH = [[7, 2], [8, 1], [6, 1, 1, 1], [3, 2, 2, 1, 1], [4, 2, 1, 1, 1]], E = (a, b, r = 40) => { const d = Math.hypot(at[b][0] - at[a][0], at[b][1] - at[a][1]), u = [(at[b][0] - at[a][0]) / d, (at[b][1] - at[a][1]) / d]; return [[at[a][0] + u[0] * r, at[a][1] + u[1] * r], [at[b][0] - u[0] * r, at[b][1] - u[1] * r]]; };
    const step = (k, a, b, colour, w = 5) => { if (k <= 0) return; const [p, q] = E(a, b); g.arrow(p, between(p, q, Math.max(.2, k)), colour, w); }, late = s > 16.5;
    g.line([[196, 24], [196, 424]], C.line, 2.4, [7, 7]);
    if (!late) { step(go(s, 1.4, 2.4), 0, 1, C.teal); step(go(s, 3, 4), 1, 2, C.teal); step(go(s, 7, 8), 0, 4, C.rust); step(go(s, 8, 9), 4, 3, C.rust); }
    else [0, 1, 2, 3, 4].forEach(i => step(go(s, 16.8 + i * .9, 17.5 + i * .9), i, (i + 1) % 5, C.deep, 6));
    at.forEach((p, h) => { g.disc(...p, 36, C.paper, C.line, 2.4); g.fade(on(s, [.4, 2.2, 3.8, 8.8, 7.8][h]), () => centred(g, CH[h], ...p, 6.6, ...(h ? h < 3 ? HUES[0] : HUES[1] : HUES[2]))); const q = spot(196, 222, 194, h, 5); g.text(...(h === 0 ? [250, 58] : h === 1 ? [366, 132] : h === 4 ? [26, 132] : h === 2 ? [330, 372] : [62, 372]), h, 23, C.soft); });
    g.say(on(s, .4, 4.8), 512, 54, 'Then $g_1$, from hour 1 to hour 2, in the same way.', {w: 236, tone: 'green'});
    g.say(on(s, 5.4, 16), 512, 84, '**Flip** $J$: rows become columns, and hours $1$ and $4$ change places. So flip, use the rule, flip back.', {w: 236, tone: 'gold'});
    g.say(on(s, 9.4, 16), 512, 226, '$B_1=g_0,\\quad B_2=g_1 g_0$', {w: 236, size: 19}); g.say(on(s, 10.6, 16), 512, 282, '$B_{-j}=J\\,B_j\\,J$', {w: 236, size: 21});
    g.say(on(s, 12.6, 16), 512, 366, 'So one shape at hour 0 gives a shape at **every** hour.', {w: 236, tone: 'blue'});
    g.say(on(s, 16.6), 512, 62, 'Now go round the clock. That is $f$.', {w: 236, tone: 'green', size: 20});
    g.say(on(s, 19), 512, 150, '$f(\\lambda)=B_{r+1}\\bigl(B_r^{-1}(\\lambda)\\bigr)$', {w: 250, size: 20, tone: 'green'});
    g.say(on(s, 20.6), 512, 246, 'From hour $r$, go home to hour $0$, then out again to hour $r+1$.', {w: 236}); g.say(on(s, 23), 512, 364, 'The circle has to close, because every step starts from the same home.', {w: 236, tone: 'blue'});
  }],
  /* 9 */ [24, 'Second way: a move', (g, s) => {
    const P = [5, 3, 3, 1], Q = theta(P, 0), z = 34, x = 60, y = 104, back = s > 15.5, k = back ? go(s, 16, 18.4) : go(s, 5.4, 8.4);
    g.say(on(s, .2), 320, 34, 'Li, Lin and Zang start from a move that Dyson found in 1969.', {tone: 'bare', size: 20, w: 590});
    if (back) turn(g, Q, 3, k, x, y, z); else turn(g, P, 0, k, x, y, z);
    if (!back) g.glow(on(s, 2.4, 5.2), x, y, 5 * z, z, s); g.say(on(s, 1.8, 5.2), 478, 128, 'Take off the **first row** …', {w: 250, tone: 'gold', size: 20, to: [x + 5 * z + 6, y + z / 2]});
    if (!back) g.glow(on(s, 8.6, 15), x, y, z, 4 * z, s); g.say(on(s, 8.4, 15.2), 478, 128, '… and put a **column** on the left.', {w: 250, tone: 'gold', size: 20, to: [x + 4 * z + 8, y + z]});
    g.say(on(s, 10.6, 15.2), 470, 214, 'Five squares left, four came. One is lost.', {w: 260}); g.say(on(s, 12.4), 470, 300, 'A number $s$, the **threshold**, goes along and remembers it.', {w: 270, tone: 'blue'});
    g.say(1, 150, 300, '$s=' + (back ? (k > .5 ? 0 : 3) : k > .5 ? 3 : 0) + '$', {tone: 'green', size: 24});
    g.say(on(s, 15.6), 478, 150, 'So the move can go **back**: column off, row on.', {w: 260, tone: 'gold', size: 20}); g.say(on(s, 19.4), 320, 388, 'No tickets here. **One partition walks alone.**', {w: 520, tone: 'green', size: 20});
  }],
  /* 10 */ [29, 'Second way: a move', (g, s) => {
    const each = 2.45, from = 4.2, u = Math.max(0, (s - from) / each), i = Math.min(7, Math.floor(u)), f = u - i, M = MACHINE[i], done = u >= 8, z = 42, x = 52, y = 98, nx = MACHINE[Math.min(7, i + 1)], k = done ? 1 : go(f, .05, .6), sw = !done && i < 7 ? go(f, .62, .9) : 0;
    g.say(on(s, .2), 320, 34, 'Their machine: the move takes turns with a step that only changes numbers.', {tone: 'bare', size: 19, w: 600});
    if (done) shape(g, GOAL, x, y, z, C.gold, C.brown); else turn(g, M[0], M[6], k, x, y, z);
    [['x', 2], ['w', 3], ['d', 4]].forEach(([n, q], j) => { const cx = 330 + j * 92, was = M[q], will = nx[q], ch = sw > 0 && was !== will; g.disc(cx, 128, 34, ch ? C.gold : C.paper, ch ? C.brown : C.teal, 3); g.text(cx, 128, minus(sw > .5 ? will : was), 25, C.deep, 'center', 700); g.text(cx, 180, n, 20, C.soft); });
    g.line([[560, 160], [628, 160]], C.brown, 4); const shelf = sw > .5 ? nx[5] : M[5]; if (!done) shelf.forEach(v => { g.box(576, 124, 34, 34, C.gold, C.brown, 4); g.text(593, 141, v, 20); }); g.text(594, 180, 'shelf', 17, C.soft);
    g.say(on(s, 1.4, 12), 470, 240, 'Three counters and a shelf keep the balance.', {w: 280, tone: 'blue'});
    g.say(on(s, 12.4, 19.4), 470, 240, 'A number that gets too big goes on the shelf. Later it comes down again.', {w: 290, tone: 'gold'});
    g.say(on(s, 16.4, 24.4), 470, 326, 'Even no squares at all is fine on the way.', {w: 290});
    g.say(on(s, .8), 130, 318, s < from + 8 * each ? 'turn $' + Math.min(8, i + 1) + '$ of $8$' : '**the end**', {tone: 'bare', size: 20});
    g.say(on(s, 24.9), 470, 262, 'From $(5)$ at hour $4$ to $(2,1^3)$ at hour $5$, on the clock with seven hours.', {w: 300, tone: 'green'}); g.say(on(s, 26), 320, 386, 'It can’t get stuck: neither $12$ nor $13$ is a square modulo $5$ or $7$.', {w: 560, tone: 'blue'});
  }],
  /* 11 */ [17, 'Second way: a move', (g, s) => {
    const A = [3, 4, 5], B = [5, 6, 0], gone = go(s, 7.4, 8.6), at = (cx, h) => spot(cx, 214, 100, h, 7);
    g.say(on(s, .2), 320, 34, 'These walks join **groups of hours**, not single ones.', {tone: 'bare', size: 21, w: 580});
    g.arrow([264, 214], between([264, 214], [376, 214], Math.max(.2, go(s, 2.4, 3.6))), C.rust, 6 * Math.min(1, s / 2)); g.say(on(s, 3), 320, 186, '$U_3$', {tone: 'bare', size: 22});
    [[144, A], [496, B]].forEach(([cx, S], q) => { g.disc(cx, 214, 100, null, C.line, 2.4); span(7).forEach(h => { const l = S.includes(h) ? (h === 5 ? 1 - gone : 1) : 0, p = at(cx, h); g.disc(...p, 21, C.paper, C.line); g.fade(l * on(s, .8 + q), () => g.disc(...p, 21, q ? C.teal : C.gold, q ? C.deep : C.brown)); g.text(...p, h, 21, l > .5 && q ? '#fff' : C.ink); }); });
    g.halo(on(s, 5.4, 8.4), ...at(144, 5), 23, s, C.red); g.halo(on(s, 5.4, 8.4), ...at(496, 5), 23, s, C.red);
    g.say(on(s, 5, 10.6), 320, 386, 'Hour $5$ stands on both sides. **Cancel it.**', {w: 430, tone: 'red', size: 20}); g.say(on(s, 11), 320, 378, 'Now hours $3$ and $4$ go to $6$ and $0$. But we need hour $3$ and hour $0$ alone. The mirror helps, because it swaps $3$ and $4$.', {w: 590, tone: 'gold'});
  }],
  /* 12 */ [24, 'Second way: a move', (g, s) => {
    const P = [[116, 116], [330, 116], [330, 304], [116, 304]], mids = P.map((p, i) => between(p, P[(i + 1) % 4], .5)), lit = i => i % 2 ? on(s, 15) : 0, w = go(s, 5, 9) * 4;
    g.say(on(s, .2), 222, 30, 'So they draw rings. Here is one for size 12.', {tone: 'bare', size: 20, w: 380});
    P.forEach((p, i) => { const q = P[(i + 1) % 4], c = lit(i); g.grow([p, q], go(s, .8 + i * .5, 1.5 + i * .5), C.line, 4); g.fade(c, () => g.line([p, q], C.gold, 13)); });
    if (s > 5 && s < 10) { const i = Math.min(3, Math.floor(w)); g.disc(...between(P[i], P[(i + 1) % 4], w - i), 9, C.rust); }
    RINGMATCH.forEach(([l, h], i) => { g.fade(go(s, 1.2 + i * .5, 1.8 + i * .5), () => { g.disc(...P[i], 46, i % 2 ? C.paper : C.mint, C.teal, 2.6); centred(g, l, ...P[i], 9.4, ...(i % 2 ? HUES[2] : HUES[0])); }); g.fade(on(s, 6 + i * .9), () => { g.disc(...mids[i], 17, h === 2 ? C.gold : C.paper, C.brown, 2.4); g.text(...mids[i], h, 20, C.ink, 'center', 700); }); });
    g.say(on(s, 2.4), 516, 62, 'Green discs: hour $0$. White discs: hour $3$. Every shape has two joins.', {w: 214}); g.say(on(s, 6), 516, 180, 'Walk round and give each join a **height**: one up or one down at every shape.', {w: 214, tone: 'blue'});
    g.halo(on(s, 11.4, 15), ...mids[1], 20, s); g.say(on(s, 11.4), 516, 286, 'Take a **highest** join, and then every second one.', {w: 214, tone: 'gold'}); g.say(on(s, 16), 516, 370, 'Now each shape has one partner.', {w: 214, tone: 'green'});
    g.say(on(s, 19), 196, 392, 'The mirror gives the other half here too, and the circle closes.', {w: 350});
  }],
  /* 13 */ [25, 'Side by side', (g, s) => {
    const step = Math.max(0, (s - 3) / 2.3), i = Math.min(5, Math.floor(step)), h = i < 5 ? i + go(step - i, .3, .8) : 5, near = q => Math.round(h) % 5 === q, late = s > 17;
    g.say(on(s, .2), 320, 32, 'Same start, same laws, **different circles**.', {tone: 'bare', size: 22, w: 580});
    const R = late ? [[[6, 3], [5, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1], [5, 4]], [[6, 3], [5, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1], [3, 2, 1, 1, 1, 1], [6, 2, 1]]] : [RING, THEIRS];
    [[158, R[0], C.gold, C.brown], [482, R[1], C.mint, C.teal]].forEach(([cx, ring, a, b], q) => { dial(g, cx, 220, 58, 5, late ? null : h, () => 0, 14); ring.forEach((p, j) => { const o = hour(p), P = spot(cx, 220, 118, o, 5); centred(g, p, ...P, near(o) && !late || late && [4, 0, 1].includes(o) ? 9.2 : 7.4, ...(near(o) && !late || late && [4, 0, 1].includes(o) ? [a, b] : HUES[0])); }); });
    g.say(on(s, .8), 158, 366, '**Watts**', {tone: 'gold'}); g.say(on(s, .8), 482, 366, '**Li, Lin and Zang**', {tone: 'green'});
    g.say(on(s, 3.4, 16.4), 320, 408, 'After $(7,2)$ they part. After five moves both are home.', {w: 520, tone: 'bare', size: 19});
    if (late) [158, 482].forEach(cx => [[4, 0], [0, 1]].forEach(([a, b], j) => { const p = spot(cx, 220, 84, a, 5), q = spot(cx, 220, 84, b, 5); g.arrow(p, between(p, q, Math.max(.15, go(s, 17.6 + j, 18.6 + j))), C.rust, 4); }));
    g.say(on(s, 18.4), 320, 408, 'Only **three** of the 30 moves for size 9 are the same. Here are two.', {w: 610, tone: 'blue', size: 16.5});
  }],
  /* 14 */ [17, 'What each one adds', (g, s) => {
    const step = Math.max(0, (s - 4) * 1.1), n = Math.min(11, Math.floor(step)), now = n % 11; g.say(on(s, .2), 320, 28, 'Li, Lin and Zang also solve it for the **crank**, a second score.', {tone: 'bare', size: 20, w: 590});
    g.disc(204, 226, 112, null, C.line, 2.4); CRANKS.forEach((p, i) => { const h = mod(crank(p), 11), lit = i === now && s > 4, on1 = go(s, .3 + i * .12, .7 + i * .12); g.fade(on1, () => { centred(g, p, ...spot(204, 226, 158, h, 11), 8.4, ...HUES[lit ? 1 : 0]); g.disc(...spot(204, 226, 112, h, 11), 14, lit ? C.deep : C.paper, C.line); g.text(...spot(204, 226, 112, h, 11), h, 15.5, lit ? '#fff' : C.ink); }); });
    if (s > 4 && n < 11) { const a = mod(crank(CRANKS[now]), 11), b = a + 2; const p = spot(204, 226, 92, a, 11), q = spot(204, 226, 92, b, 11); g.arrow(p, between(p, q, Math.max(.2, go(step - n, .2, .8))), C.rust, 4); }
    g.say(on(s, 2), 510, 108, 'It even works on a clock with **eleven** hours, where the rank fails.', {w: 226, tone: 'green'}); g.say(on(s, 5.6), 510, 210, 'Eleven shapes of size 6. Two hours on at each step.', {w: 226}); g.say(on(s, 9.4), 510, 326, 'From this follow rules by 5 and 7 for counting **smallest parts**, first proved by Andrews.', {w: 226, tone: 'blue'});
  }],
  /* 15 */ [18, 'What each one adds', (g, s) => {
    const step = Math.max(0, (s - 3) / 2.1), i = Math.min(5, Math.floor(step)), k = i < 5 ? go(step - i, .2, .8) : 0, z = 30; if (i < 5) morph(g, STRIP[i], STRIP[(i + 1) % 5], k, 40, 86, z); else shape(g, STRIP[0], 40, 86, z);
    g.say(on(s, .2), 320, 34, 'Watts has two more rules. One just **slides squares**.', {w: 590, size: 20, tone: 'bare'});
    dial(g, 330, 216, 56, 5, i + k, h => h === (k > .5 ? i + 1 : i) % 5, 15); g.say(on(s, 2), 512, 112, 'It works on $99\\%$ of the shapes of size 254. The others use the tickets.', {w: 224, tone: 'gold'});
    g.say(on(s, 6), 512, 226, 'Another one counts. Its work is proved to grow only like a power of the size.', {w: 224}); 
    g.fade(on(s, 10), () => { g.disc(66, 366, 24, C.mint, C.teal, 3); g.tick(66, 366, 11); }); g.say(on(s, 10), 340, 366, '**Lean**, a program that checks proofs, confirms his circle rules for every size.', {w: 460, tone: 'green', size: 19.5});
  }],
  /* 16 */ [23, 'One day in December', (g, s) => {
    const X = h => 52 + h / 24 * 536, y = 236, t = s < 2 ? 0 : Math.min(24, (s - 2) * 1.5), sun = Math.sin(Math.PI * t / 24);
    g.say(on(s, .2), 320, 32, '23 December 2026, in UTC', {tone: 'big', size: 24, w: 500}); g.area([[52, y], [X(t), y], [X(t), y + 16], [52, y + 16]], C.mint); g.box(52, y, 536, 16, null, C.line, 6, 2);
    [0, 6, 12, 18, 24].forEach(h => { g.line([[X(h), y + 16], [X(h), y + 24]], C.soft, 2); g.text(X(h), y + 38, h + ':00', 15.5, C.soft); }); g.disc(X(t), y - 24 - sun * 14, 11, C.gold, C.brown, 2.4); g.line([[X(t), y - 10 - sun * 14], [X(t), y + 16]], C.brown, 2.4);
    [[.62, C.rust], [14.43, C.rust], [15.11, C.teal], [22.53, C.rust]].forEach(([h, c]) => g.fade(go(t, h, h + .5), () => g.disc(X(h), y + 8, 9, c, '#fff', 2)));
    g.say(on(s, 2.6), 118, 120, '**0:37** Watts puts his manuscript on GitHub.', {w: 176, tone: 'gold', size: 17, to: [X(.62), y - 4]});
    g.say(on(s, 11.7), 300, 322, '**14:26** His finished paper and Lean proofs are there.', {w: 220, tone: 'gold', size: 17, to: [X(14.43) - 3, y + 26]});
    g.say(on(s, 12.4), 408, 108, '**15:06** Li, Lin and Zang send theirs to arXiv.', {w: 200, tone: 'green', size: 17, to: [X(15.11), y - 4]});
    g.say(on(s, 17.2), 546, 322, '**22:32** Watts’s paper is on Hexagon.', {w: 156, tone: 'gold', size: 17, to: [X(22.53), y + 28]});
    g.say(on(s, 18.6), 320, 398, 'Open since 2019, then two papers **41 minutes** apart. Neither mentions the other.', {w: 420, tone: 'blue', size: 18});
  }],
  /* 17 */ [14, 'One day in December', (g, s) => {
    const cx = 320, cy = 176; dial(g, cx, cy, 78, 5, s * .5, h => h === Math.round(s * .5) % 5, 17); RING.forEach((p, i) => centred(g, p, ...spot(cx, cy, 134, i, 5), 7, ...HUES[i === Math.round(s * .5) % 5 ? 1 : 0]));
    g.say(on(s, .4), 96, 240, 'Two proofs by different people make the answer **safer**.', {w: 172, tone: 'green'}); g.say(on(s, 3), 546, 240, 'Both are preprints. Referees haven’t checked them yet.', {w: 172});
    g.say(on(s, 6), 320, 344, '**Still open:** one simple move for every shape, with no walks at all.', {w: 560, tone: 'gold', size: 19.5}); g.say(on(s, 9.4), 320, 400, 'Now every shape knows **who comes next**.', {tone: 'bare', size: 21, w: 500});
  }]
]};
});
