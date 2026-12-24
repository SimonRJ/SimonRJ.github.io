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
return {name: 'Ranks on a clock: the solution', poster: 172, logic: {rank, hour, flip, A, B, WIRE, FIRST, LATE, PAIR, RING, SEVEN, CIRCLES, STRIP}, scenes: [
  /* 1 */ [15, 'The answer', (g, s) => {
    g.say(on(s, .2), 320, 44, 'In December 2026 **Simon Watts** gave a rule $f$ that works for every size $5n+4$.', {w: 560, size: 20.5, tone: 'bare'});
    centred(g, [7, 2], 130, 132, 21); const k = go(s, 2.6, 3.8); g.hop([224, 130], [406, 130], 18, k, C.rust, 4); g.say(k, 315, 92, '$f$', {tone: 'bare', size: 27}); g.fade(go(s, 3.4, 4), () => centred(g, [8, 1], 506, 132, 21, C.gold, C.brown));
    g.say(on(s, 4.6), 130, 184, 'rank $5$, hour $0$', {tone: 'bare'}); g.say(on(s, 4.6), 506, 184, 'rank $6$, hour $1$', {tone: 'bare'});
    g.say(on(s, 6.4), 320, 246, '$\\operatorname{rank}(f(\\lambda))\\equiv\\operatorname{rank}(\\lambda)+1\\pmod 5$', {size: 23, w: 500, tone: 'green'});
    g.say(on(s, 8.4), 320, 308, '$f^5=\\mathrm{id}$', {size: 23, tone: 'green'}); g.say(on(s, 9.4), 320, 352, 'Five moves bring every shape home.', {tone: 'bare', w: 420});
    g.say(on(s, 11.4), 320, 396, 'Let’s build it for size 9.', {size: 20, tone: 'gold', w: 400});
  }],
  /* 2 */ [18, 'Five tickets each', (g, s) => {
    heads(g, on(s, .3)); sides(g, on(s, .3), {tickets: go(s, 7, 8)});
    g.say(on(s, .8), 518, 58, 'First job: pair the shapes at hour 0 with the shapes at hour 1.', {w: 222});
    g.say(on(s, 3.6), 518, 164, 'We won’t use the fact that both hours have six. **The rule will prove it.**', {w: 222, tone: 'blue'});
    g.say(on(s, 7.2), 518, 272, 'Give every shape five **tickets**, numbered $0,1,2,3,4$.', {w: 222, tone: 'gold'}); g.glow(on(s, 7.4, 12.5), 86, Y(0) - 30, 20, 60, s);
    if (s > 8.4) span(5).forEach(i => tag(g, on(s, 8.4 + i * .5, 8.9 + i * .5, .2), [0, 0, i]));
    g.say(on(s, 12.6), 518, 374, 'Then join tickets, not shapes:\n$A_0\\times[5]\\to A_1\\times[5]$', {w: 222, tone: 'green', size: 17.5});
  }],
  /* 3 */ [30, 'Five tickets each', (g, s) => {
    const D = s - 12, each = 1.35;
    span(4).forEach(i => g.grow([WALK[2 * i], WALK[2 * i + 1]], go(s, 4, 5), C.blue, 4)); span(3).forEach(i => g.grow([WALK[2 * i + 1], WALK[2 * i + 2]], go(s, 7, 8), C.rust, 4));
    [0, 2].forEach(i => g.grow([LOOP[i], LOOP[i + 1]], go(s, 4, 5), C.blue, 4)); [1, 3].forEach(i => g.grow([LOOP[i], LOOP[(i + 1) % 4]], go(s, 7, 8), C.rust, 4));
    if (D > 0) { const n = Math.min(7, D / each), i = Math.min(6, Math.floor(n)); for (let q = 0; q <= i; q++) { const k = q < i ? 1 : go(n - i, 0, .8); g.fade(.3, () => g.grow([WALK[q], WALK[q + 1]], k, C.gold, 17)); } }
    WALK.forEach((p, i) => g.fade(go(s, .6 + i * .15, 1 + i * .15), () => { const end = !i || i === 7; g.disc(...p, 19, i % 2 ? C.blush : C.mint, i % 2 ? C.red : C.teal, 2.6); g.text(...p, i % 2 ? '−' : '+', 27, i % 2 ? C.red : C.deep, 'center', 700); if (end) g.box(p[0] - 25, p[1] - 25, 50, 50, null, C.ink, 9, 2.6); }));
    LOOP.forEach((p, i) => g.fade(go(s, 1.6 + i * .15, 2 + i * .15), () => { g.disc(...p, 15, i % 2 ? C.blush : C.mint, i % 2 ? C.red : C.teal, 2.2); g.text(...p, i % 2 ? '−' : '+', 22, i % 2 ? C.red : C.deep, 'center', 700); }));
    g.say(on(s, .2), 200, 38, 'Where do the joins come from? The idea uses sums with $+$ and $-$ terms.', {w: 350, tone: 'bare', size: 19});
    g.say(on(s, 1.6, 11.6), 524, 74, 'The two boxed terms are tickets, one from each hour.', {w: 212});
    g.say(on(s, 4, 11.6), 524, 170, '**Blue:** all the terms cancel in pairs, one $+$ with one $-$.', {w: 212, tone: 'blue'});
    g.say(on(s, 7, 11.6), 524, 280, '**Orange:** all the terms except the tickets cancel in another way.', {w: 212, tone: 'gold'});
    g.say(on(s, 12), 524, 66, 'Start at a ticket. Go along blue, then orange, then blue …', {w: 212, tone: 'gold'});
    g.say(on(s, 16.4), 524, 184, 'Each term in the middle has one join of each colour, so there is always **one way on**.', {w: 212});
    g.say(on(s, 21.8), 524, 306, 'The walk can’t loop back, so it must end at the other ticket.', {w: 212, tone: 'green'});
    g.say(on(s, 25.4), 524, 390, 'Go backwards to undo it.', {w: 212, tone: 'blue'});
  }],
  /* 4 */ [17, 'Five tickets each', (g, s) => {
    heads(g, 1); let q = 0; WIRE.forEach((row, r) => row.forEach((w, i) => { const a = .4 + q++ * .11; g.fade(s > 6.5 && r ? .16 : .85, () => wire(g, T([0, r, i]), T([1, ...w]), go(s, a, a + .7), HUES[r][1], r ? 2 : 2.8)); })); sides(g, 1);
    if (s > 6.5) { WIRE[0].forEach((w, i) => { const k = on(s, 6.8 + i * .7); tag(g, k, [0, 0, i], C.deep); tag(g, k, [1, ...w], C.deep); }); g.glow(on(s, 6.5), 16, Y(0) - 20, 58, 40, s); }
    g.say(on(s, .4), 518, 72, 'Here are all 30 walks. Every ticket on the left meets exactly one on the right.', {w: 222});
    g.say(on(s, 3.8), 518, 166, '$\\Phi_0:A_0\\times[5]\\to A_1\\times[5]$', {w: 230, size: 17.5, tone: 'green'});
    g.say(on(s, 6.5), 518, 244, 'The five tickets of $(7,2)$ go to **three** different shapes.', {w: 222, tone: 'gold'});
    g.say(on(s, 11.4), 518, 350, 'We want one partner, not five tickets. So the tickets must be taken off again.', {w: 222, tone: 'blue'});
  }],
  /* 5 */ [24, 'One partner each', (g, s) => {
    heads(g, 1); pairs(g, on(s, 17), [0, 1, 2, 3]); WIRE.forEach((row, r) => { const lost = r > 3 && s > (r === 4 ? 9 : 13.4); g.fade(s > 17 ? .25 : lost ? .35 : 1, () => wire(g, T([0, r, 0]), T([1, ...row[0]]), go(s, 1.2 + r * .5, 2.2 + r * .5), HUES[r][1], 3.4)); }); sides(g, 1, {done: s > 17 ? [0, 1, 2, 3] : []});
    WIRE.forEach((row, r) => { tag(g, on(s, .8 + r * .5, 17), [0, r, 0], HUES[r][1]); tag(g, on(s, 2.2 + r * .5, 17), [1, ...row[0]], HUES[r][1]); });
    g.say(on(s, .3), 518, 66, '**Round 1.** Each shape on the left makes an offer with its ticket 0.', {w: 222, tone: 'gold'});
    g.halo(on(s, 6.4, 11), 364, Y(2), 27, s); g.say(on(s, 6.4, 11.4), 518, 186, 'Shape $(4,3,2)$ gets two offers, on its tickets $1$ and $3$.', {w: 222, to: [394, Y(2)]});
    g.say(on(s, 9, 11.4), 518, 288, '**Lowest ticket wins:** it says yes to ticket $1$.', {w: 222, tone: 'green'});
    g.halo(on(s, 12, 16.4), 364, Y(5), 30, s); g.say(on(s, 12, 16.6), 518, 200, '$(3,1^6)$ gets two as well, on tickets $1$ and $2$. Ticket $1$ wins again.', {w: 222, to: [396, Y(5) - 10], bend: 10});
    g.say(on(s, 17), 518, 186, 'Four pairs are settled.', {w: 222, tone: 'green', size: 20}); g.say(on(s, 19), 518, 284, 'Two shapes on the left were refused. Nobody asked two shapes on the right.', {w: 222});
    [4, 5].forEach(r => g.glow(on(s, 19), 20, Y(r) - 25, 52, 50, s, C.red)); [1, 3].forEach(c => g.glow(on(s, 20.2), 340, Y(c) - 22, 48, 44, s, C.red));
  }],
  /* 6 */ [21, 'One partner each', (g, s) => {
    heads(g, 1); g.fade(.3, () => pairs(g, 1, [0, 1, 2, 3])); sides(g, 1, {done: s > 14 ? [0, 1, 2, 3, 4] : [0, 1, 2, 3]}); const at = [2, 6, 10];
    LATE[0].forEach(([p, q], j) => { const k = go(s, at[j], at[j] + 1.6), back = p[0]; wire(g, T(p), T(q), k, back ? C.blue : C.rust, 4); }); LATE[0].forEach(([p, q], j) => { if (!j) tag(g, 1, p, C.rust); if (s > at[j] + 1.6) tag(g, 1, q, p[0] ? C.blue : C.rust); });
    g.say(on(s, .3), 518, 62, '**Round 2.** The square $(3,3,3)$ was refused, so it walks on.', {w: 222, tone: 'gold'});
    g.say(on(s, 2.4, 5.6, .5), 518, 150, 'Its offer reached ticket $3$ of $(4,3,2)$.', {w: 222});
    g.say(on(s, 6), 518, 184, 'That shape is taken. Go back to **its partner**, to the ticket with the same number, $3$.', {w: 222, tone: 'blue'});
    g.say(on(s, 10), 518, 304, 'Follow that ticket’s own walk. It ends at $(4,4,1)$.', {w: 222}); g.halo(on(s, 12), 364, Y(3), 28, s);
    g.say(on(s, 14), 518, 386, '$(4,4,1)$ is free: **a new pair**.', {w: 222, tone: 'green'});
  }],
  /* 7 */ [23, 'One partner each', (g, s) => {
    const L = LATE[1], each = 1.55, from = 3.4, end = from + L.length * each; heads(g, 1); g.fade(.25, () => pairs(g, 1, [0, 1, 2, 3])); sides(g, 1, {done: s > end + .4 ? [0, 1, 2, 3, 4, 5] : [0, 1, 2, 3]}); path(g, s, L, from, each);
    g.say(on(s, .3), 518, 60, 'The last shape, $(2^2,1^5)$, has a longer way to go.', {w: 222, tone: 'gold'});
    const j = Math.max(0, Math.min(L.length, Math.ceil((s - from) / each))); g.say(on(s, from), 518, 126, 'step $' + Math.max(1, j) + '$ of $' + L.length + '$', {w: 222, tone: 'bare', size: 21});
    g.say(on(s, 4.6), 518, 178, '**Orange:** along a ticket’s walk.', {w: 222}); g.say(on(s, 6.4), 518, 264, '**Blue:** back to a partner, with the same ticket number.', {w: 222, tone: 'blue'});
    g.halo(on(s, end), 364, Y(1), 28, s); g.say(on(s, end + .2), 518, 362, 'It ends at $(5,2,1,1)$, the only shape still free.', {w: 222, tone: 'green'});
  }],
  /* 8 */ [17, 'One partner each', (g, s) => {
    heads(g, 1); g.fade(on(s, 0, undefined, .8), () => span(6).forEach(r => wire(g, T([0, r, 2]), T([1, PAIR[r], 2]), 1, HUES[r][1], 6))); sides(g, 1, {done: span(6), tickets: 1 - go(s, .5, 1.5)});
    g.say(on(s, .6), 518, 62, 'The tickets are gone. We have a rule $g_0$ from hour 0 to hour 1.', {w: 222, tone: 'green'});
    g.say(on(s, 4), 518, 160, '**Does it always finish?** Every round settles at least one pair, so yes.', {w: 222, tone: 'gold'});
    g.say(on(s, 8.4), 518, 258, 'In the end nobody is left on either side. So $|A_0|=|A_1|$.', {w: 222}); g.say(on(s, 12), 518, 364, 'You can start from **just one shape**. The rule never needs the lists.', {w: 222, tone: 'blue'});
  }],
  /* 9 */ [18, 'The mirror', (g, s) => {
    const P = [7, 2], z = 27, x = 60, y = 104, k = go(s, 3.4, 5.4);
    g.say(on(s, .2), 320, 38, 'Now a shortcut. Flip a shape over its corner line.', {tone: 'bare', size: 21, w: 580});
    shape(g, P, x, y, z); g.line([[x - 10, y - 10], [x + 172, y + 172]], C.line, 2.4, [7, 7]);
    g.fade(on(s, 2.8), () => P.forEach((v, i) => span(v).forEach(j => { const a = [x + j * z, y + i * z], b = [x + i * z + 0, y + j * z]; g.box(mix(a[0], b[0], k) + 1, mix(a[1], b[1], k) + 1, z - 2, z - 2, C.gold, C.brown, 3); })));
    g.say(on(s, 5.6), 180, 336, 'Rows become columns. We call the flip $J$.', {w: 250, tone: 'gold'});
    g.say(on(s, 8), 476, 116, '$(7,2)$ has rank $7-2=5$', {w: 290, size: 19}); g.say(on(s, 9.4), 476, 168, '$(2^2,1^5)$ has rank $2-7=-5$', {w: 290, size: 19});
    g.say(on(s, 11.4), 476, 236, '$\\operatorname{rank}(J\\lambda)=-\\operatorname{rank}(\\lambda)$', {w: 300, size: 22, tone: 'green'});
    g.say(on(s, 13.6), 476, 320, 'So the flip swaps hours $1$ and $4$, and hours $2$ and $3$. Hour $0$ stays.', {w: 250, tone: 'blue'});
  }],
  /* 10 */ [28, 'The mirror', (g, s) => {
    const at = span(5).map(h => spot(196, 222, 140, h, 5)), CH = [[7, 2], [8, 1], [6, 1, 1, 1], [3, 2, 2, 1, 1], [4, 2, 1, 1, 1]], E = (a, b, r = 40) => { const d = Math.hypot(at[b][0] - at[a][0], at[b][1] - at[a][1]), u = [(at[b][0] - at[a][0]) / d, (at[b][1] - at[a][1]) / d]; return [[at[a][0] + u[0] * r, at[a][1] + u[1] * r], [at[b][0] - u[0] * r, at[b][1] - u[1] * r]]; };
    const step = (k, a, b, colour, w = 5) => { if (k <= 0) return; const [p, q] = E(a, b); g.arrow(p, between(p, q, Math.max(.2, k)), colour, w); }, late = s > 16.5;
    g.line([[196, 24], [196, 424]], C.line, 2.4, [7, 7]);
    if (!late) { step(go(s, 1.4, 2.4), 0, 1, C.teal); step(go(s, 3, 4), 1, 2, C.teal); step(go(s, 7, 8), 0, 4, C.rust); step(go(s, 8, 9), 4, 3, C.rust); }
    else [0, 1, 2, 3, 4].forEach(i => step(go(s, 16.8 + i * .9, 17.5 + i * .9), i, (i + 1) % 5, C.deep, 6));
    at.forEach((p, h) => { g.disc(...p, 36, C.paper, C.line, 2.4); g.fade(on(s, [.4, 2.2, 3.8, 8.8, 7.8][h]), () => centred(g, CH[h], ...p, 6.6, ...(h ? h < 3 ? HUES[0] : HUES[1] : HUES[2]))); const q = spot(196, 222, 194, h, 5); g.text(...(h === 0 ? [250, 58] : h === 1 ? [366, 132] : h === 4 ? [26, 132] : h === 2 ? [330, 372] : [62, 372]), h, 23, C.soft); });
    g.say(on(s, .4, 16), 512, 54, 'Make $g_0$, then $g_1$ from hour 1 to hour 2 in the same way.', {w: 236, tone: 'green'});
    g.say(on(s, 5.4, 16), 512, 168, 'On the left, copy the right side in the mirror: **flip, use the rule, flip back**.', {w: 236, tone: 'gold'});
    g.say(on(s, 9.4, 16), 512, 258, '$B_1=g_0,\\quad B_2=g_1 g_0$', {w: 236, size: 19}); g.say(on(s, 10.6, 16), 512, 310, '$B_{-j}=J\\,B_j\\,J$', {w: 236, size: 21});
    g.say(on(s, 13, 16), 512, 380, 'So one shape at hour 0 gives a shape at **every** hour.', {w: 236, tone: 'blue'});
    g.say(on(s, 16.6), 512, 62, 'Now go round the clock. That is $f$.', {w: 236, tone: 'green', size: 20});
    g.say(on(s, 19), 512, 150, '$f(\\lambda)=B_{r+1}\\bigl(B_r^{-1}(\\lambda)\\bigr)$', {w: 250, size: 20, tone: 'green'});
    g.say(on(s, 20.6), 512, 246, 'From hour $r$, go home to hour $0$, then out again to hour $r+1$.', {w: 236}); g.say(on(s, 24), 512, 364, 'The circle has to close, because every step starts from the same home.', {w: 236, tone: 'blue'});
  }],
  /* 11 */ [24, 'Watch it run', (g, s) => {
    const step = Math.max(0, (s - 2) / 3.6), i = Math.min(5, Math.floor(step)), k = i < 5 ? go(step - i, .3, .8) : 0, now = RING[i % 5], next = RING[(i + 1) % 5], z = 29;
    if (i < 5) morph(g, now, next, k, 34, 92, z); else shape(g, RING[0], 34, 92, z, C.gold, C.brown);
    dial(g, 470, 158, 92, 5, i < 5 ? i + k : 5, h => h === (k > .5 ? i + 1 : i) % 5, 20);
    g.say(on(s, .2), 180, 40, 'Follow $(7,2)$ all the way round.', {tone: 'bare', size: 21, w: 330});
    RING.forEach((p, j) => g.say(on(s, j ? 2 + j * 3.6 : .6) * (i % 5 === j && (i < 5 || !j) && !(k > .15 && k < .85) ? 1 : 0), 190, 314, '$' + NAME(p) + '$, rank $' + p[0] + '-' + p.length + '=' + rank(p) + '$', {tone: 'gold', size: 20, w: 330}));
    RING.forEach((p, j) => g.fade(on(s, .6 + (j ? 1.4 + j * 3.6 : 0)), () => centred(g, p, 392 + j * 52, 316, 4.6, ...HUES[i % 5 === j ? 1 : 0])));
    g.say(on(s, 7), 190, 380, 'Gold squares move. The other squares stay where they are.', {w: 310}); g.say(on(s, 20.4), 494, 382, '**Home** after five moves: $f^5=\\mathrm{id}$', {w: 250, tone: 'green', size: 19});
  }],
  /* 12 */ [18, 'Watch it run', (g, s) => {
    CIRCLES.forEach((ring, c) => { const cx = 82 + c % 3 * 162, cy = 112 + Math.floor(c / 3) * 178; g.fade(go(s, .22 * c, .22 * c + .5), () => { g.disc(cx, cy, 38, null, C.line, 2); ring.forEach(p => { const at = mod(s * .8, 5), near = Math.min(mod(at - hour(p), 5), mod(hour(p) - at, 5)); centred(g, p, ...spot(cx, cy, 58, hour(p), 5), 4, ...HUES[near < .35 ? 1 : 0]); }); g.disc(...spot(cx, cy, 38, s * .8, 5), 5, C.rust); }); });
    g.say(on(s, .3), 562, 74, 'All 30 shapes fall into **six circles**.', {w: 140, tone: 'gold'}); g.say(on(s, 4.4), 562, 196, 'Nothing is missed and nothing is used twice.', {w: 140});
    g.say(on(s, 8.4), 562, 282, '$JfJ=f^{-1}$', {w: 150, size: 21, tone: 'green'}); g.say(on(s, 9.4), 562, 366, 'In the mirror, the circles run **backwards**.', {w: 140, tone: 'blue'});
  }],
  /* 13 */ [15, 'Watch it run', (g, s) => {
    const step = Math.max(0, (s - 3) * .85), here = Math.floor(step) % 7; dial(g, 178, 216, 80, 7, Math.floor(step) + go(step % 1, .3, .9), h => h === here, 16);
    SEVEN.forEach((p, j) => g.fade(go(s, .15 * j, .4 + .15 * j), () => centred(g, p, ...spot(178, 216, 150, j, 7), 13.5, ...HUES[j === here ? 1 : 0])));
    g.say(on(s, .3), 500, 84, 'Seven hours work the same way, for the sizes $5,12,19,\\dots$', {w: 240}); g.say(on(s, 4), 500, 182, 'Each shape now gets **14 tickets** instead of 5.', {w: 240, tone: 'gold'});
    g.say(on(s, 7), 500, 284, 'Three steps down one side, and the mirror gives the other three.', {w: 240, tone: 'blue'}); g.say(on(s, 10.4), 500, 368, '$f^7=\\mathrm{id}$', {size: 23, tone: 'green'});
  }],
  /* 14 */ [26, 'Two more ways', (g, s) => {
    const P = [7, 2], z = 27, x = 52, y = 100, WORD = [0, 0, 1, 0, 0, 0, 0, 0, 1], n = Math.max(0, Math.min(9, Math.floor((s - 3.4) / .75))), wall = 9 - WORD.slice(0, n).filter(b => !b).length, rows = WORD.slice(0, n).filter(b => b).length;
    g.say(on(s, .2), 320, 36, 'The paper has a second way: **count what is still possible**.', {w: 590, size: 20, tone: 'bare'});
    if (s < 13) { g.fade(on(s, .4, 12.4), () => { span(rows).forEach(i => shape(g, [P[i]], x, y + i * z, z)); g.line([[x + wall * z, y - 12], [x + wall * z, y + 92]], C.rust, 5); g.line([[x, y - 12], [x, y + 92]], C.line, 3); });
      WORD.forEach((b, i) => g.fade(i < n ? on(s, .4, 12.4) : 0, () => { g.box(54 + i * 31, 226, 27, 34, b ? C.gold : C.mint, b ? C.brown : C.teal, 5, 1.8); g.text(67.5 + i * 31, 243, b, 20); }));
      g.say(on(s, .8, 12.4), 500, 118, 'Write a shape as 0s and 1s. A wall starts at width 9.', {w: 230}); g.say(on(s, 3.4, 12.4), 500, 210, '$0$: move the wall in by one\n$1$: lay a row up to the wall', {w: 270, tone: 'gold', size: 17.5}); g.say(on(s, 10, 12.4), 300, 326, '$(7,2)$ becomes $001000001$, then zeros.', {w: 420, tone: 'green', size: 20}); }
    else { g.say(on(s, 13), 178, 104, 'At each fork, count the shapes that can still be finished on each branch.', {w: 260}); g.say(on(s, 13), 474, 104, 'Hour 0: 6 splits as $5+1$.\nHour 1: 6 splits as $5+1$.', {w: 280, tone: 'blue'});
      const c = (i, j) => [250 + j * 84, 176 + i * 62], V = [['5·5/6', 4], ['5·1/6', 1], ['1·5/6', 1], ['1·1/6', 0]]; V.forEach(([t, v], q) => { const i = q >> 1, j = q & 1, [X, YY] = c(i, j), a = 16 + q * .9, d = i === j; g.fade(on(s, a), () => { g.box(X, YY, 80, 58, d ? C.mint : C.gold, d ? C.teal : C.brown, 7, 2); g.text(X + 40, YY + 15, t, 14.5, C.ink, 'center', 500); g.text(X + 40, YY + 39, v, 25); }); });
      g.say(on(s, 16.6), 116, 238, 'Same digit: round **down**', {w: 170, tone: 'green', to: [246, 206]}); g.say(on(s, 17.8), 540, 238, 'Different digits: round **up**', {w: 170, tone: 'gold', to: [420, 206]});
      g.say(on(s, 20.4), 320, 340, 'The table always adds up, so in the end each shape has **exactly one** partner left.', {w: 480, size: 19}); g.say(on(s, 22.6), 320, 402, 'The paper proves its work grows only like a power of the size.', {w: 590, tone: 'bare'}); }
  }],
  /* 15 */ [20, 'Two more ways', (g, s) => {
    const step = Math.max(0, (s - 3) / 2.1), i = Math.min(5, Math.floor(step)), k = i < 5 ? go(step - i, .2, .8) : 0, z = 30; if (i < 5) morph(g, STRIP[i], STRIP[(i + 1) % 5], k, 40, 86, z); else shape(g, STRIP[0], 40, 86, z);
    g.say(on(s, .2), 320, 36, 'The third way just **slides squares** between the top row and the first column.', {w: 590, size: 19.5, tone: 'bare'});
    dial(g, 330, 216, 56, 5, i + k, h => h === (k > .5 ? i + 1 : i) % 5, 15); g.say(on(s, 2), 510, 118, 'Two or three squares move, and the hour goes up by one.', {w: 220, tone: 'gold'});
    g.say(on(s, 7), 510, 222, 'It works on $83\\%$ of the shapes of size 54 and $99\\%$ at size 254.', {w: 220}); g.say(on(s, 12), 510, 330, 'The few shapes left over use the ticket rule.', {w: 220, tone: 'blue'});
  }],
  /* 16 */ [19, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 38, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'Lean 4, a program that checks proofs, confirms the circle rules for **every** size.', 'green', 1], [5, 'The paper is a preprint. Other mathematicians haven’t refereed it yet.', '', 0], [9, '**Still open:** one simple slide that works for every shape, with no leftovers.', 'gold', 0]].forEach(([a, t, tone, ok], i) => { const yy = 114 + i * 84; g.fade(on(s, a), () => { g.disc(66, yy, 23, ok ? C.mint : C.sand, ok ? C.teal : C.rust, 3); if (ok) g.tick(66, yy, 11); else g.text(66, yy, i === 1 ? '!' : '?', 27, C.brown, 'center', 700); }); g.say(on(s, a), 356, yy, t, {w: 480, size: 19.5, tone}); });
    g.say(on(s, 13), 320, 378, 'Ramanujan saw it in 1919. Now every shape knows **who comes next**.', {w: 540, size: 20, tone: 'green'});
  }]
]};
});
