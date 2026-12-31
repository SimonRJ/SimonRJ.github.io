longFilms.add('other-18-partial', K => {
const {span, sum, go, mix, spot, HUES, C, on, dice, mod} = K;
const title = (g, s, w) => g.say(on(s, .2), 320, 28, w, {tone: 'big', size: 21, w: 610}), lap = (s, a, d) => s < a ? 0 : (s - a) / d % 1, ball = (g, p, r = 9, h = HUES[1]) => g.disc(p[0], p[1], r, ...h, 2.6), run = (g, a, b, k, r, h) => ball(g, [mix(a[0], b[0], k), mix(a[1], b[1], k)], r, h), bob = (s, d = 3) => .5 - .5 * Math.cos(s * 2 * Math.PI / d);
const pick1 = (L, s, d = 1.6) => L[Math.floor(s / d) % L.length], trail = (P, k) => { const n = P.length - 1, i = Math.min(n - 1, Math.floor(k * n)), t = k * n - i; return [mix(P[i][0], P[i + 1][0], t), mix(P[i][1], P[i + 1][1], t)]; };
// A colouring is a list: 1 red, 0 blue (2 gold). All good colourings, one number after the other. r colours, k terms; the first number has colour 0, the others follow by swapping colours.
const fits = (q, v, k) => { const m = q.length; for (let d = 1; m - (k - 1) * d >= 0; d++) { let i = 1; while (i < k && q[m - i * d] === v) i++; if (i === k) return false; } return true; };
const river = (r, k, keep = 0) => { const n = [], last = [], q = [], down = () => { for (let v = 0; v < (q.length ? r : 1); v++) if (fits(q, v, k)) { q.push(v); n[q.length] = (n[q.length] || 0) + r; if (q.length === keep) last.push([...q]); down(); q.pop(); } }; down(); return [n.slice(1), last]; };
const [R3, G8] = river(2, 3, 8), [R4, HALF34] = river(2, 4, 34), G34 = [...HALF34, ...HALF34.map(c => c.map(v => 1 - v))], [R33, HALF26] = river(3, 3, 26), G26 = HALF26[0];
const TREE = (() => { const out = [], walk = (q, up) => { [0, 1].forEach(v => { if (!q.length && v) return; const ok = fits(q, v, 3), id = out.length; out.push({d: q.length, v, up, ok}); if (ok) walk([...q, v], id); }); }; walk([], -1); return out; })();
const squares = p => new Set(span(p - 1).map(i => (i + 1) ** 2 % p)), byP = (p, n) => { const Q = squares(p); return span(n).map(i => i % p ? Q.has(i % p) ? 1 : 0 : i / p % 2); };
const bits = t => [...t].map(Number), W34 = byP(11, 34), W177 = bits('101110100011110111101111000101110000100001001011101000111101111011110001011100001000010000111010001111011110111100010111000010000100101110100011110111101111000101110000100001001');
const TURN = '100001101111101000010001100000100100010111000101101011001100101001011100010111011011111001110111101000001001111000111100100000101111011100111110110111010001110100101001100110101101000111010001001000001100010000101111101100001'.length, P226 = bits('0100001101111101000010001100000100100010111000101101011001100101001011100010111011011111001110111101000001001111000111100100000101111011100111110110111010001110100101001100110101101000111010001001000001100010000101111101100001'), W1131 = span(1131).map(i => i % 226 ? P226[i % 226] : i ? 1 : 0), W3703 = byP(617, 3703);
const KNOWN = [[3, 9, 'easy by hand'], [4, 35, 'Chvátal, 1970'], [5, 178, 'Stevens, Shantaram, 1978'], [6, 1132, 'Kouril, Paul, 2008']], WHEELS = [[4, 11, 34], [5, 44, 177], [6, 226, 1131], [7, 617, 3703]], DIGITS = [9, 35, 178, 1132, 3704].map(n => (2n ** BigInt(n)).toString().length), LOW = span(5).map(i => (i + 3) * 2 ** (i + 2)), thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ',');
const ink = v => [C.blue, C.red, C.gold][v], dots = (g, c, x, y, z, r, k = () => 1, size = 0) => c.forEach((v, i) => { const a = k(i); if (a > 0) g.fade(a, () => { g.disc(x + i * z, y, r, ink(v), '#fff', r > 6 ? 2 : .6); if (size) g.text(x + i * z, y + 1, i + 1, size, '#fff'); }); });
// Number i sits at the angle i mod p; every turn of the wheel is one ring further out.
const wheelAt = (cx, cy, r0, dr, p) => i => spot(cx, cy, r0 + dr * Math.floor(i / p), i % p, p), wound = (g, c, p, cx, cy, r0, dr, r, upto) => { const at = wheelAt(cx, cy, r0, dr, p); for (let i = 0; i < Math.min(c.length, upto); i++) { const [x, y] = at(i); g.disc(x, y, r, ink(c[i]), null); } };
return {name: 'Five exact numbers: the partial solution', poster: 214, logic: {R3, R4, R33, G8, G34, G26, TREE: TREE.map(t => [t.d, t.v, t.up, t.ok]), W34, W177, W1131, W3703, KNOWN, WHEELS, DIGITS, LOW, TURN}, scenes: [
  /* 1 */ [23, 'What is settled', (g, s) => {
    const X = n => 70 + Math.log(n / 5) / Math.log(4000 / 5) * 520; [...KNOWN, [7, 3704, '']].forEach(([k, n, who], i) => { const y = 80 + i * 45, last = i === 4, a = go(s, .8 + i * 1.6, 2.6 + i * 1.6), x = mix(66, X(n), a); g.text(36, y, 'k = ' + k, 18, C.soft); g.box(66, y - 13, x - 66, 26, ...(last ? [C.paper, C.line] : HUES[2]), 6, 2); if (!last) { g.fade(go(s, 2.6 + i * 1.6, 3 + i * 1.6), () => { g.box(x, y - 19, 9, 38, C.red, C.red, 2, 1); g.text(x + 24, y - 7, thin(n), 19, C.red, 'left', 700); if (i < 3) g.text(x + 24, y + 12, who, 16, C.soft, 'left'); }); const t = Math.min(1, lap(s, 0, 2.4) * 1.3); if (a === 1) ball(g, [mix(74, x - 10, t), y], 8, HUES[1]); } else g.fade(on(s, 10), () => g.text(x + 16, y, '?', 28, C.red, 'left', 700)); }); if (s > 9) g.halo(1, X(KNOWN[Math.floor(s / 2) % 4][1]) + 4, 80 + 45 * (Math.floor(s / 2) % 4), 17, s);
    g.say(on(s, .2), 320, 34, 'Where nobody can escape any more', {w: 600, tone: 'big', size: 21});
    g.say(on(s, 2.6), 320, 322, 'Colour $1,2,3,\\dots$ red or blue. Avoid $k$ numbers of one colour with equal steps.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 10), 320, 392, 'The red walls are **exact**: $9$, $35$, $178$ and $1132$. For $k=7$ no one knows the wall.', {w: 600, tone: 'green', size: 18.5});
  }],
  /* 2 */ [24, 'How to prove a wall', (g, s) => {
    const c = [1, 1, 0, 0, 1, 1, 0, 0], x = 82, z = 56, y = 150, T = span(8).flatMap(a => [1, 2, 3].map(d => [a, a + d, a + 2 * d])).filter(t => t[2] < 8), i = Math.floor(s / 1.1) % 12, t = T[i], u = s % 1.1 / 1.1; dots(g, c, x, y, z, 22, j => go(s, .3 + j * .15, .7 + j * .15), 21); t.slice(1).forEach((q, j) => g.hop([x + t[j] * z, y - 25], [x + q * z, y - 25], 12 + 9 * (t[1] - t[0]), go(u, j * .3, j * .3 + .3), C.brown, 4)); t.forEach(j => g.halo(1, x + j * z, y, 23, s)); const w = s > 9; if (w) { g.box(x + 7.5 * z, 96, 10, 150, C.red, C.red, 3, 1); g.disc(x + 8.6 * z, y, 22, C.paper, C.line, 3); g.text(x + 8.6 * z, y + 1, 9, 21, C.soft); } g.text(120, 226, 'group ' + (i + 1) + ' of 12', 18, C.soft); g.tick(210, 224, 9);
    g.say(on(s, .2), 320, 34, 'An exact number always needs two proofs.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2.4), 206, 280, '**First:** one colouring that works. It shows that $8$ numbers can escape.', {w: 340, tone: 'blue', size: 17.5});
    g.say(on(s, 9.4), 320, 340, '**Second:** no colouring at all works for $9$. That is the hard part.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 15), 320, 394, 'The first proof is a single list. The second must rule out every list there is.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 3 */ [27, 'How to prove a wall', (g, s) => {
    const L = span(9).map(d => TREE.map((t, i) => [t, i]).filter(([t]) => t.d === d)), pos = {}; L.forEach((row, d) => row.forEach(([t, i], j) => { pos[i] = [24 + d * 62, 158 + (j - (row.length - 1) / 2) * Math.min(24, 206 / row.length)]; })); const reach = (s - 1) / 1.7; TREE.forEach((t, i) => { if (t.up < 0) return; const k = Math.max(0, Math.min(1, reach - t.d + 1)); if (k > 0) g.grow([pos[t.up], pos[i]], k, t.ok ? C.line : '#ecc9c0', t.ok ? 2.4 : 1.6); }); TREE.forEach((t, i) => { if (reach < t.d) return; const [x, y] = pos[i]; if (t.ok) g.disc(x, y, 6.4, ink(1 - t.v), '#fff', 1.4); else g.cross(x, y, 3.6, C.red, 2.2); }); span(9).forEach(d => { if (reach >= d) { const n = L[d].filter(([t]) => t.ok).length; g.text(24 + d * 62, 278, n, 19, n ? C.deep : C.red, 'center', 700); g.text(24 + d * 62, 298, d + 1, 15, C.soft); } }); { const d = reach < 9 ? Math.max(0, Math.min(8, Math.floor(reach))) : Math.floor(s / .9) % 9; g.glow(1, 24 + d * 62 - 15, 50, 30, 242, s); }
    g.say(on(s, .2), 320, 30, 'Try everything, but cleverly: one number after the other', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 334, 'Start with a red $1$. Each cross is a dead end.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 16), 320, 390, '$1,2,3,5,7,10,8,3$ survive, and at $9$ **none** does. A blue start is just the mirror image. So $W(2,3)=9$.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 4 */ [25, 'How to prove a wall', (g, s) => {
    const x = 40, z = 16.2, y = 176, top = 1950, n = Math.min(35, (s - 1) * 3.4), H = i => (R4[i] || 0) / top * 105; const up = span(35).filter(i => i <= n).map(i => [x + i * z, y - H(i)]), lo = span(35).filter(i => i <= n).map(i => [x + i * z, y + H(i)]); if (up.length > 1) g.area([...up, ...lo.reverse()], C.sky, C.blue, 3); span(35).filter(i => i <= n && i % 5 === 4).forEach(i => g.text(x + i * z, 304, i + 1, 16, C.soft)); if (n >= 34) { g.box(x + 34 * z, 74, 9, 204, C.red, C.red, 2, 1); } span(9).forEach(j => { const u = (s * .09 + j / 9) % 1, i = u * 33; if (i < n - 1) { const h = mix(H(Math.floor(i)), H(Math.floor(i) + 1), i % 1) * .72; g.disc(x + i * z, y + h * Math.sin(j * 2.4), 4, C.blue); } }); { const i = n < 34 ? Math.max(0, Math.floor(n)) : pick1([17, 23, 26, 33], s, 1.8); g.line([[x + i * z, y - H(i) - 4], [x + i * z, y + H(i) + 4]], C.rust, 3); g.halo(1, x + i * z, y, 9, s); g.text(Math.min(560, Math.max(60, x + i * z)), 62, thin(R4[i] || 0), 20, C.rust, 'center', 700); }
    g.say(on(s, .2), 320, 30, 'Now four terms: a river of good colourings', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 2), 320, 332, 'The width is the number of good colourings. At most $1948$ …', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 13), 320, 390, '… and at $35$ it runs dry. So $W(2,4)=35$. **Vašek Chvátal** published it in 1970.', {w: 610, tone: 'green', size: 18});
  }],
  /* 5 */ [24, 'The best escapes', (g, s) => {
    const x = 60, z = 15.4, y = 66, h = 7.8, k = i => go(s, .4 + i * .07, 1 + i * .07); G34.forEach((c, i) => { const a = k(i); c.forEach((v, j) => { g.box(x + j * z, y + i * h, z * a, h - .8, ink(v), null, 0); }); }); const i = Math.floor(s / 1.2) % 28; g.glow(1, x - 3, y + i * h - 3, 34 * z + 6, h + 5, s); ball(g, [40, y + i * h + 4], 7, HUES[4]);
    g.say(on(s, .2), 320, 34, 'All $28$ good colourings of the numbers $1$ to $34$', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 316, 'One row is one colouring. Not one of them can be made longer.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 9), 320, 370, 'They look alike. Do you see that the pattern comes back after $11$ steps?', {w: 600, tone: 'gold', size: 18});
  }],
  /* 6 */ [25, 'The best escapes', (g, s) => {
    const n = Math.min(34, s < 13 ? (s - 1) * 3.2 : 34), at = wheelAt(196, 190, 62, 25, 11); span(3).forEach(r => g.disc(196, 190, 62 + 25 * r, null, C.faint, 1.6)); span(11).forEach(i => { const a = spot(196, 190, 48, i, 11), b = spot(196, 190, 124, i, 11); g.line([a, b], C.faint, 1.4); }); W34.forEach((v, i) => { if (i > n) return; const p = at(i); g.disc(...p, 11, ink(v), '#fff', 2); g.text(p[0], p[1] + 1, i + 1, 13, '#fff'); }); if (n < 34) { const p = at(Math.max(0, Math.floor(n))); g.halo(1, ...p, 13, s); } else { const j = Math.floor(s / .9) % 11, a = spot(196, 190, 48, j, 11), b = spot(196, 190, 134, j, 11); g.line([a, b], C.rust, 5); span(3).forEach(r => g.halo(1, ...at(j + 11 * r), 13, s)); }
    g.say(on(s, .2), 320, 30, 'Wind it round a wheel with $11$ places.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 1.8), 512, 122, '$34=3\\cdot11+1$: three turns and one more number.', {w: 230, size: 17.5, tone: 'blue'});
    g.say(on(s, 12.6), 512, 249, 'On each spoke the colour stays the same. Only the first spoke may change.', {w: 230, size: 17.5, tone: 'gold'});
    g.say(on(s, 17), 320, 380, 'So you only have to colour one small wheel. The numbers from the wheel make a long escape.', {w: 600, tone: 'green', size: 18});
  }],
  /* 7 */ [25, 'The best escapes', (g, s) => {
    const n = Math.floor(go(s, .8, 9) * 177), P = wheelAt(320, 184, 60, 18, 44); wound(g, W177, 44, 320, 184, 60, 18, 5.2, n); if (s > 9) { const j = 1 + Math.floor(s / .5) % 43, a = spot(320, 184, 50, j, 44), b = spot(320, 184, 124, j, 44); g.line([a, b], C.rust, 4); g.halo(1, ...spot(320, 184, 114, j, 44), 8, s); } else if (n) g.halo(1, ...P(n - 1), 8, s); g.text(320, 184, thin(n), 26, C.ink, 'center', 700);
    g.say(on(s, .2), 320, 30, 'Five terms: a wheel with $44$ places, four turns', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 104, 120, '$4\\cdot44+1=177$ numbers escape.', {w: 180, tone: 'blue', size: 17.5});
    g.say(on(s, 10), 536, 130, 'At $178$ a computer finds no way out.', {w: 180, tone: 'red', size: 17.5});
    g.say(on(s, 15), 320, 356, '$W(2,5)=178$: **Stevens** and **Shantaram**, 1978.', {w: 600, tone: 'green', size: 18});
    g.say(on(s, 19), 320, 402, 'This colouring was found again for this film, and tested step by step.', {w: 600, tone: 'gold', size: 17});
  }],
  /* 8 */ [25, 'The best escapes', (g, s) => {
    const n = Math.floor(go(s, .6, 10) * 1131); wound(g, W1131, 226, 320, 192, 78, 11, 1.9, n); { const j = s > 10 ? Math.floor(s * 9) % 226 : n % 226, a = spot(320, 192, 70, j, 226), b = spot(320, 192, 142, j, 226); g.line([a, b], C.rust, 3); g.halo(1, ...b, 6, s); } g.text(320, 192, thin(n), 30, C.ink, 'center', 700);
    g.say(on(s, .2), 320, 30, 'Six terms: a wheel with $226$ places, five turns', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 94, 120, '$5\\cdot226+1$ $=1131$ numbers escape.', {w: 166, tone: 'blue', size: 17.5});
    g.say(on(s, 10.6), 546, 130, 'It is the longest escape there is.', {w: 166, tone: 'gold', size: 17.5});
    g.say(on(s, 15), 320, 390, 'But is it really? For that you must show that $1132$ is too many. For **every** colouring!', {w: 600, tone: 'green', size: 18});
  }],
  /* 9 */ [25, 'The big search', (g, s) => {
    const X = i => 44 + i % 25 * 18, Y = i => 72 + Math.floor(i / 25) * 22, day = Math.min(253, Math.floor(go(s, 1, 19) * 253)), r = dice(3), ph = span(200).map(() => r()); ph.forEach((p, i) => { const lit = (s * .8 + p * 5) % 1; g.box(X(i), Y(i), 13, 16, lit < .5 ? C.gold : C.mint, C.teal, 3, 1.2); }); g.box(514, 70, 100, 100, C.paper, C.teal, 10, 3); g.box(514, 70, 100, 26, C.teal, C.teal, 8, 1); g.text(564, 84, 'day', 17, '#fff'); g.text(564, 134, day, 36, C.ink, 'center', 700); const c = pick1(span(200), s, .4) * 37 % 200; g.halo(1, X(c) + 6, Y(c) + 8, 13, s); g.line([[44, 268], [596, 268]], C.line, 9); g.line([[44, 268], [mix(44, 596, day / 253), 268]], C.teal, 9); ball(g, [mix(44, 596, day / 253), 268], 9);
    g.say(on(s, .2), 320, 34, '$W(2,6)=1132$, by **Michal Kouril** and **Jerome Paul**', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 305, 'More than $200$ processors shared the work, for about $253$ days.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 352, '$2^{1132}$ has $341$ digits. So they had to cut off most of the tree early.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 18.6), 320, 398, 'Published in 2008. It is the last exact value for two colours.', {w: 600, tone: 'green', size: 17.5});
  }],
  /* 10 */ [24, 'Three colours', (g, s) => {
    const x = 52, z = 21.5, y = 118, top = Math.max(...R33), n = Math.min(27, (s - 1) * 2.8); R33.forEach((v, i) => { if (i > n) return; const h = Math.max(2, v / top * 82); g.box(x + i * z - 8, y + 48 - h * .98, 16, h, ...HUES[2], 2, 1.6); }); if (n >= 26) g.box(x + 26 * z - 9, 82, 8, 180, C.red, C.red, 2, 1); dots(g, G26, x, 214, z, 9.4, i => i <= n ? 1 : 0, 11); if (n >= 26) { const T = span(26).flatMap(a => span(12).map(d => [a, a + d + 1, a + 2 * d + 2])).filter(t => t[2] < 26), t = pick1(T, s * 1.01, .35); t.slice(1).forEach((q, j) => g.hop([x + t[j] * z, 226], [x + q * z, 226], -10 - 1.4 * (t[1] - t[0]), 1, C.brown, 3)); t.forEach(j => g.halo(1, x + j * z, 214, 10, s)); } else g.halo(1, x + Math.max(0, Math.floor(n)) * z, 214, 10, s);
    g.say(on(s, .2), 320, 34, 'With a third colour the river is wider.', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 166, 84, 'It grows to $95\\,520$ good colourings …', {w: 236, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 310, '… but at $26$ only $48$ are left. If you ignore which colour is which, just $8$.', {w: 600, tone: 'gold', size: 17.5});
    g.say(on(s, 15.6), 320, 372, 'At $27$ there is none. $W(3,3)=27$, also from Chvátal in 1970.', {w: 600, tone: 'green', size: 18.5});
  }],
  /* 11 */ [24, 'What is left', (g, s) => {
    const n = Math.floor(go(s, .6, 10) * 3703); { const c = W3703; for (let r = 0; r < 6; r++) { for (let i = 0; i < 617; i += 1) { const m = r * 617 + i; if (m >= n) break; const a = (i - .5) / 617 * 2 * Math.PI - Math.PI / 2; const R = 60 + r * 11; const p = [320 + R * Math.cos(a), 186 + R * Math.sin(a)], q = [320 + (R + 9) * Math.cos(a), 186 + (R + 9) * Math.sin(a)]; g.line([p, q], ink(c[m]), 1); } } } { const j = s > 10 ? Math.floor(s * 24) % 617 : n % 617, a = spot(320, 186, 54, j, 617), b = spot(320, 186, 134, j, 617); g.line([a, b], C.ink, 2.4); g.halo(1, ...b, 7, s); } g.text(320, 186, thin(n), 28, C.ink, 'center', 700);
    g.say(on(s, .2), 320, 30, 'Seven terms: $617$ places, six turns', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 88, 110, '$6\\cdot617+1$ $=3703$ numbers escape.', {w: 156, tone: 'blue', size: 17.5});
    g.say(on(s, 9.6), 552, 120, 'So $W(2,7)$ is at least $3704$.', {w: 156, tone: 'green', size: 17.5});
    g.say(on(s, 14.6), 320, 384, 'Is $3704$ the wall? The wheels of $11$, $44$ and $226$ were the best. For $617$ nobody can say so. **Open.**', {w: 600, tone: 'red', size: 18.5});
  }],
  /* 12 */ [24, 'What is left', (g, s) => {
    const NAMES = [3, 4, 5, 6, 7]; DIGITS.forEach((d, i) => { const y = 76 + i * 42, w = d / 1116 * 420, k = go(s, .8 + i * 1.4, 2 + i * 1.4); g.text(50, y, 'k = ' + NAMES[i], 18, C.soft); g.box(92, y - 14, Math.max(3, w * k), 28, ...(i === 4 ? HUES[4] : HUES[2]), 3, 2); g.fade(k, () => g.text(100 + Math.max(3, w * k), y, thin(d) + ' digits', 18, i === 4 ? C.red : C.blue, 'left', 700)); if (w > 30) { const t = lap(s, i * .3, 5); g.disc(92 + 8 + (w * k - 16) * t, y, 5, C.gold, C.brown, 2); } }); { const i = Math.floor(s / 1.8) % 5; g.glow(1, 28, 76 + i * 42 - 18, 584, 36, s); }
    g.say(on(s, .2), 320, 30, 'How many colourings must be ruled out at the wall?', {w: 600, tone: 'bare', size: 20.5});
    g.say(on(s, 3), 320, 316, 'You see how many **digits** that number has. One more digit means ten times as many.', {w: 600, tone: 'blue', size: 17.5});
    g.say(on(s, 11), 320, 384, 'From $341$ digits to $1116$! Cutting off branches is not enough for that. And a wheel only helps with the first proof.', {w: 600, tone: 'gold', size: 17.5});
  }],
  /* 13 */ [24, 'What is left', (g, s) => {
    const X = k => 96 + (k - 3) * 118, Y = v => 300 - Math.log2(v) * 17; [64, 1024].forEach(v => { g.line([[60, Y(v)], [600, Y(v)]], C.faint, 1.6); g.text(34, Y(v), thin(v), 15, C.soft); }); const k = go(s, 5, 9); g.grow(LOW.slice(1).map((v, i) => [X(i + 4), Y(v)]), k, C.gold, 5); KNOWN.forEach(([q, n], i) => { const a = go(s, .8 + i * .8, 1.6 + i * .8); g.fade(a, () => { g.disc(X(q), Y(n), 9, C.teal, '#fff', 2); g.text(X(q) - 14, Y(n) - 16, thin(n), 18, C.deep, 'center', 700); }); g.text(X(q), 316, 'k = ' + q, 17, C.soft); }); g.text(X(7), 316, 'k = 7', 17, C.soft); if (s > 4) { const y = Y(3704); g.fade(on(s, 4), () => g.arrow([X(7), y], [X(7), 46], C.red, 5)); g.disc(X(7), y, 7, C.paper, C.red, 3); ball(g, [X(7), mix(y, 56, lap(s, 0, 1.6))], 6, HUES[4]); } if (s > 9) { const i = 1 + Math.floor(s / 1.2) % 3; g.span(1, [X(i + 3) + 14, Y(LOW[i])], [X(i + 3) + 14, Y(KNOWN[i][1])]); g.halo(1, X(i + 3), Y(KNOWN[i][1]), 12, s); }
    g.say(on(s, .2), 300, 30, 'And a rule for every $k$ and every number of colours?', {w: 520, tone: 'bare', size: 20.5});
    g.say(on(s, 5), 430, 250, 'gold: $k\\,2^{k-1}$, near the best proved lower limit for large $k$ (2026 preprint)', {w: 240, tone: 'gold', size: 17});
    g.say(on(s, 11), 320, 354, 'From above, only gigantic towers of powers are proved.', {w: 600, tone: 'red', size: 17.5});
    g.say(on(s, 15.6), 320, 398, 'Between the two lies a huge gap. No formula is known. **Open.**', {w: 600, tone: 'blue', size: 17.5});
  }],
  /* 14 */ [21, 'What is left', (g, s) => {
    const L = [[4, 11, 34, W34, 24, 13, 4.4], [5, 44, 177, W177, 22, 9.4, 2.3], [6, 226, 1131, W1131, 26, 7.4, .9]]; L.forEach(([k, p, n, c, r0, dr, r], i) => { const x = 78 + i * 122; wound(g, c, p, x, 142, r0, dr, r, 9999); g.text(x, 142, thin(n + 1), i === 2 ? 17 : 18, C.ink, 'center', 700); g.text(x, 218, k + ' terms', 17, C.soft); }); g.text(444, 142, 27, 34, C.deep, 'center', 700); G26.forEach((v, i) => g.disc(...spot(444, 142, 48, i, 27), 4.6, ink(v))); g.text(444, 218, '3 colours', 17, C.soft); g.text(566, 142, '?', 48, C.red, 'center', 700); g.disc(566, 142, 54, null, C.red, 3); g.text(566, 218, '7 terms', 17, C.soft); { const i = Math.floor(s / 1.5) % 5, x = 78 + i * 122; g.halo(1, x, 142, 58, s, i === 4 ? C.red : C.rust); ball(g, spot(x, 142, 60, s, 1.5), 6, HUES[4]); }
    g.say(on(s, .2), 320, 34, 'Where it stands', {w: 560, tone: 'big', size: 21});
    g.say(on(s, 2.4), 206, 276, '**Solved:** $9$, $35$, $178$, $1132$, and $27$ with three colours', {w: 380, tone: 'green', size: 18});
    g.say(on(s, 7), 512, 276, '**Open:** seven terms or more', {w: 210, size: 18, tone: 'red'});
    g.say(on(s, 11.4), 320, 360, 'A wall is only certain when both proofs are there: a list that escapes, and a search that rules out all the others.', {w: 600, tone: 'gold', size: 18.5});
  }],
]};
});
