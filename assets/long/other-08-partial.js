longFilms.add('other-08-partial', K => {
const {span, mod, C, go, mix, on, card} = K;
/* ---- runners against one who stands still ---- */
const TURN = 2 * Math.PI, gap = x => { const f = mod(x, 1); return Math.min(f, 1 - f); }, near = (v, t) => Math.min(...v.map(w => gap(w * t))), gcd = (a, b) => b ? gcd(b, a % b) : a;
const LIMIT = 12 ** 3, FORCED = [12, 5, 7, 11], DIGITS = [[14, 291, 149], [15, 352, 181]], SMALL = [[1, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 2]].map(v => [v, [1, 2].map(a => Math.round(5 * near(v, a / 5)))]);
// All lists of three remainders modulo 5·m, none divisible by 5: 'time' if some time a/(5m) works, 'shared' if two of them share a factor with m.
const sort = (p, m) => { const N = p * m, fit = span(N).map(r => span(N).map(a => 4 * Math.min(r * a % N, N - r * a % N) >= N)), out = []; for (let a = 1; a <= N / 2; a++) if (a % p) for (let b = a; b <= N / 2; b++) if (b % p) for (let c = b; c <= N / 2; c++) if (c % p) out.push(span(N).some(t => fit[a][t] && fit[b][t] && fit[c][t]) ? 'time' : [[a, b], [a, c], [b, c]].some(([x, y]) => gcd(gcd(x, y), m) > 1) ? 'shared' : 'bad'); return out; };
const ALL = sort(5, 8), TIME = ALL.filter(x => x === 'time').length, SHARED = ALL.filter(x => x === 'shared').length, EXAMPLE = [1, 3, 4], WHEN = span(40).find(a => near(EXAMPLE, a / 40) >= 1 / 4), PAIR = [8, 16, 1], T0 = 1 / 24;
const PRIMES = span(134).map(i => i + 30).filter(n => span(n).slice(2).every(d => n % d) && n !== 41), EIGHT = {limit: 7 * (6 * Math.log10(28) - Math.log10(7)), start: Math.log10(840), all: PRIMES.reduce((a, p) => a + Math.log10(p), Math.log10(840))};
const HISTORY = [['4', '1972', 'Betke, Wills'], ['5', '1984', 'Cusick, Pomerance'], ['6', '2001', 'Bohman, Holzman, Kleitman'], ['7', '2008', 'Barajas, Serra'], ['8, 9, 10', '2025', 'Rosenfeld, Trakulthongchai'], ['11, 12, 13', '2026', 'Sungkawichai, Trakulthongchai'], ['14, 15', '2026', 'Allikvere']];
/* ---- drawing ---- */
const INK = [C.blue, C.rust, C.plum, C.teal], at = (cx, cy, r, u) => [cx + r * Math.sin(TURN * u), cy - r * Math.cos(TURN * u)], arc = (g, cx, cy, r, u, w, colour, z) => g.arc(cx, cy, r, TURN * (u - w) - Math.PI / 2, TURN * (u + w) - Math.PI / 2, colour, z);
const race = (g, v, t, d, {cx = 205, cy = 226, r = 122, z = 24, size = 14, still = 1, tint = 1} = {}) => { g.disc(cx, cy, r, null, C.faint, z); g.fade(tint, () => arc(g, cx, cy, r, 0, d, near(v, t) >= d - 1e-6 ? '#bfe0d2' : '#f6dccb', z)); g.disc(cx, cy, r + z / 2, null, C.line, 2); g.disc(cx, cy, r - z / 2, null, C.line, 2); if (still) g.disc(cx, cy - r, size + 1, C.deep, '#fff', 2.5); span(v.length).reverse().forEach(i => { const p = at(cx, cy, r, v[i] * t); g.disc(...p, size, INK[i % 4], '#fff', 2.5); g.text(...p, v[i], size + 1.5, '#fff', 'center', 700); }); };
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'The lonely runner: what is known', poster: 207, logic: {near, LIMIT, FORCED, DIGITS, SMALL, ALL, TIME, SHARED, EXAMPLE, WHEN, PAIR, T0, PRIMES, EIGHT, HISTORY}, scenes: [
  /* 1 */ [23, 'What is known', (g, s) => {
    HISTORY.forEach(([k, y, who], i) => g.fade(go(s, 1.6 + i * .9, 2.1 + i * .9), () => { const Y = 92 + i * 42, late = i > 3; g.box(30, Y - 17, 104, 34, late ? C.mint : C.sand, late ? C.teal : C.rust, 5, 2); g.text(82, Y, k, 18, C.ink); g.text(166, Y, y, 17, C.blue); g.text(196, Y, who, 16.5, C.ink, 'left'); })); g.fade(go(s, 1.2, 1.7), () => g.text(82, 62, 'runners', 17, C.soft));
    g.say(on(s, .3), 320, 32, 'How many runners can be handled today?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'For a long time only small groups were known: 7 runners by 2008.', {tone: 'gold'}], [6, 'Then a new method solved many cases in two years.', {tone: 'green'}], [12, 'Up to 15 runners are covered by papers. The newest ones are preprints.', {tone: 'blue'}], [17.5, 'Here is that method.']], {x: 540, top: 66, w: 190, gap: 12});
  }],
  /* 2 */ [22, 'What is known', (g, s) => {
    const t = mix(0, .3, go(s, 5, 10)); race(g, [1, 2, 3], t, 1 / 4); g.text(205, 226, 'time ' + t.toFixed(2), 20, C.soft);
    g.say(on(s, .3), 320, 36, 'First step: let one runner stand still.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Only differences of speeds matter. So subtract one runner’s speed from all.', {tone: 'blue'}], [7, 'Now $n$ runners move. We want a time $t$ with\n$\\lVert tv_i\\rVert\\ge 1/(n+1)$ for all of them.', {tone: 'green'}], [13.5, 'It is enough to look at **whole numbers** $v_1,\\dots,v_n$ without a common factor.', {tone: 'gold'}]], {x: 512, top: 74, w: 242, gap: 14});
  }],
  /* 3 */ [21, 'Step 1: a trap', (g, s) => {
    const k = go(s, 9.5, 10.2); g.box(62, 96, 286, 58, C.blush, C.red, 10, 2.5); g.text(205, 126, 'P = v₁ · v₂ · … · vₙ', 24, C.ink); g.fade(go(s, 6, 6.6), () => { g.arrow([118, 214], [118, 164], C.blue, 5); g.text(118, 236, 'too small', 20, C.blue); }); g.fade(k, () => { g.arrow([292, 214], [292, 164], C.rust, 5); g.text(292, 236, 'too large', 20, C.rust); }); g.fade(go(s, 14, 14.6), () => { g.cross(205, 300, 22); g.text(205, 346, 'impossible', 21, C.red); });
    g.say(on(s, .3), 320, 36, 'Suppose a list of speeds has **no** lonely time.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Multiply all its speeds. Call the product $P$.', {tone: 'blue'}], [6, 'Fact 1: $P$ can’t be very large.', {tone: 'blue'}], [9.5, 'Fact 2: many prime numbers **must** divide $P$. So $P$ is large.', {tone: 'gold'}], [14, 'If both facts clash, no such list exists!', {tone: 'green'}]], {x: 516, top: 84, w: 230, gap: 14});
  }],
  /* 4 */ [24, 'Step 1: a trap', (g, s) => {
    const draw = (x, v, a, b, z) => { g.box(x, 96, z, z, C.paper, C.line, 3, 2); g.box(x + z / 3, 96 + z / 3, z / 3, z / 3, C.mint, C.teal, 2, 2); const k = go(s, a, b), n = 600, m = Math.floor(n * k); let last = null; span(m + 1).forEach(i => { const t = i / n, X = x + mod(v[0] * t, 1) * z, Y = 96 + z - mod(v[1] * t, 1) * z; if (last && Math.hypot(X - last[0], Y - last[1]) < z / 3) g.line([last, [X, Y]], C.rust, 2.2); last = [X, Y]; }); g.text(x + z / 2, 96 + z + 24, 'speeds ' + v.join(' and '), 18, C.ink); }; draw(34, [1, 2], 1.6, 5, 164); if (s > 6) draw(222, [7, 9], 6.5, 13, 164);
    g.say(on(s, .3), 320, 36, 'Why can’t the speeds be large?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Two runners give one moving point: right for the first, up for the second.', {tone: 'blue'}], [6.5, 'With large speeds the path runs nearly everywhere. So it hits the green zone.', {tone: 'green'}], [15, 'So a list without a lonely time has a small product.', {tone: 'gold'}]], {x: 522, top: 74, w: 226, gap: 14});
    g.say(on(s, 17.5), 210, 358, 'A clear limit comes from Malikiosis, Santos and Schymura. For $n=3$ it says $P\\lt 1728$.', {w: 356, tone: 'blue'});
  }],
  /* 5 */ [23, 'Step 2: forced factors', (g, s) => {
    [2, 3, 4].forEach((d, i) => { const x = 82 + i * 124, a = 5 + i * 3; g.fade(go(s, a, a + .5), () => { g.disc(x, 166, 48, null, C.faint, 14); arc(g, x, 166, 48, 0, 1 / 4, '#f6dccb', 14); span(d).forEach(q => g.disc(...at(x, 166, 48, q / d), 9, q ? C.teal : C.red, '#fff', 2)); g.text(x, 166, 't = 1/' + d, 18, C.ink); g.text(x, 246, d + ' divides P', 17.5, C.deep); }); }); g.fade(go(s, 14.5, 15), () => { g.box(110, 284, 192, 50, C.gold, C.brown, 8, 2.5); g.text(206, 310, '12 divides P', 23, C.ink); });
    g.say(on(s, .3), 320, 36, 'Now fact 2, for 3 moving runners. Try simple times.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'We need a gap of $1/4$. Look at time $t=1/2$ first.', {tone: 'blue'}], [5.5, 'If no speed is even, all runners stand at $1/2$. That is a lonely time! So some speed **is** even.', {tone: 'green'}], [11, 'In the same way $1/3$ and $1/4$ force the factors $3$ and $4$.', {tone: 'gold'}], [17, 'Together $P$ is a multiple of $12$.']], {x: 520, top: 74, w: 226, gap: 13});
  }],
  /* 6 */ [24, 'Step 2: forced factors', (g, s) => {
    g.fade(go(s, 5.5, 6), () => { g.text(92, 88, 'remainders', 17, C.soft); g.text(228, 88, 't = 1/5', 18, C.blue); g.text(326, 88, 't = 2/5', 18, C.blue); }); SMALL.forEach(([v, r], i) => g.fade(go(s, 6 + i * .9, 6.5 + i * .9), () => { const y = 128 + i * 54; v.forEach((w, j) => card(g, 50 + j * 42, y, 38, w, w === 1 ? C.sky : C.sand, w === 1 ? C.blue : C.rust, C.ink)); r.forEach((q, a) => g.fade(go(s, 8 + i * .9, 8.5 + i * .9), () => { g.text(216 + a * 98, y, q + '/5', 19, q === 2 ? C.deep : C.red); q === 2 ? g.tick(250 + a * 98, y, 9) : g.cross(250 + a * 98, y, 7); })); }));
    g.say(on(s, .3), 320, 36, 'Must the prime 5 divide $P$ as well?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Suppose it doesn’t. At times $1/5$ and $2/5$ only the remainder of a speed matters.', {tone: 'blue'}], [6, 'The table shows the smallest gap. We need $1/4$, so $2/5$ is fine.', {tone: 'green'}], [13, 'Two kinds of lists pass. The two in the middle need a closer look.', {tone: 'red'}]], {x: 522, top: 76, w: 224, gap: 14});
    g.say(on(s, 17.5), 206, 356, 'Remainder 4 counts as 1, and 3 as 2: just the other direction.', {w: 340, size: 17.5});
  }],
  /* 7 */ [24, 'Step 2: forced factors', (g, s) => {
    const cols = 34, z = 10.2, n = Math.floor(ALL.length * go(s, 5, 14)); span(n).forEach(i => g.box(32 + (i % cols) * z, 88 + Math.floor(i / cols) * z, z - 1.6, z - 1.6, ALL[i] === 'time' ? C.teal : C.gold, null, 1.5)); g.fade(go(s, 14, 14.6), () => { g.box(40, 346, 16, 16, C.teal, null, 2); g.text(66, 355, TIME + ' lists: a time works', 17.5, C.ink, 'left'); g.box(40, 374, 16, 16, C.gold, C.brown, 2, 1.5); g.text(66, 383, SHARED + ' lists: two speeds share a factor', 17.5, C.ink, 'left'); });
    g.say(on(s, .3), 320, 36, 'Look closer: use the times $1/40, 2/40, 3/40, \\dots$', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Now remainders modulo $40$ matter. That gives ' + ALL.length + ' kinds of lists.', {tone: 'blue'}], [5.5, 'Test them all. One small square stands for one kind.'], [10, 'Example: speeds $1,3,4$ have a good time at $t=' + WHEN + '/40$.', {tone: 'green'}], [15, 'Only the golden ones have no such time. They need a trick.', {tone: 'gold'}]], {x: 522, top: 74, w: 226, gap: 13});
  }],
  /* 8 */ [25, 'Step 2: forced factors', (g, s) => {
    const k = go(s, 11, 13.5); race(g, PAIR, T0 + k / 2, 1 / 4); g.text(205, 214, k === 0 ? 't = 1/24' : k === 1 ? 't = 13/24' : '+ half a minute', 20, C.ink); g.text(205, 242, near(PAIR, T0 + k / 2) >= 1 / 4 - 1e-9 ? 'all clear' : 'runner 1 is too close', 17, near(PAIR, T0 + k / 2) >= 1 / 4 - 1e-9 ? C.deep : C.red); if (k === 0) g.halo(on(s, 6.5), ...at(205, 226, 122, T0), 24, s);
    g.say(on(s, .3), 320, 36, 'The trick: wait a little longer. Example: $8, 16$ and $1$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Two speeds, $8$ and $16$, are even. For just two we already know a good time.', {tone: 'blue'}], [6.5, 'But there runner 1 is too close.', {tone: 'red'}], [10.5, 'Wait half a minute more. Even runners make whole laps. Runner 1 jumps by **half a lap**.', {tone: 'gold'}], [16.5, 'It can’t be too close both times. So every golden list is solved.', {tone: 'green'}]], {x: 520, top: 72, w: 228, gap: 12});
  }],
  /* 9 */ [25, 'Step 3: spring the trap', (g, s) => {
    const X = v => 36 + Math.log10(v) * 92; let p = 1; FORCED.forEach((f, i) => { const a = p; p *= f; g.fade(go(s, 2 + i * 1.8, 2.5 + i * 1.8), () => { g.box(X(a), 130, X(a * f) - X(a), 56, i ? C.mint : C.gold, i ? C.teal : C.brown, 4, 2.5); g.text((X(a) + X(a * f)) / 2, 158, f, 21, C.ink); }); }); g.fade(go(s, 10, 10.6), () => { g.line([[X(LIMIT), 100], [X(LIMIT), 220]], C.red, 4); g.text(X(LIMIT), 240, 'limit: below ' + thin(LIMIT), 18, C.red); }); g.fade(go(s, 13, 13.6), () => { g.text(206, 288, '12 · 5 · 7 · 11 = ' + thin(4620), 23, C.deep); g.text(206, 324, '4 620 > 1 728', 23, C.red); });
    g.say(on(s, .3), 320, 36, 'The same test works for the primes 7 and 11.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'So a list without a lonely time has a product divisible by $12$, $5$, $7$ and $11$.', {tone: 'blue'}], [10, 'But it must stay below the limit.', {tone: 'red'}], [14, 'Impossible! With 3 moving runners there is **always** a lonely time.', {tone: 'green'}], [19, 'That settles four runners in all.', {tone: 'gold'}]], {x: 522, top: 74, w: 224, gap: 13});
  }],
  /* 10 */ [23, 'Step 3: spring the trap', (g, s) => {
    const X = v => 34 + v * 6; let p = EIGHT.start; g.fade(go(s, 2, 2.5), () => { g.box(X(0), 126, X(p) - X(0), 56, C.gold, C.brown, 2, 2); g.text(X(0) + 2, 112, '840', 17, C.brown, 'left'); }); PRIMES.forEach((q, i) => { const a = p; p += Math.log10(q); g.fade(go(s, 5 + i * .25, 5.3 + i * .25), () => g.box(X(a), 126, X(p) - X(a), 56, i % 2 ? C.mint : '#c9e4d9', C.teal, 1, 1.2)); }); g.fade(go(s, 5, 5.5), () => g.text(210, 112, '27 primes from 31 to 163', 17.5, C.deep)); g.fade(go(s, 12.5, 13), () => { g.line([[X(EIGHT.limit), 98], [X(EIGHT.limit), 214]], C.red, 4); g.text(X(EIGHT.limit) + 8, 234, 'limit', 18, C.red, 'right'); g.text(206, 280, 'forced: 56 digits', 21, C.deep); g.text(206, 314, 'limit: 55 digits', 21, C.red); });
    g.say(on(s, .3), 320, 36, 'In 2025 this trap caught the case of eight runners.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Seven moving runners. Simple times force the factor $840$.', {tone: 'gold'}], [5.5, '**Matthieu Rosenfeld** tested $27$ primes by computer. All of them must divide $P$.', {tone: 'green'}], [13, 'That is just over the limit. It works!', {tone: 'blue'}], [17, 'Others improved it for 9 to 13 runners.']], {x: 522, top: 78, w: 226, gap: 14});
  }],
  /* 11 */ [23, 'Step 4: up to 15 runners', (g, s) => {
    DIGITS.forEach(([k, a, b], i) => { const y = 116 + i * 118; g.fade(go(s, 1.6 + i, 2.1 + i), () => { g.text(34, y - 26, k + ' runners', 19, C.blue, 'left'); g.box(34, y - 8, a * .86, 30, C.blush, C.red, 4, 2); g.text(42 + a * .86, y + 8, a, 18, C.ink, 'left'); }); g.fade(go(s, 9.5 + i, 10 + i), () => { g.box(34, y + 28, b * .86, 30, C.mint, C.teal, 4, 2); g.text(42 + b * .86, y + 44, b, 18, C.ink, 'left'); }); }); g.fade(go(s, 2.6, 3), () => g.text(200, 332, 'number of digits of the limit', 17, C.soft));
    g.say(on(s, .3), 320, 36, 'For larger groups the limit explodes.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'To beat it you need many primes, also large ones.', {tone: 'red'}], [5.5, 'Doubling a prime made the search about **64 times** longer.', {tone: 'red'}], [9.5, '**Jaan Allikvere** found a much lower limit. The old proof used one estimate. The new one uses a chain of them.', {tone: 'green'}]], {x: 518, top: 76, w: 232, gap: 14});
    g.say(on(s, 17), 200, 380, 'A lower limit means fewer primes.', {w: 330, tone: 'gold'});
  }],
  /* 12 */ [24, 'Step 4: up to 15 runners', (g, s) => {
    [[14, 61, 'primes up to 547'], [15, 71, 'primes up to 569']].forEach(([k, n, t], q) => g.fade(go(s, 1.6 + q * 2.4, 2.1 + q * 2.4), () => { const x = 36 + q * 184; g.text(x + 78, 82, k + ' runners', 19, C.blue); span(n).forEach(i => g.disc(x + 8 + (i % 9) * 18, 108 + Math.floor(i / 9) * 18, 6.5, C.teal, C.deep, 1.2)); g.text(x + 78, 266, n + ' ' + t, 16.5, C.ink); })); g.fade(go(s, 11, 11.6), () => { g.box(30, 294, 352, 84, C.blush, C.red, 8, 2.5); g.text(206, 318, '1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13', 17, C.ink); g.text(206, 352, '1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 24', 17, C.ink); });
    g.say(on(s, .3), 320, 36, 'Each dot is a prime that must divide the product.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'For each prime a computer sorts out all lists of remainders.', {tone: 'blue'}], [6.5, 'With 14 runners, $61$ primes are enough to pass the limit.', {tone: 'green'}], [11, 'Two lists resist the usual tests, for every prime. They are the ones on the edge.', {tone: 'red'}], [17, 'Extra steps with sevenths, thirds and fifths finish such cases.', {tone: 'gold'}]], {x: 524, top: 74, w: 222, gap: 13});
  }],
  /* 13 */ [24, 'What is still open', (g, s) => {
    [['up to 13', 'solved in papers', C.mint, C.teal], ['14 and 15', 'preprint, 2026', C.mint, C.teal], ['16 and 17', 'reported, not confirmed', C.gold, C.brown], ['18 and more', 'open', C.blush, C.red]].forEach(([k, t, a, b], i) => g.fade(go(s, 1.6 + i * 2.2, 2.2 + i * 2.2), () => { const y = 100 + i * 56; g.box(32, y - 22, 124, 44, a, b, 7, 2.5); g.text(94, y, k, 18.5, C.ink); g.text(172, y, t, 18, C.ink, 'left'); }));
    g.say(on(s, .3), 320, 36, 'Where do we stand?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'The proofs for 14 and 15 runners need large computer searches.', {tone: 'blue'}], [6, 'Reports for 16 and 17 are new. They still need checking.', {tone: 'gold'}], [10, 'Each new number needs a longer search.', {tone: 'red'}]], {x: 522, top: 64, w: 226, gap: 10});
    g.say(on(s, 14), 320, 376, 'Another way, in two preprints from December 2026: for large $n$ it is always true when all speeds are whole numbers up to a bit more than $2n$.', {w: 590, tone: 'green'});
  }],
  /* 14 */ [19, 'What is still open', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The idea and the gap', {tone: 'big', size: 23, w: 500});
    K.list(g, s, [[['a limit for the', 'product of speeds'], true], [['primes that must', 'divide the product'], true], [['one argument for', 'every number k'], false]], {x: 56, y: 112, gap: 98, from: 1.2, each: 3, size: 20});
    g.say(on(s, 1.6), 480, 112, 'It holds for every number of runners.', {w: 270, tone: 'blue'}); g.say(on(s, 4.6), 480, 210, 'A computer must check each prime, for each group size.', {w: 270, tone: 'green'}); g.say(on(s, 7.6), 480, 308, 'Nobody knows one. So the conjecture is open.', {w: 270, tone: 'red'});
    g.say(on(s, 11.5), 320, 388, 'Will every runner be lonely one day? Nobody knows for sure.', {w: 580, tone: 'gold'});
  }]
]};
});
