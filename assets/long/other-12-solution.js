longFilms.add('other-12-solution', K => {
const {span, sum, C, go, mix, on, card, chip, spot, HUES} = K;
/* ---- numbers ---- */
const primes = n => { const out = []; for (let p = 2; p * p <= n; p++) while (n % p === 0) { out.push(p); n /= p; } if (n > 1) out.push(n); return out; }, rad = n => [...new Set(primes(n))].reduce((a, b) => a * b, 1), square = v => Number.isInteger(Math.sqrt(v));
const TRIPLES = [[1, 8], [32, 49], [10, 11]].map(([u, v]) => [u, v, u + v, rad(u) * rad(v) * rad(u + v)]);
// The list 1 + 24j with 677 numbers: five pairs of squares whose places add up to 676 + 1.
const S = 16250, POINTS = span(127).map(i => 127 - i).filter(x => square(S - x * x) && x * x > S / 2).map(x => [x, Math.sqrt(S - x * x)]), SUM = (S - 2) / 24, PLACES = POINTS.map(p => p.map(v => (v * v - 1) / 24));
const gcd = (z, w) => { while (w[0] || w[1]) { const n = w[0] ** 2 + w[1] ** 2, a = Math.round((z[0] * w[0] + z[1] * w[1]) / n), b = Math.round((z[1] * w[0] - z[0] * w[1]) / n); [z, w] = [w, [z[0] - a * w[0] + b * w[1], z[1] - a * w[1] - b * w[0]]]; } return z; };
const minor = (i, j) => { const [[x, y], [u, v]] = [POINTS[i], POINTS[j]]; return 2 * ((x * x - y * y) * u * v - x * y * (u * u - v * v)); }, shared = (i, j) => { const [a, b] = gcd(POINTS[i], POINTS[j]); return a * a + b * b; }, rest = (i, j) => minor(i, j) / 24 / shared(i, j) ** 2;
const PAIRS = [[0, 1, 2, 3], [0, 3, 1, 2], [0, 2, 1, 3]].map(([a, b, c, d]) => [rest(a, b) * rest(c, d), shared(a, b) * shared(c, d)]), CUT = Math.min(...PAIRS.map(p => p[1])), QUARTIC = PAIRS.map(([c, x]) => [c, x / CUT]);
// Which of the two factors of 13 = (3 + 2i)(3 − 2i) divides each point?
const SIDE = POINTS.map(([x, y]) => (3 * x + 2 * y) % 13 === 0 ? 0 : 1), roots = q => span(q).filter(x => x * x % q === 1), ROW = span(8).map(j => 1 + 24 * j);
/* ---- drawing ---- */
const G = [C.gold, C.brown], DRY = [C.paper, C.line], TEAL = [C.mint, C.teal], thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' '), o = [56, 372], u = 288 / Math.sqrt(S), P = ([x, y]) => [o[0] + x * u, o[1] - y * u], quarter = (g, k) => { g.arrow([o[0] - 8, o[1]], [o[0] + 318, o[1]], C.line, 3); g.arrow([o[0], o[1] + 8], [o[0], o[1] - 306], C.line, 3); g.grow(span(61).map(i => [o[0] + 288 * Math.cos(i / 60 * Math.PI / 2), o[1] - 288 * Math.sin(i / 60 * Math.PI / 2)]), k, C.teal, 4); };
const STEPS = ['many squares', 'five points on a circle', 'fourth powers, so abc bites', 'the step q is not huge', 'few squares'];
const five = (cx, cy, r) => span(5).map(i => spot(cx, cy, r, i, 5));
return {name: 'Squares in equal steps: the solution', poster: 96, logic: {TRIPLES, rad, S, POINTS, SUM, PLACES, minor, shared, rest, PAIRS, QUARTIC, SIDE, roots, ROW}, scenes: [
  /* 1 */ [19, 'The answer', (g, s) => {
    g.say(on(s, .2), 320, 36, 'Yes, one roof covers them all', {tone: 'big', size: 24, w: 560});
    g.say(on(s, 1.2), 320, 94, '$Q(N;q,a)\\ \\le\\ C\\,\\sqrt N$', {w: 380, size: 25, tone: 'green'});
    [[3, 116, 'abc', 'OpenAI, December 2026', C.sky, C.blue], [6, 320, 'abc  ⇒  Rudin', 'Alexey Kravatskiy, 2026', C.sand, C.rust]].forEach(([t, x, a, b, f, e], i) => g.fade(on(s, t), () => { const X = i ? 366 : 126, W = i ? 206 : 204; g.box(X - W / 2, 160, W, 92, f, e, 12, 2.4); g.text(X, 192, a, 25, C.ink); g.text(X, 228, b, 16, C.soft, 'center', 500); if (i) g.text(245, 206, '+', 28, C.soft); }));
    g.fade(on(s, 9), () => { g.arrow([476, 206], [510, 206], C.soft, 4); g.box(516, 160, 106, 92, ...TEAL, 12, 2.4); g.text(569, 207, 'Rudin', 24, C.deep); });
    g.say(on(s, 10), 320, 312, 'The proof has two parts. The first is a rule about primes. The second shows that this rule limits the squares.', {w: 580}); g.say(on(s, 15), 320, 384, 'This film is about the second part, step by step.', {w: 520, tone: 'gold'});
  }],
  /* 2 */ [23, 'The rule abc', (g, s) => {
    TRIPLES.forEach(([a, b, c, r], i) => { const t = [2, 9.6, 12.6][i], y = 96 + i * 62; g.fade(go(s, t, t + .5), () => { g.text(36, y, a + ' + ' + b + ' = ' + c, 24, C.ink, 'left'); }); g.fade(go(s, t + 1.6, t + 2.1), () => { g.box(214, y - 20, 148, 40, r < c ? C.sand : C.mint, r < c ? C.rust : C.teal, 8, 2); g.text(288, y, 'rad = ' + r, 20); }); });
    g.say(on(s, .3), 320, 36, 'Take two whole numbers with no common factor. Add them.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, '$1+8=9$. The primes in it: $8=2\\cdot2\\cdot2$ and $9=3\\cdot3$'], [5.4, 'The **radical** takes each prime only once: $2\\cdot3=6$.', {tone: 'gold'}], [9.5, 'Here the primes are $2$, $7$ and $3$. The radical is $42$.', {tone: 'blue'}]], {x: 504, top: 68, w: 252, gap: 12, bottom: 280});
    g.say(on(s, 15.4), 320, 318, 'Usually the radical is **bigger** than the sum. It is small only if primes repeat a lot.', {w: 580, tone: 'green'}); g.say(on(s, 19.4), 320, 392, 'abc says: a very small radical is extremely rare.', {w: 560, size: 19.5, tone: 'bare'});
  }],
  /* 3 */ [21, 'The rule abc', (g, s) => {
    g.say(on(s, .3), 320, 38, 'The exact rule, for $U+V=W$ without common factors', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 108, '$W\\ \\le\\ C_\\varepsilon\\,\\operatorname{rad}(UVW)^{\\,1+\\varepsilon}$', {w: 460, size: 26, tone: 'green'});
    g.say(on(s, 4.4), 160, 206, 'You may pick any $\\varepsilon>0$ (epsilon). Here $\\varepsilon=\\frac14$ is enough.', {w: 280, tone: 'blue'}); g.say(on(s, 7.6), 480, 206, '$C_\\varepsilon$ is one fixed number for that choice.', {w: 270});
    g.say(on(s, 11), 320, 296, 'Fourth powers are the key: $P^4$ is huge, but $\\operatorname{rad}(P^4)$ is at most $P$.', {w: 580, size: 19.5, tone: 'gold'}); g.say(on(s, 15.6), 320, 374, 'So an equation between big fourth powers would break the rule.', {w: 560, tone: 'red'});
  }],
  /* 4 */ [17, 'The rule abc', (g, s) => {
    STEPS.forEach((t, i) => g.fade(go(s, 1.2 + i * 1.8, 1.7 + i * 1.8), () => { const y = 92 + i * 56; g.box(70, y - 21, 300, 42, ...HUES[[1, 2, 3, 5, 0][i]], 10, 2.2); g.text(220, y, t, 19); if (i) g.arrow([220, y - 35], [220, y - 22], C.soft, 4); }));
    g.say(on(s, .3), 320, 38, 'The plan', {tone: 'big', size: 23, w: 400});
    g.stack(s, [[2.4, 'Suppose a list has far too many squares.', {tone: 'gold'}], [5.4, 'Then the squares themselves force an equation of fourth powers.', {tone: 'blue'}], [10, 'In the end there can’t be many squares at all.', {tone: 'green'}]], {x: 508, top: 82, w: 228, gap: 18});
  }],
  /* 5 */ [24, 'Step 1: a circle', (g, s) => {
    ROW.forEach((v, i) => g.fade(go(s, .6 + i * .12, 1 + i * .12), () => { card(g, 46 + i * 78, 168, 70, v, ...(square(v) ? G : DRY), C.ink, 23); g.text(46 + i * 78, 214, i, 16, C.soft); })); [[0, 7, C.rust, 108], [2, 5, C.blue, 60]].forEach(([a, b, c, h], q) => g.hop([46 + a * 78, 130], [46 + b * 78, 130], h * (q ? .5 : .5), go(s, 3 + q * 2, 4 + q * 2), c, 4));
    g.say(on(s, .3), 320, 36, 'Pair up squares. Places with the same sum give equal totals.', {w: 620, size: 19.5, tone: 'bare'});
    g.say(on(s, 5.4), 320, 262, '$1^2+13^2\\ =\\ 7^2+11^2\\ =\\ 170\\qquad$ places $\\ 0+7=2+5$', {w: 560, size: 20, tone: 'blue'});
    g.say(on(s, 10), 166, 346, 'With $m$ squares there are $\\frac{m(m-1)}{2}$ pairs. But there are fewer than $2N$ sums of places.', {w: 290}); g.say(on(s, 16), 484, 346, 'If $m>5\\sqrt N$, some sum gets **five** pairs or more.', {w: 270, size: 19, tone: 'gold'});
  }],
  /* 6 */ [22, 'Step 1: a circle', (g, s) => {
    quarter(g, go(s, .8, 2.6)); POINTS.forEach((p, i) => { const k = go(s, 4 + i * .7, 4.4 + i * .7); g.fade(k * .5, () => g.line([o, P(p)], C.line, 2)); g.fade(k, () => { g.disc(...P(p), 9, ...G, 2.6); g.text(P(p)[0] + 42, P(p)[1] + [-4, -4, 9, -13, -4][i], '(' + p.join(', ') + ')', 15.5, C.brown); }); });
    g.say(on(s, .3), 320, 36, 'Every pair is a point $(x,y)$ on one circle: $x^2+y^2=S$.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, 'A real example: the list $1+24j$ with $' + (SUM) + '$ numbers'], [4, 'Five pairs have places that add up to $' + SUM + '$. All of them make $S=' + thin(S).replace(' ', '\\,') + '$.', {tone: 'gold'}], [10.5, 'For instance $127^2+11^2$ and $125^2+25^2$ are equal.', {tone: 'blue'}], [15, 'Five points with whole numbers, close together on one circle', {tone: 'green'}]], {x: 526, top: 72, w: 210, gap: 12});
  }],
  /* 7 */ [23, 'Step 2: fourth powers', (g, s) => {
    const cx = 172, cy = 212, r = 122, A = [-62, 8, 74, 176].map(d => d * Math.PI / 180), Q = A.map(a => [cx + r * Math.cos(a), cy - r * Math.sin(a)]).reverse(), seg = (i, j, c, k) => g.grow([Q[i], Q[j]], k, c, 5); g.disc(cx, cy, r, null, C.line, 3);
    seg(0, 1, C.blue, go(s, 2, 2.6)); seg(2, 3, C.blue, go(s, 2.4, 3)); seg(0, 3, C.teal, go(s, 4, 4.6)); seg(1, 2, C.teal, go(s, 4.4, 5)); seg(0, 2, C.rust, go(s, 6, 6.8)); seg(1, 3, C.rust, go(s, 6.4, 7.2)); Q.forEach((p, i) => chip(g, ...p, 15, i + 1, ...G, C.ink));
    g.say(on(s, .3), 320, 36, 'An old rule links any four points on a circle.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Multiply opposite sides: blue times blue, and green times green.', {tone: 'blue'}], [6, 'Together they equal the product of the two **diagonals**.', {tone: 'gold'}], [10, 'The proof uses the same rule: $D_{12}D_{34}+D_{14}D_{23}=D_{13}D_{24}$', {tone: 'green', size: 18}], [15.5, 'Here $D_{ij}$ measures the turn from point $i$ to point $j$, in whole numbers.']], {x: 486, top: 70, w: 288, gap: 13});
    g.say(on(s, 8), 172, 380, 'Ptolemy’s theorem', {tone: 'bare', size: 18, w: 300});
  }],
  /* 8 */ [24, 'Step 2: fourth powers', (g, s) => {
    const T = QUARTIC, col = [C.blue, C.teal, C.rust]; g.say(on(s, .3), 320, 36, 'Now put in four of our real points.', {w: 600, size: 20.5, tone: 'bare'});
    g.say(on(s, 1.6), 320, 92, 'Two points $z_i$ and $z_j$ share a factor. Its **square** divides $D_{ij}$. What is left over is small.', {w: 590, tone: 'blue'});
    T.forEach(([c, p], i) => g.fade(on(s, 6 + i * 1.6), () => { const x = 112 + i * 208; g.box(x - 86, 146, 172, 92, C.paper, col[i], 10, 2.6); g.text(x, 174, thin(c), 20, C.soft); g.text(x, 212, '× ' + p + '²', 26, col[i], 'center', 700); if (i) g.text(x - 104, 192, i === 1 ? '+' : '=', 26, C.ink); }));
    g.say(on(s, 12), 320, 286, '$' + T.map(([c, p]) => thin(c).replace(/ /g, '\\,') + '\\cdot' + Math.round(Math.sqrt(p)) + '^4').join(' + ').replace(/ \+ (?=[^+]*$)/, ' = ') + '$', {w: 580, size: 22, tone: 'gold'}); g.say(on(s, 15), 320, 344, 'Even these squares are squares again: $25^4$ and $13^4$!', {w: 560, size: 19, tone: 'bare'});
    g.say(on(s, 18.6), 320, 394, 'In general: $\\ c_1P_1^4+c_2P_2^4=c_3P_3^4\\ $ with small $c$, at most $N^{20}$', {w: 590, size: 19, tone: 'green'});
  }],
  /* 9 */ [24, 'Step 3: use abc', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Let $M$ be the biggest of $P_1,P_2,P_3$. Compare the two sides of abc.', {w: 620, size: 19, tone: 'bare'});
    const a = go(s, 2, 4), b = go(s, 6, 8); g.box(200, 88, 380 * a, 44, ...G, 6, 2.4); g.box(200, 170, 285 * b, 44, C.sky, C.blue, 6, 2.4); g.fade(go(s, 9, 9.6), () => { g.box(200 + 285, 170, 71, 44, null, C.blue, 6, 2.4); g.text(520, 192, '+ ¼', 18, C.blue); }); g.fade(a, () => { g.text(188, 110, 'biggest term', 18, C.soft, 'right', 500); g.text(390, 110, 'about M⁴', 22); }); g.fade(b, () => { g.text(188, 192, 'radical', 18, C.soft, 'right', 500); g.text(342, 192, 'at most M · M · M', 20); }); span(5).forEach(i => g.fade(.5 * go(s, 4, 4.6), () => g.line([[200 + i * 95, 80], [200 + i * 95, 224]], C.soft, 1.5, [4, 6])));
    g.say(on(s, 9), 320, 266, 'With $\\varepsilon=1/4$ the rule allows $\\ (M^3)^{5/4}=M^{15/4}$. That is less than $M^4$.', {w: 590, tone: 'blue'});
    g.say(on(s, 13.4), 320, 338, 'The small numbers $c$ fill the difference: they only bring powers of $N$.', {w: 580}); g.say(on(s, 17.6), 320, 402, 'So $M$ can’t be huge. It is at most a fixed power of $N$.', {w: 560, size: 19.5, tone: 'gold'});
  }],
  /* 10 */ [29, 'Step 3: use abc', (g, s) => {
    const F = [[98, [0]], [288, [1, 3]]]; F.forEach(([x, set], q) => g.fade(go(s, 6 + q * 3.4, 6.6 + q * 3.4), () => { const at = five(x, 168, 62); let k = 0; span(5).forEach(i => span(5).forEach(j => { if (i < j && set.includes(i) !== set.includes(j)) { g.grow([at[i], at[j]], go(s, 7 + q * 3.4 + k * .2, 7.4 + q * 3.4 + k * .2), C.rust, 3.5); k++; } })); at.forEach((p, i) => g.disc(...p, 13, ...(set.includes(i) ? G : [C.sky, C.blue]), 2.6)); g.text(x, 256, (q ? '2 | 3' : '1 | 4') + ': ' + k + ' pairs split', 18, C.brown); }));
    g.say(on(s, .3), 320, 36, 'One question is left: can the circle itself be huge?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Take a prime in $S$, like $13=(3+2i)(3-2i)$. Every point holds one of its two halves.', {size: 18}], [6, 'So each prime **splits** our five points into two groups.', {tone: 'gold', size: 18}], [13, 'The points are far apart. So $S$ needs many primes that split $2\\,|\\,3$.', {tone: 'blue', size: 18}]], {x: 508, top: 68, w: 248, gap: 12});
    g.say(on(s, 17.6), 192, 316, 'But those are the primes inside $P_1$, $P_2$ and $P_3$, and abc keeps them small.', {w: 336, tone: 'green', size: 18}); g.say(on(s, 21.5), 320, 398, 'So $S$ is at most a power of $N$. And $q<S$, so $q\\le N^B$.', {w: 600, size: 19, tone: 'gold'});
  }],
  /* 11 */ [23.5, 'Step 4: count', (g, s) => {
    const L = [40, 600], y = 122, R = roots(24), pos = v => 40 + v * 560 / 72; g.line([[L[0], y], [L[1], y]], C.line, 4); span(73).forEach(v => g.line([[pos(v), y - 4], [pos(v), y + 4]], C.line, 1.6)); [0, 24, 48, 72].forEach(v => g.fade(go(s, 1, 1.5), () => g.line([[pos(v), y - 26], [pos(v), y + 26]], C.teal, 3))); span(72).forEach(v => { if (R.includes(v % 24)) g.fade(go(s, 2.4 + v * .03, 2.8 + v * .03), () => g.disc(pos(v), y, 6.5, ...G, 1.8)); }); [0, 1, 2].forEach(i => g.fade(go(s, 1.4, 1.9), () => g.text(pos(12 + i * 24), y - 36, 'q', 19, C.deep)));
    g.say(on(s, .3), 320, 36, 'Now count the roots $x$ whose squares are in the list.', {w: 610, size: 20.5, tone: 'bare'});
    g.say(on(s, 2.4), 168, 206, 'In each block of length $q$ only a few places fit. For $q=24$: ' + R.length + ' places.', {w: 290, tone: 'gold'}); g.say(on(s, 7), 482, 206, 'All roots lie in a stretch of length at most $\\sqrt{qN}$.', {w: 270, tone: 'blue'});
    g.say(on(s, 11), 320, 298, '$m\\ \\le\\ c\\cdot2^{\\,\\omega(q)}\\left(1+\\sqrt{\\dfrac Nq}\\,\\right)$', {w: 420, size: 23, tone: 'green'}); g.say(on(s, 14.6), 320, 384, '$m$ is the number of squares and $\\omega(q)$ (omega) the number of different primes in $q$. Each prime can double the places.', {w: 600, size: 18});
  }],
  /* 12 */ [24.5, 'Step 4: count', (g, s) => {
    g.say(on(s, .3), 320, 36, 'Different primes make $q$ big very quickly.', {w: 600, size: 20.5, tone: 'bare'});
    [[2, 2], [6, 4], [30, 8], [210, 16], [2310, 32], [30030, 64]].forEach(([q, w], i) => g.fade(go(s, 1.4 + i * .5, 1.8 + i * .5), () => { const x = 60 + i * 104; g.box(x - 46, 72, 92, 76, C.paper, C.line, 8, 2); g.text(x, 94, 'q = ' + thin(q), 15.5, C.soft); g.text(x, 126, w, 25, C.deep, 'center', 700); })); g.text(320, 168, 'the number 2 to the power ω(q)', 17, C.soft, 'center', 500);
    g.say(on(s, 5.6), 166, 246, '**Small step,** $q\\le N$: the doubling costs less than a constant times $\\sqrt q$.', {w: 288, tone: 'blue'}); g.say(on(s, 10.6), 478, 246, '**Big step,** $N<q\\le N^B$: it costs less than any tiny power of $q$, so less than $\\sqrt N$.', {w: 300, tone: 'gold'});
    g.say(on(s, 16), 320, 336, 'Both times: $\\ m\\le C\\sqrt N$', {w: 400, size: 23, tone: 'green'}); g.say(on(s, 18.6), 320, 396, 'And the $C$ never depends on $a$ or $q$. That is Rudin’s conjecture.', {w: 580, size: 19, tone: 'bare'});
  }],
  /* 13 */ [24, 'What is certain', (g, s) => {
    g.say(on(s, .3), 320, 36, 'All of this rests on abc. Is abc proved?', {w: 600, size: 20.5, tone: 'bare'});
    [[1.4, '1985', 'David Masser and Joseph Oesterlé find the rule.', ''], [5, '2012', 'Shinichi Mochizuki claims a proof. Most experts don’t accept it.', 'red'], [10, '2026', 'OpenAI posts a new proof, written by an AI, with a version for the proof checker Lean.', 'blue'], [15.4, '2026', 'Andrew Sutherland runs the check again: the usual abc passes.', 'green']].forEach(([t, y, w, tone], i) => { const Y = 96 + i * 80; g.fade(on(s, t), () => { if (i) g.line([[60, Y - 58], [60, Y - 22]], C.line, 4); g.disc(60, Y, 21, i > 1 ? C.gold : C.paper, i > 1 ? C.brown : C.teal, 2.6); g.text(60, Y, y, 15.5); }); g.say(on(s, t), 356, Y, w, {w: 520, size: 18.5, tone}); }); g.say(on(s, 19.6), 320, 404, 'So today the answer rests on proofs checked by computer.', {w: 580, size: 19, tone: 'gold'});
  }],
  /* 14 */ [25, 'What is certain', (g, s) => {
    g.say(on(s, .2), 320, 34, 'What is certain, and what isn’t', {tone: 'big', size: 23, w: 560});
    [[1.2, 'If abc is true, then Rudin’s conjecture is true. Kravatskiy checked this step in Lean, with help from an AI.', 'green', ''], [7, 'In December 2026 both proofs were joined in Lean. Then nothing is left to assume.', 'green', ''], [12, 'Both papers are preprints. The abc proof has not yet been confirmed by experts who read it.', '', '!'], [17.4, 'Still open: is $1,25,49,\\dots$ the record holder for every length above 52?', 'gold', '?']].forEach(([a, t, tone, m], i) => { const y = 96 + i * 82; g.fade(on(s, a), () => { g.disc(48, y, 21, m ? C.sand : C.mint, m ? C.rust : C.teal, 3); if (m) g.text(48, y, m, 25, C.brown, 'center', 700); else g.tick(48, y, 10); }); g.say(on(s, a), 352, y, t, {w: 540, size: 18.5, tone}); });
    g.say(on(s, 21.6), 320, 406, 'A rule about primes tells us how squares are spread out.', {w: 580, size: 19, tone: 'bare'});
  }]
]};
});
