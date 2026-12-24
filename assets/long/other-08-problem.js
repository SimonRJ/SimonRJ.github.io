longFilms.add('other-08-problem', K => {
const {span, mod, C, go, mix, on, years, HUES} = K;
/* ---- runners ---- */
const TURN = 2 * Math.PI, gap = x => { const f = mod(x, 1); return Math.min(f, 1 - f); }, near = (v, i, t) => Math.min(...v.filter((_, j) => j !== i).map(w => gap((v[i] - w) * t)));
const THREE = [1, 2, 4], ALONE = [[2, 1 / 6], [1, 1 / 3], [0, 1 / 2]], FOUR = [0, 1, 2, 3], TEN = [1, 2, 3, 5, 7, 8, 11, 12, 14, 17], TENMOMENT = [4, .11], REL = [1, 3, 4, 7];
// The free times of runner i: stretches of [0, 1] in which everybody else is at least d away.
const free = (v, i, d, n = 2400) => { const out = []; span(n + 1).forEach(a => { const ok = near(v, i, a / n) >= d - 1e-9; if (ok) { const l = out[out.length - 1]; if (l && l[1] === a - 1) l[1] = a; else out.push([a, a]); } }); return out.map(([a, b]) => [a / n, b / n]); };
const FREE3 = THREE.map((_, i) => free(THREE, i, 1 / 3)), BUSY = REL.map(v => { const w = 1 / (5 * v); return span(v + 1).map(a => [Math.max(0, a / v - w), Math.min(1, a / v + w)]); }), LEFT = [.2, .4, .6, .8];
const peak = v => { let top = 0; const T = new Set(); v.forEach((a, i) => v.slice(i).forEach(b => [a + b, b - a].forEach(d => { for (let q = 1; q < d; q++) T.add(q / d); }))); T.forEach(t => { top = Math.max(top, Math.min(...v.map(w => gap(w * t)))); }); return top; };
const BEST = [[1, 2, 3], [1, 2, 4], [1, 2, 5], [2, 3, 5], [1, 4, 6], [1, 3, 9]].map(v => [v, peak(v)]), TIGHT = [[1, 2, 3, 4], [1, 3, 4, 7], [1, 2, 3, 4, 5], [1, 3, 4, 5, 9]], WIDTH = [4, 8, 12, 15].map(k => [k, Math.ceil((k - 1) * ((k - 2) * Math.log10(k * (k - 1) / 2) - Math.log10(k - 1)))]);
/* ---- drawing ---- */
const INK = [C.blue, C.rust, C.plum, C.teal, '#7a8a2a'], at = (cx, cy, r, u) => [cx + r * Math.sin(TURN * u), cy - r * Math.cos(TURN * u)], arc = (g, cx, cy, r, u, w, colour, z) => g.arc(cx, cy, r, TURN * (u - w) - Math.PI / 2, TURN * (u + w) - Math.PI / 2, colour, z);
const track = (g, cx, cy, r, z = 26) => { g.disc(cx, cy, r, null, C.faint, z); g.disc(cx, cy, r + z / 2, null, C.line, 2); g.disc(cx, cy, r - z / 2, null, C.line, 2); g.line([[cx, cy - r - z / 2], [cx, cy - r + z / 2]], C.ink, 3); };
const race = (g, v, t, {cx = 205, cy = 234, r = 126, who = -1, d = 0, show = 1, size = 15, name = i => v[i], z = 26, ink = INK} = {}) => { track(g, cx, cy, r, z); if (who >= 0) { const ok = near(v, who, t) >= d - 1e-6; g.fade(show, () => arc(g, cx, cy, r, v[who] * t, d, ok ? '#bfe0d2' : '#f6dccb', z - 2)); } span(v.length).reverse().forEach(i => { const p = at(cx, cy, r, v[i] * t); g.disc(...p, i === who ? size + 4 : size, ink[i % ink.length], '#fff', 2.5); if (size > 11) g.text(...p, name(i), 17, '#fff', 'center', 700); }); };
const strip = (g, x, y, w, h, parts, fill, edge, k = 1) => { g.box(x, y, w, h, C.paper, C.line, 4, 1.5); parts.forEach(([a, b]) => { if (a < k) { const e = Math.min(b, k); e - a < .004 ? g.line([[x + a * w, y], [x + a * w, y + h]], edge, 3.5) : g.box(x + a * w, y + 1, (e - a) * w, h - 2, fill, edge, 2, 1.2); } }); };
return {name: 'The lonely runner: the problem', poster: 41, logic: {gap, near, THREE, ALONE, FOUR, TEN, TENMOMENT, REL, FREE3, BUSY, LEFT, BEST, TIGHT, WIDTH}, scenes: [
  /* 1 */ [20, 'The race', (g, s) => {
    race(g, THREE, Math.max(0, s - 2) / 60);
    g.text(205, 226, Math.floor(Math.max(0, s - 2)) + ' s', 36); g.text(205, 256, 'after the start', 17, C.soft);
    g.say(on(s, .3), 320, 36, 'Three runners start together on a round track.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'They run 1, 2 and 4 laps in a minute.', {tone: 'blue'}], [6, 'Each keeps the same speed forever. And they never stop.'], [11, 'Soon they are spread out. Then they meet again, in new ways.', {tone: 'gold'}], [15.5, 'Is there a moment when you run all **alone**?', {tone: 'green'}]], {x: 516, top: 76, w: 230, gap: 14});
  }],
  /* 2 */ [24, 'Being lonely', (g, s) => {
    const t = mix(.085, 1 / 6, go(s, 9, 14)); race(g, THREE, t, {who: 2, d: 1 / 3, show: go(s, 1.5, 2.2)}); const m = near(THREE, 2, t); g.text(205, 222, 'nearest runner', 17, C.soft); g.text(205, 254, m.toFixed(2) + ' laps', 27, m >= 1 / 3 - 1e-6 ? C.deep : C.red);
    g.say(on(s, .3), 320, 36, 'When is a runner **lonely**?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'With 3 runners: when all others are at least $1/3$ of a lap away, in front and behind.', {tone: 'blue'}], [7, 'At first runner 4 has company inside the coloured zone.', {tone: 'red'}], [14.5, 'After 10 seconds the zone is empty. Runner 4 is lonely!', {tone: 'green'}]], {x: 516, top: 78, w: 232, gap: 15});
  }],
  /* 3 */ [24, 'Being lonely', (g, s) => {
    const k = go(s, 1.6, 9), X = 88, W = 292, now = s < 9.2 ? k : s < 14 ? 1 / 6 : s < 17 ? 1 / 3 : 1 / 2; g.fade(go(s, .8, 1.3), () => THREE.forEach((v, i) => { const y = 296 + i * 38; g.disc(54, y + 11, 14, INK[i], '#fff', 2); g.text(54, y + 11, v, 17, '#fff', 'center', 700); strip(g, X, y, W, 22, FREE3[i], '#bfe0d2', C.teal, k); })); g.fade(go(s, 1.4, 1.8), () => { g.line([[X + W * now, 288], [X + W * now, 400]], C.ink, 2.5); g.text(X, 412, '0 s', 16.5, C.soft); g.text(X + W, 412, '60 s', 16.5, C.soft); });
    race(g, THREE, now, {cx: 210, cy: 170, r: 82, size: 13, z: 22, who: s < 9.2 ? -1 : s < 14 ? 2 : s < 17 ? 1 : 0, d: 1 / 3});
    g.say(on(s, .3), 320, 32, 'Follow all three for one minute.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[2, 'Green shows **when** each runner is lonely.', {tone: 'green'}], [9.5, 'Runner 4 is lonely after 10 seconds, runner 2 after 20, runner 1 after 30.', {tone: 'blue'}], [17, 'Everybody gets a lonely moment. But not at the same time.', {tone: 'gold'}]], {x: 518, top: 72, w: 228, gap: 14});
  }],
  /* 4 */ [23, 'Being lonely', (g, s) => {
    const t = mix(0, 1 / 4, go(s, 5, 9)); race(g, FOUR, t, {who: 0, d: 1 / 4, show: go(s, 3.4, 4)}); g.text(205, 236, 'time ' + t.toFixed(2), 21, C.soft);
    g.say(on(s, .3), 320, 36, 'Why just one third, for three runners?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'With $k$ runners the zone is $1/k$ of a lap. Here $k=4$, with speeds $0,1,2,3$.', {tone: 'blue'}], [9.5, 'At time $1/4$ they stand evenly around the track. Runner 0 is just lonely.', {tone: 'green'}], [15.5, 'For these speeds more than $1/4$ never happens. So $1/k$ is the most one can ask for.', {tone: 'gold'}]], {x: 516, top: 74, w: 234, gap: 14});
  }],
  /* 5 */ [21, 'Being lonely', (g, s) => {
    const [who, T] = TENMOMENT, t = mix(0, T, go(s, 1.6, 10)); race(g, TEN, t, {who, d: 1 / 10, show: go(s, 1, 1.5), size: 11, ink: TEN.map((_, i) => i === who ? C.rust : C.soft)}); g.text(205, 224, 'time ' + t.toFixed(2), 21, C.soft); if (s > 10) g.text(205, 254, 'lonely!', 23, C.deep);
    g.say(on(s, .3), 320, 36, 'Now a crowd: ten runners with ten speeds.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The zone is now $1/10$ of a lap on each side of the orange runner.', {tone: 'blue'}], [6, 'Others keep running through it.', {tone: 'red'}], [10.5, 'And still a free moment comes, at time $0.11$.', {tone: 'green'}], [15, 'Does it **always** come, for all speeds?', {tone: 'gold'}]], {x: 516, top: 82, w: 230, gap: 14});
  }],
  /* 6 */ [22, 'Where it comes from', (g, s) => {
    const X = v => 44 + v * 104, y = 148; g.line([[36, y], [388, y]], C.ink, 2.5); span(4).forEach(i => { g.line([[X(i), y - 8], [X(i), y + 8]], C.ink, 2.5); g.text(X(i), y + 28, i, 19, C.ink); }); g.fade(go(s, 2, 2.6), () => { g.disc(X(2.7), y, 9, C.rust, '#fff', 2); g.text(X(2.7), y - 48, '2.7', 19, C.rust); g.line([[X(2.7), y - 20], [X(3), y - 20]], C.teal, 5); g.text(X(3) + 14, y - 22, '0.3', 18, C.deep, 'left'); });
    g.fade(go(s, 9, 9.6), () => { track(g, 210, 312, 74, 20); arc(g, 210, 312, 74, .85, .15, C.gold, 18); g.disc(...at(210, 312, 74, .7), 12, C.rust, '#fff', 2); g.text(210, 306, '2.7 laps', 18, C.rust); g.text(210, 328, 'gap 0.3', 18, C.deep); });
    g.say(on(s, .3), 320, 36, 'We need a sign for “distance around the track”.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[2, '$\\lVert x\\rVert$ is the distance from $x$ to the **nearest whole number**.', {tone: 'blue', size: 19}], [6, 'Example: $\\lVert 2.7\\rVert=0.3$, because $3$ is nearest.', {tone: 'green'}], [9.5, 'After $2.7$ laps you are $0.3$ of a lap away from the start.', {tone: 'gold'}], [14.5, 'Speed $v$ and time $t$ give $tv$ laps. So the gap to the start is $\\lVert tv\\rVert$.', {tone: 'blue'}]], {x: 520, top: 72, w: 226, gap: 12});
  }],
  /* 7 */ [23, 'Where it comes from', (g, s) => {
    years(g, on(s, .2), ['1967', '1973', '1998'], s < 7.5 ? 0 : s < 13 ? 1 : 2); if (s < 7.5) g.fade(1 - go(s, 7, 7.5), () => { [1, 2, 4].forEach((v, i) => { const y = 112 + i * 76, t = 1 / 6 + .02 * Math.sin(s); g.line([[50, y], [370, y]], C.line, 3); span(3).forEach(q => { const w = q * 160; g.line([[50 + w, y - 9], [50 + w, y + 9]], C.ink, 2.5); }); g.disc(50 + mod(v * t, 2) * 160, y, 10, INK[i], '#fff', 2); g.text(50 + mod(v * t, 2) * 160, y - 26, v + 't', 18, INK[i]); }); }); else if (s < 13) g.fade(go(s, 7.5, 8), () => { span(4).forEach(i => span(3).forEach(j => g.box(86 + i * 76, 96 + j * 76, 42, 42, C.sky, C.blue, 3, 2))); g.arrow([56, 326], [56 + 300 * go(s, 8, 10), 326 - 206 * go(s, 8, 10)], C.rust, 4); }); else g.fade(go(s, 13, 13.5), () => race(g, THREE, (s - 13) / 40, {cx: 205, cy: 212, r: 104}));
    g.say(on(s, .3), 320, 36, 'The question was found more than once.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '1967: **Jörg Wills** asks how far several multiples $tv_i$ can stay from whole numbers together.', {tone: 'blue'}], [7.5, '1973: **Thomas Cusick** asks when a ray must hit one of many boxes.', {tone: 'gold'}], [13, '1998: a paper by Bienia and four co-authors tells it as a race. The name “lonely runner” stays.', {tone: 'green'}]], {x: 510, top: 70, w: 246, gap: 13, bottom: 374});
  }],
  /* 8 */ [24, 'Where it comes from', (g, s) => {
    const u = 104, x0 = 48, y0 = 392, P = (a, b) => [x0 + a * u, y0 - b * u], k = go(s, 5, 13), t = 1.5 * k; span(4).forEach(i => { if (i < 4) g.line([P(i, 0), P(i, 3)], C.faint, 2); g.line([P(0, i), P(3, i)], C.faint, 2); }); g.fade(go(s, 1.6, 2.4), () => span(3).forEach(i => span(3).forEach(j => { const p = P(i + 1 / 3, j + 2 / 3); g.box(...p, u / 3, u / 3, C.sky, C.blue, 2, 2); })));
    g.line([P(0, 0), P(t, 2 * t)], C.rust, 5); g.disc(...P(t, 2 * t), 8, C.rust, '#fff', 2); [[1 / 3, 2 / 3], [2 / 3, 4 / 3], [4 / 3, 8 / 3]].forEach(([a, b]) => { if (t >= a) g.halo(1, ...P(a, b), 13, s); });
    g.say(on(s, .3), 320, 32, 'Cusick’s picture: two moving runners make a ray.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'One runner stands still. Distances $tv_1$ and $tv_2$ are the two directions.', {tone: 'blue'}], [6, 'Speeds 1 and 2: the ray goes 1 right for 2 up.'], [9.5, 'In a box both runners are at least $1/3$ away from the start.', {tone: 'green'}], [14.5, 'This ray only **touches corners**. With smaller boxes it would slip through!', {tone: 'red'}]], {x: 522, top: 70, w: 224, gap: 12});
  }],
  /* 9 */ [25, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 44, 'The lonely runner conjecture', {tone: 'big', size: 24, w: 520});
    g.say(on(s, 1.6), 320, 112, 'Let $k$ runners start together, with different fixed speeds $v_1,\\dots,v_k$.', {w: 590, size: 19.5, tone: 'blue'});
    g.say(on(s, 6), 320, 202, 'For each runner $i$, is there a time $t_i>0$ with\n$\\lVert t_i\\,(v_i-v_j)\\rVert\\ \\ge\\ 1/k\\quad$ for every other runner $j$ ?', {w: 590, size: 21, tone: 'green'});
    g.say(on(s, 12), 172, 314, '$v_i-v_j$: how fast runner $j$ falls back, seen from runner $i$.', {w: 280}); g.say(on(s, 16), 478, 314, 'Each runner may have its own time $t_i$.', {w: 260, tone: 'gold'}); g.say(on(s, 19.5), 320, 392, 'It is proved for small groups. For every $k$ it is **open**.', {w: 560, tone: 'red'});
  }],
  /* 10 */ [23, 'The question', (g, s) => {
    BEST.forEach(([v, b], i) => g.fade(go(s, 1.6 + i * .9, 2.1 + i * .9), () => { const y = 96 + i * 47, w = b * 460; g.text(38, y, v.join(', '), 19, C.ink, 'left'); g.box(118, y - 15, w, 30, i ? C.mint : C.gold, i ? C.teal : C.brown, 4, 2); g.text(128 + w, y, b.toFixed(2), 18, C.ink, 'left'); })); g.fade(go(s, 8, 8.6), () => { g.line([[118 + 115, 70], [118 + 115, 352]], C.red, 3, [7, 6]); g.text(233, 370, 'needed: 1/4', 18, C.red); });
    g.say(on(s, .3), 320, 36, 'Try some speeds against a runner who stands still.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'Bars show the largest gap that all three reach at one time.', {tone: 'blue'}], [8, 'Four runners need $1/4$. Every bar gets there.', {tone: 'green'}], [13, 'But the speeds $1,2,3$ reach it with **nothing** to spare.', {tone: 'gold'}]], {x: 524, top: 82, w: 218, gap: 16});
  }],
  /* 11 */ [25, 'Why it is hard', (g, s) => {
    const X = 78, W = 296; REL.forEach((v, i) => g.fade(go(s, 1.6 + i * 1.2, 2 + i * 1.2), () => { const y = 92 + i * 48; g.disc(48, y + 14, 15, INK[i], '#fff', 2); g.text(48, y + 14, v, 17, '#fff', 'center', 700); strip(g, X, y, W, 28, BUSY[i], '#f6dccb', C.red, go(s, 1.8 + i * 1.2, 3 + i * 1.2)); })); g.fade(go(s, 9, 9.6), () => { LEFT.forEach(t => g.line([[X + t * W, 86], [X + t * W, 312]], C.teal, 3)); LEFT.forEach(t => g.text(X + t * W, 326, t.toFixed(1), 17, C.deep)); g.text(48, 326, 'time', 16.5, C.soft); });
    g.say(on(s, .3), 320, 36, 'Red: times when one runner is too close to you.', {w: 610, size: 20, tone: 'bare'});
    g.stack(s, [[1.6, 'You stand still. Four others have speeds $1,3,4,7$. The zone is $1/5$.', {tone: 'blue'}], [6.5, 'Each one blocks $2/5$ of the time.', {tone: 'red'}], [9.5, 'Only single **instants** are left.', {tone: 'green'}], [14, 'Four times $2/5$ is more than $1$. So counting alone can’t save you.', {tone: 'gold'}]], {x: 520, top: 74, w: 226, gap: 13});
    g.say(on(s, 19.5), 210, 382, 'The red parts must **overlap** enough. Why should they?', {w: 340, tone: 'red'});
  }],
  /* 12 */ [22, 'Why it is hard', (g, s) => {
    TIGHT.forEach((v, i) => g.fade(go(s, 1.6 + i * 1.1, 2.1 + i * 1.1), () => { const y = 108 + i * 62, last = i % 2; v.forEach((w, j) => { g.disc(56 + j * 48, y, 18, last ? C.gold : C.mint, last ? C.brown : C.teal, 2); g.text(56 + j * 48, y, w, 18, C.ink); }); g.text(330, y, 'exactly 1/' + (v.length + 1), 18, C.deep); }));
    g.say(on(s, .3), 320, 36, 'Some lists of speeds only just make it.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The plain list $1,2,3,\\dots$ is always on the edge.', {tone: 'green'}], [6.5, 'But there are strange ones too, such as $1,3,4,5,9$.', {tone: 'gold'}], [11.5, 'A proof can’t waste anything. It must be **exactly** right for all of these.', {tone: 'red'}]], {x: 520, top: 84, w: 226, gap: 16});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    WIDTH.forEach(([k, d], i) => g.fade(go(s, 5.5 + i * .9, 6 + i * .9), () => { const y = 112 + i * 60, w = 6 + d * .6; g.text(34, y, k + ' runners', 18, C.blue, 'left'); g.box(132, y - 16, w, 32, C.blush, C.red, 4, 2); g.text(140 + w, y, d, 19, C.ink, 'left'); })); g.fade(go(s, 5, 5.5), () => g.text(210, 338, 'digits of the limit for the product of speeds', 17, C.soft));
    g.say(on(s, .3), 320, 36, 'There are endlessly many speeds to test.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, '**Terence Tao** showed in 2018: for each $k$, checking finitely many lists would be enough.', {tone: 'blue'}], [7, 'Later work gave clear limits. They are gigantic.', {tone: 'red'}], [12.5, 'So clever ideas are needed for every single $k$. And a proof for **all** $k$ is missing.', {tone: 'gold'}]], {x: 520, top: 74, w: 230, gap: 14});
  }],
  /* 14 */ [19, 'Why it is hard', (g, s) => {
    g.say(on(s, .2), 320, 36, 'The problem in one picture', {tone: 'big', size: 23, w: 500}); race(g, THREE, mix(.09, 1 / 6, go(s, 1, 5)), {who: 2, d: 1 / 3});
    g.stack(s, [[1.6, '$k$ runners, different speeds, one start.'], [4.5, 'Lonely: nobody within $1/k$ of a lap.', {tone: 'green'}], [7.8, 'Does everyone get a lonely moment? For all $k$ this is open.', {tone: 'gold'}], [12, 'The next film shows how small groups are solved.', {tone: 'blue'}]], {x: 516, top: 82, w: 230, gap: 14});
  }]
]};
});
