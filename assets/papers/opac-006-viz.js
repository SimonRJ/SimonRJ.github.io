/* Pictures, games and animations for read/opac-006.html (Klivans and Liscio, Confluence in labeled chip-firing).
   Drawn by this site. Every game is played live in the browser; posets come from opac-006-data.js.
   Nothing moves until the reader presses a button. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.OPAC06 || {};
var SVGNS = 'http://www.w3.org/2000/svg';

/* ---------- small helpers ---------- */
function clear(g) { while (g.firstChild) g.removeChild(g.firstChild); }
function row(el) { var r = h('div', { 'class': 'row' }); el.appendChild(r); return r; }
function btn(parent, label, onclick, primary) { var b = h('button', { type: 'button', 'class': 'btn' + (primary ? ' primary' : '') }, label); b.onclick = onclick; parent.appendChild(b); return b; }
function seg(el, label, options, value, onpick) {
 var box = h('div', { 'class': 'seg', role: 'group', 'aria-label': label });
 options.forEach(function (o) {
  var v = Array.isArray(o) ? o[0] : o, t = Array.isArray(o) ? o[1] : String(o);
  var b = h('button', { type: 'button', 'aria-pressed': String(v === value) }, t);
  b.onclick = function () { H.token(); Array.prototype.forEach.call(box.children, function (c) { c.setAttribute('aria-pressed', 'false'); }); b.setAttribute('aria-pressed', 'true'); onpick(v); };
  box.appendChild(b);
 });
 el.appendChild(box); return box;
}
function slider(el, labelHtml, min, max, step, value, oninput) {
 var lab = h('label', { 'class': 'slider' }, '<span>' + labelHtml + '</span>');
 var r = h('input', { type: 'range', min: String(min), max: String(max), step: String(step), value: String(value), 'aria-label': labelHtml.replace(/<[^>]+>|\$/g, '') });
 lab.appendChild(r); el.appendChild(lab); H.math(lab);
 var out = lab.querySelector('.v');
 function show() { if (out) out.textContent = r.value; }
 r.oninput = function () { H.token(); show(); oninput(+r.value); };
 show(); return r;
}
function stat(el, html) { var p = h('p', { 'class': 'stat', 'aria-live': 'polite' }, html || ''); el.appendChild(p); return p; }
function setStat(p, html) { p.innerHTML = html; H.math(p); }
function rnd(n) { return Math.floor(Math.random() * n); }
function shuffle(a) { for (var i = a.length - 1; i > 0; i--) { var j = rnd(i + 1), t = a[i]; a[i] = a[j]; a[j] = t; } return a; }
function minus(v) { return String(v).replace('-', '−'); }
function T(svg, x, y, str, cls, anchor) { return H.text(svg, x, y, str, cls || 'lab', anchor); }
function circle(svg, cx, cy, r, attrs) { var c = s('circle', { cx: cx, cy: cy, r: r }, svg); for (var k in attrs || {}) c.setAttribute(k, attrs[k]); return c; }
function hue(t) { /* t in [0,1], blue (left) to orange (right) */ return 'hsl(' + Math.round(222 - 200 * t) + ',85%,' + Math.round(80 - 8 * Math.sin(Math.PI * t)) + '%)'; }

/* a short animation that behaves like a video: play/pause, scrub bar, captions; never starts by itself */
function film(el, o) {
 var w = o.w || 360, hh = o.h || 220, dur = o.dur || 20;
 var wrap = h('div', { 'class': 'film' }); el.appendChild(wrap);
 var svg = H.svgBox(wrap, w, hh, o.label || 'Animation');
 var st = o.setup ? o.setup(svg) : {};
 var bar = h('div', { 'class': 'film-bar' }); wrap.appendChild(bar);
 var b = h('button', { type: 'button', 'class': 'film-btn', 'aria-label': 'Play' }); bar.appendChild(b);
 var rng = h('input', { type: 'range', min: '0', max: String(dur * 10), step: '1', value: '0', 'aria-label': 'Position in the animation' }); bar.appendChild(rng);
 var clock = h('span', { 'class': 'film-time' }); bar.appendChild(clock);
 var capEl = h('p', { 'class': 'vcap film-cap', 'aria-live': 'polite' }); wrap.appendChild(capEl);
 var t = 0, playing = false, last = -1;
 function icon() { b.innerHTML = playing ? '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 4h4v16H6zM14 4h4v16h-4z" fill="currentColor"/></svg>' : '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4v16l13-8z" fill="currentColor"/></svg>'; b.setAttribute('aria-label', playing ? 'Pause' : 'Play'); }
 function mmss(x) { x = Math.round(x); return Math.floor(x / 60) + ':' + ('0' + (x % 60)).slice(-2); }
 function show() {
  o.draw(st, t); rng.value = String(Math.round(t * 10)); clock.textContent = mmss(t) + ' / ' + mmss(dur);
  var caps = o.caps || [], k = -1; for (var i = 0; i < caps.length; i++) if (caps[i][0] <= t + 1e-9) k = i;
  if (k !== last) { last = k; capEl.innerHTML = k >= 0 ? caps[k][1] : (o.intro || 'Press play.'); H.math(capEl); }
 }
 async function run() {
  var tk = H.token(); playing = true; icon(); if (t >= dur - 0.05) t = 0;
  var prev = performance.now();
  while (playing && H.alive(tk, wrap) && t < dur) {
   await new Promise(function (r) { (window.requestAnimationFrame || setTimeout)(r, 33); });
   var now = performance.now(); t = Math.min(dur, t + (H.reduce ? 0.5 : (now - prev) / 1000)); prev = now; show();
  }
  if (H.alive(tk, wrap)) { playing = false; icon(); }
 }
 b.onclick = function () { if (playing) { playing = false; H.token(); icon(); } else run(); };
 rng.oninput = function () { playing = false; H.token(); icon(); t = +rng.value / 10; show(); };
 icon(); show();
 return { svg: svg, st: st };
}
function ease(x) { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); }
function ph(t, a, b) { return ease((t - a) / (b - a)); }
/* step-through picture: frames drawn by draw(i); Back/Next buttons */
function stepper(el, n, draw, labels) {
 var i = 0, r = row(el), back = btn(r, 'Back', function () { if (i > 0) { i--; go(); } }), next = btn(r, 'Next', function () { if (i < n - 1) { i++; go(); } }, true);
 var info = h('span', { 'class': 'stat' }); r.appendChild(info);
 function go() { draw(i); back.disabled = i === 0; next.disabled = i === n - 1; info.textContent = (labels ? labels[i] + ' · ' : '') + (i + 1) + ' of ' + n; }
 go(); return { go: go };
}

/* ---------- the chip-firing engine ----------
   A game holds chips {id, label, pos, tgt}. rule(site) gives {L, R, loops}: a site fires when it holds
   L + R + loops chips; it sends the L smallest of the chosen chips left and the R largest right. */
function Game(chips, rule) { this.c = chips; this.rule = rule || function () { return { L: 1, R: 1, loops: 0 }; }; this.moves = []; }
Game.prototype.at = function (site) { return this.c.filter(function (c) { return c.pos === site; }); };
Game.prototype.need = function (site) { var r = this.rule(site); return r.L + r.R + r.loops; };
Game.prototype.ready = function () {
 var cnt = {}, me = this; this.c.forEach(function (c) { cnt[c.pos] = (cnt[c.pos] || 0) + 1; });
 return Object.keys(cnt).map(Number).filter(function (k) { return cnt[k] >= me.need(k); }).sort(function (a, b) { return a - b; });
};
Game.prototype.fire = function (site, chosen) {
 var r = this.rule(site), d = r.L + r.R + r.loops;
 chosen = chosen.slice(0, d).sort(function (a, b) { return a.label - b.label || a.tie - b.tie; });
 var left = chosen.slice(0, r.L), right = chosen.slice(d - r.R);
 left.forEach(function (c) { c.pos--; }); right.forEach(function (c) { c.pos++; });
 this.moves.push({ site: site, chips: chosen.map(function (c) { return c.id; }), count: this.at(site).length + r.L + r.R });
 return { left: left, right: right, stay: chosen.slice(r.L, d - r.R) };
};
Game.prototype.randomMove = function (strategy) {
 var rd = this.ready(); if (!rd.length) return null;
 var site = strategy === 'left' ? rd[0] : strategy === 'right' ? rd[rd.length - 1] : rd[rnd(rd.length)];
 var here = this.at(site), d = this.need(site), pick;
 here.forEach(function (c) { c.tie = Math.random(); });
 if (strategy === 'trouble') { /* fire the largest chips, to push big chips left as often as allowed */ here.sort(function (a, b) { return b.label - a.label; }); pick = here.slice(0, d); }
 else pick = shuffle(here.slice()).slice(0, d);
 return { site: site, out: this.fire(site, pick) };
};
Game.prototype.run = function (strategy, cap) { var k = 0; while (this.randomMove(strategy) && ++k < (cap || 1e6)); return this; };
Game.prototype.sorted = function () {
 var a = this.c.slice().sort(function (x, y) { return x.pos - y.pos || x.label - y.label; });
 for (var i = 1; i < a.length; i++) if (a[i].label < a[i - 1].label) return false; return true;
};
Game.prototype.clone = function () { var g = new Game(this.c.map(function (c) { return Object.assign({}, c); }), this.rule); g.moves = this.moves.slice(); return g; };
var LINE = function () { return { L: 1, R: 1, loops: 0 }; };
var LOOP = function () { return { L: 1, R: 1, loops: 1 }; };
function chipsAt0(n, labelOf, tgtOf) { var a = []; for (var i = 0; i < n; i++) a.push({ id: i, label: labelOf ? labelOf(i) : i + 1, pos: 0, tgt: tgtOf ? tgtOf(i) : i }); return a; }
/* final site of the chip of rank i (0-based) for 4m-1 self-loop chips: 1,2,...,2,1,2,...,2,1 */
function loopTarget(m, i) { var sites = [-m]; for (var k = 1 - m; k < 0; k++) sites.push(k, k); sites.push(0); for (k = 1; k < m; k++) sites.push(k, k); sites.push(m); return sites[i]; }
function paperLabels(m) { var L = []; for (var i = 0; i < 4 * m - 1; i++) L.push(loopTarget(m, i)); return L; }

/* draw a configuration as stacks of numbered chips over a row of sites */
function drawStacks(g, chips, o) {
 clear(g);
 var w = o.w, lo = o.lo, hi = o.hi, base = o.base, r = o.r || 11, gap = (w - 30) / (hi - lo + 1);
 var X = function (k) { return 15 + (k - lo + 0.5) * gap; };
 H.line(g, 10, base + r + 3, w - 10, base + r + 3, 'axis faint');
 for (var k = lo; k <= hi; k++) {
  var t = T(g, X(k), base + r + 18, minus(k), 'lab small'); if (o.onSite) { t.style.cursor = 'pointer'; }
  if (o.onSite) { var hit = s('rect', { x: X(k) - gap / 2, y: 0, width: gap, height: base + r + 22, fill: 'transparent', 'class': 'hit' }, g); hit.style.cursor = 'pointer'; (function (k) { hit.addEventListener('click', function () { o.onSite(k); }); })(k); }
 }
 var by = {};
 chips.slice().sort(function (a, b) { return a.label - b.label || a.id - b.id; }).forEach(function (c) { (by[c.pos] = by[c.pos] || []).push(c); });
 Object.keys(by).forEach(function (k) {
  by[k].forEach(function (c, i) {
   var cy = base - i * (2 * r + 1), cx = X(+k);
   var gg = s('g', { 'class': 'chipbtn' }, g);
   var sel = o.selected && o.selected.indexOf(c) >= 0;
   circle(gg, cx, cy, r, { style: 'fill:' + (o.colour ? o.colour(c) : '#fff') + ';stroke:' + (sel ? '#2f3bff' : '#111216') + ';stroke-width:' + (sel ? 3 : 1) });
   var tx = T(gg, cx, cy + 4, o.text ? o.text(c) : String(c.label), 'lab'); tx.style.fill = '#111216'; tx.style.fontWeight = '600'; tx.style.fontSize = (r > 9 ? 11 : 9) + 'px';
   if (o.onChip) { gg.style.cursor = 'pointer'; gg.addEventListener('click', function (e) { e.stopPropagation(); o.onChip(c); }); }
  });
 });
 return X;
}

/* a full playable game: el, {n or m, rule, labels, colour, title} */
function playable(el, o) {
 var top = row(el), N = o.init;
 var wrap = h('div'); el.appendChild(wrap);
 var svg = H.svgBox(wrap, 380, o.height || 230, o.label || 'Chip-firing game');
 var g = s('g', {}, svg);
 var ctl = row(el), info = stat(el), game, sel = [], site = null;
 function build() {
  game = o.make(N); sel = []; site = null; draw();
  setStat(info, o.intro ? o.intro(N) : 'Tap a pile to choose it, then tap chips to pick them, or use Random move.');
 }
 function span() { var lo = 0, hi = 0; game.c.forEach(function (c) { lo = Math.min(lo, c.pos); hi = Math.max(hi, c.pos); }); var R = o.span(N); return [Math.min(lo, -R), Math.max(hi, R)]; }
 function draw() {
  var sp = span(), base = (o.height || 230) - 40;
  drawStacks(g, game.c, { w: 380, lo: sp[0], hi: sp[1], base: base, r: o.r ? o.r(N) : 11, colour: o.colour ? function (c) { return o.colour(c, N); } : null, selected: sel,
   onSite: function (k) { pickSite(k); }, onChip: function (c) { pickChip(c); }, text: o.text });
 }
 function pickSite(k) {
  var here = game.at(k), d = game.need(k);
  if (here.length < d) { setStat(info, 'Site ' + minus(k) + ' holds ' + here.length + ' chip' + (here.length === 1 ? '' : 's') + '; it needs ' + d + ' to fire.'); return; }
  site = k; sel = []; draw(); setStat(info, 'Site ' + minus(k) + ': tap ' + d + ' of its chips to fire them.');
 }
 function pickChip(c) {
  if (site === null || c.pos !== site) { pickSite(c.pos); if (site !== c.pos) return; }
  var i = sel.indexOf(c); if (i >= 0) sel.splice(i, 1); else sel.push(c);
  var d = game.need(site);
  if (sel.length === d) { sel.forEach(function (x) { x.tie = Math.random(); }); var out = game.fire(site, sel); report(out); sel = []; site = null; }
  draw();
 }
 function report(out) {
  var done = !game.ready().length;
  var msg = 'Moved ' + out.left.map(function (c) { return c.label; }).join(', ') + ' left' + (out.stay.length ? ', kept ' + out.stay.map(function (c) { return c.label; }).join(', ') : '') + ' and moved ' + out.right.map(function (c) { return c.label; }).join(', ') + ' right. Moves so far: ' + game.moves.length + '.';
  if (done) msg = 'No pile can fire: the game is over after ' + game.moves.length + ' moves. ' + (game.sorted() ? '<span class="ok">The chips are ' + (o.weak ? 'weakly ' : '') + 'sorted.</span>' : '<span class="bad">The chips are not sorted.</span>');
  setStat(info, msg);
 }
 btn(ctl, 'Random move', function () { var mv = game.randomMove(); if (mv) { report(mv.out); draw(); } else report({ left: [], stay: [], right: [] }); });
 btn(ctl, 'Play to the end', async function () {
  var tk = H.token();
  while (H.alive(tk, wrap)) { var mv = game.randomMove(); if (!mv) break; draw(); report(mv.out); await H.sleep(game.c.length > 20 ? 60 : 180); }
 }, true);
 btn(ctl, 'Start again', build);
 if (o.choices) seg(top, o.choiceLabel, o.choices, N, function (v) { N = v; build(); });
 build();
 return { get: function () { return game; } };
}

/* ---------- the games ---------- */
VIZ.chips3 = function (el) {
 playable(el, { init: 2, choiceLabel: 'Number of chips', choices: [[1, '3'], [2, '7'], [3, '11'], [4, '15'], [5, '19']], weak: true, height: 250,
  make: function (m) { return new Game(chipsAt0(4 * m - 1, null, function (i) { return loopTarget(m, i); }), LOOP); },
  span: function (m) { return m + 1; }, r: function (m) { return m > 3 ? 9 : 11; },
  colour: function (c, m) { return hue((c.tgt + m) / (2 * m)); },
  intro: function (m) { return 'With a self-loop at every site a pile needs 3 chips. You pick three: the smallest goes left, the largest goes right, the middle one stays. ' + (4 * m - 1) + ' chips, coloured by where the theorem says they must end. Tap a pile, then three chips.'; } });
 H.cap(el, 'Chip numbers are the labels $1,2,\\dots,4m-1$; the paper groups them into the labels $-m,\\dots,m$. Colours show each chip’s final site.');
};
VIZ.chips2 = function (el) {
 playable(el, { init: 6, choiceLabel: 'Number of chips', choices: [2, 3, 4, 5, 6, 7, 8, 10], height: 230,
  make: function (n) { return new Game(chipsAt0(n), LINE); },
  span: function (n) { return Math.ceil(n / 2) + 1; }, r: function (n) { return n > 7 ? 9 : 11; },
  colour: function (c, n) { return hue(c.tgt / Math.max(1, n - 1)); },
  intro: function (n) { return 'The original two-chip game: a pile with 2 or more chips may fire; you pick two, the smaller goes left and the larger goes right. ' + n + ' chips. ' + (n % 2 ? 'With an odd number, try to finish unsorted!' : 'With an even number, try as hard as you like to finish unsorted.'); } });
};
VIZ.thm313 = function (el) {
 var m = 6, strat = 'rand', tally = { games: 0, sorted: 0 };
 seg(el, 'Number of chips', [[3, '11'], [6, '23'], [8, '31'], [10, '39']], m, function (v) { m = v; });
 seg(el, 'Strategy', [['rand', 'Random'], ['left', 'Leftmost pile'], ['right', 'Rightmost pile'], ['trouble', 'Trouble-maker']], strat, function (v) { strat = v; });
 var svg = H.svgBox(el, 380, 200, 'A long self-loop game'), g = s('g', {}, svg);
 var r = row(el), info = stat(el, 'Press Play to watch a game, or Play 100 games for a quick tally.');
 function show(game) { drawStacks(g, game.c, { w: 380, lo: -m - 1, hi: m + 1, base: 160, r: m > 6 ? 6 : 8, colour: function (c) { return hue((c.tgt + m) / (2 * m)); }, text: function () { return ''; } }); }
 function result(game) { tally.games++; if (game.sorted()) tally.sorted++; setStat(info, game.moves.length + ' moves. ' + (game.sorted() ? '<span class="ok">Weakly sorted.</span>' : '<span class="bad">Not sorted!</span>') + ' Tally: ' + tally.sorted + ' of ' + tally.games + ' games sorted.'); }
 var make = function () { return new Game(chipsAt0(4 * m - 1, null, function (i) { return loopTarget(m, i); }), LOOP); };
 btn(r, 'Play', async function () {
  var tk = H.token(), game = make();
  while (H.alive(tk, el)) { if (!game.randomMove(strat)) break; show(game); await H.sleep(m > 6 ? 8 : 25); }
  if (H.alive(tk, el)) result(game);
 }, true);
 btn(r, 'Play 100 games', function () { H.token(); var last; for (var i = 0; i < 100; i++) { last = make().run(strat); result(last); } show(last); });
 show(make());
 H.cap(el, 'Colours show where each chip must end ($m$ goes from $3$ to $10$). The trouble-maker always fires the three largest chips at a pile, to drag big chips left as often as the rules allow.');
};
VIZ.odd41 = function (el) {
 var n = 5;
 seg(el, 'Number of chips', [3, 5, 7, 9], n, function (v) { n = v; });
 var svg = H.svgBox(el, 380, 180, 'Searching for an unsorted ending'), g = s('g', {}, svg), r = row(el), info = stat(el, 'Press the button to play random games until one ends unsorted.');
 btn(r, 'Find an unsorted ending', function () {
  H.token();
  for (var tries = 1; tries < 5000; tries++) {
   var game = new Game(chipsAt0(n), LINE).run();
   if (!game.sorted()) break;
  }
  var last = game.moves[game.moves.length - 1], lastAt0 = null;
  for (var i = game.moves.length - 1; i >= 0; i--) if (game.moves[i].site === 0) { lastAt0 = game.moves[i]; break; }
  drawStacks(g, game.c, { w: 380, lo: -Math.ceil(n / 2) - 1, hi: Math.ceil(n / 2) + 1, base: 130, colour: function (c) { return hue(c.tgt / (n - 1)); } });
  setStat(info, 'Found after ' + tries + ' game' + (tries === 1 ? '' : 's') + ': read the labels left to right and you will see a pair out of order. The last move at $0$ found ' + (lastAt0 ? lastAt0.count : '?') + ' chips there, so it could choose which two to fire, and nothing later can repair the mistake.');
 }, true);
};
VIZ.loops33 = function (el) {
 var s0 = 1, n = 7;
 var ctl = h('div'); el.appendChild(ctl);
 var svg = H.svgBox(el, 380, 200, 'Self-loops at the origin'), g = s('g', {}, svg), r = row(el), info = stat(el);
 function opts() { clear(ctl); seg(ctl, 'Loops at 0', [1, 2, 3], s0, function (v) { s0 = v; if ((n - s0) % 2) n++; opts(); go(); }); var ns = []; for (var k = s0; k <= s0 + 8; k += 2) ns.push(k); seg(ctl, 'Chips', ns, n, function (v) { n = v; go(); }); }
 function rule(k) { return { L: 1, R: 1, loops: k === 0 ? s0 : 0 }; }
 function go(animate) {
  var game = new Game(chipsAt0(n), rule), tk = H.token();
  var show = function () { drawStacks(g, game.c, { w: 380, lo: -Math.ceil(n / 2) - 1, hi: Math.ceil(n / 2) + 1, base: 150, colour: function (c) { return hue(c.tgt / Math.max(1, n - 1)); } }); };
  (async function () {
   while (true) { var mv = game.randomMove(); if (!mv) break; if (animate) { show(); await H.sleep(200); if (!H.alive(tk, el)) return; } }
   show(); setStat(info, 'At the origin a move takes $' + (s0 + 2) + '$ chips; ' + s0 + (s0 > 1 ? ' stay on the loops.' : ' stays on the loop.') + ' Final: ' + s0 + ' chip' + (s0 > 1 ? 's' : '') + ' at $0$ and one at each other site from $' + minus((s0 - n) / 2) + '$ to $' + (n - s0) / 2 + '$. ' + (game.sorted() ? '<span class="ok">Weakly sorted.</span>' : '<span class="bad">Not sorted.</span>'));
  })();
 }
 opts(); btn(r, 'Play it', function () { go(true); }, true); btn(r, 'Jump to the end', function () { go(false); }); go(false);
};
VIZ.multi32 = function (el) {
 var r_ = 2, m = 2;
 seg(el, 'Parallel edges', [[2, 'r = 2'], [3, 'r = 3']], r_, function (v) { r_ = v; reset(); });
 var svg = H.svgBox(el, 380, 300, 'Multiple edges beside the ordinary game'), g1 = s('g', {}, svg), g2 = s('g', { transform: 'translate(0,160)' }, svg);
 var rr = row(el), info = stat(el), big, small;
 function reset() {
  big = new Game(chipsAt0(2 * r_ * m, null, function (i) { return Math.floor(i / r_); }), function () { return { L: r_, R: r_, loops: 0 }; });
  small = new Game(chipsAt0(2 * m), LINE); draw();
  setStat(info, 'Top: ' + 2 * r_ * m + ' chips, ' + r_ + ' edges between neighbours, so a pile fires ' + 2 * r_ + ' chips at once. Bottom: the ordinary game with every pile divided by ' + r_ + '. Press Step.');
 }
 function draw() {
  drawStacks(g1, big.c, { w: 380, lo: -m - 1, hi: m + 1, base: 120, r: 8, colour: function (c) { return hue(c.tgt / (2 * m - 1)); } });
  drawStacks(g2, small.c, { w: 380, lo: -m - 1, hi: m + 1, base: 100, r: 9, colour: function (c) { return hue(c.tgt / (2 * m - 1)); }, text: function () { return ''; } });
 }
 btn(rr, 'Step', function () {
  var mv = big.randomMove(); if (!mv) { setStat(info, 'Both games are over, in step. Each group of ' + r_ + ' chips sits on its own site: weakly sorted.'); return; }
  var here = small.at(mv.site); here.forEach(function (c) { c.tie = Math.random(); }); small.fire(mv.site, here.slice(0, 2)); draw();
  setStat(info, 'The top game fired site $' + minus(mv.site) + '$; the bottom game fires the same site. The piles still match after dividing by ' + r_ + '.');
 }, true);
 btn(rr, 'Start again', reset); reset();
};
VIZ.scale36 = function (el) {
 var r_ = 2, m = 2;
 seg(el, 'Copies', [[1, 'r = 1'], [2, 'r = 2'], [3, 'r = 3']], r_, function (v) { r_ = v; go(false); });
 var svg = H.svgBox(el, 380, 220, 'Self-loops and multiple edges'), g = s('g', {}, svg), rr = row(el), info = stat(el);
 function go(anim) {
  var n = r_ * (4 * m - 1), tk = H.token();
  var game = new Game(chipsAt0(n, null, function (i) { return loopTarget(m, Math.floor(i / r_)); }), function () { return { L: r_, R: r_, loops: r_ }; });
  var show = function () { drawStacks(g, game.c, { w: 380, lo: -m - 1, hi: m + 1, base: 175, r: 7, colour: function (c) { return hue((c.tgt + m) / (2 * m)); }, text: function (c) { return String(c.label); } }); };
  (async function () { while (game.randomMove()) { if (anim) { show(); await H.sleep(120); if (!H.alive(tk, el)) return; } } show();
   setStat(info, n + ' chips, every move takes $3r=' + 3 * r_ + '$ chips. ' + (game.sorted() ? '<span class="ok">Weakly sorted</span>, with every pile ' + r_ + ' times the size of the one-loop game.' : '<span class="bad">Not sorted.</span>')); })();
 }
 btn(rr, 'Play it', function () { go(true); }, true); go(false);
};
VIZ.exp34 = function (el) {
 var t = 1;
 seg(el, 'Depth', [[0, 't = 0'], [1, 't = 1'], [2, 't = 2'], [3, 't = 3']], t, function (v) { t = v; go(false); });
 var svg = H.svgBox(el, 380, 280, 'Exponentially many edges'), g = s('g', {}, svg), ge = s('g', {}, svg), rr = row(el), info = stat(el);
 function E(i) { if (i >= 0 && i <= t) return Math.pow(2, t - i); if (i <= -1 && i >= -t - 1) return Math.pow(2, t + i + 1); return 1; }
 function go(anim) {
  var n = Math.pow(2, t + 2), lo = -t - 3, hi = t + 3, tk = H.token();
  var game = new Game(chipsAt0(n), function (i) { return { L: E(i - 1), R: E(i), loops: 0 }; });
  clear(ge); var gap = 350 / (hi - lo + 1), X = function (k) { return 15 + (k - lo + 0.5) * gap; };
  for (var k = lo; k < hi; k++) { T(ge, (X(k) + X(k + 1)) / 2, 268, String(E(k)), 'lab small alt'); }
  T(ge, 12, 268, 'edges', 'lab small', 'start');
  var show = function () { drawStacks(g, game.c, { w: 380, lo: lo, hi: hi, base: 220, r: n > 16 ? 5 : 7, colour: function (c) { return hue(c.tgt / (n - 1)); }, text: function () { return ''; } }); };
  (async function () { while (game.randomMove()) { if (anim) { show(); await H.sleep(t > 2 ? 15 : 80); if (!H.alive(tk, el)) return; } } show();
   var cnt = {}; game.moves.forEach(function (mv) { cnt[mv.site] = (cnt[mv.site] || 0) + 1; });
   var ks = Object.keys(cnt).map(Number).sort(function (a, b) { return a - b; });
   setStat(info, n + ' chips. Firings per site: ' + ks.map(function (k) { return cnt[k]; }).join(', ') + ' (formula $2(t-|k|)+3$). ' + (game.sorted() ? '<span class="ok">Weakly sorted.</span>' : '<span class="bad">Not sorted.</span>')); })();
 }
 btn(rr, 'Play it', function () { go(true); }, true); go(false);
 H.cap(el, 'Orange numbers: how many parallel edges join each pair of neighbouring sites. A site sends one chip along every edge it has.');
};
VIZ.start31 = function (el) {
 var n = 2;
 seg(el, 'n', [1, 2, 3, 4, 5, 6], n, function (v) { n = v; go(false); });
 var svg = H.svgBox(el, 380, 200, 'The alternative starting position'), g = s('g', {}, svg), rr = row(el), info = stat(el);
 function go(anim) {
  var a = []; for (var k = -n; k <= n + 1; k++) if (k) a.push({ id: a.length, label: k, pos: k < 0 ? -1 : 0, tgt: a.length });
  var game = new Game(a, LINE), tk = H.token();
  var show = function () { drawStacks(g, game.c, { w: 380, lo: -n - 2, hi: n + 2, base: 150, r: n > 4 ? 9 : 11, colour: function (c) { return hue(c.tgt / (2 * n)); } }); };
  show(); setStat(info, 'Chips $-' + n + '$ to $-1$ start at site $-1$; chips $1$ to $' + (n + 1) + '$ at $0$.');
  if (anim === null) return;
  (async function () { while (game.randomMove()) { if (anim) { show(); await H.sleep(250); if (!H.alive(tk, el)) return; } } show();
   var off = game.c.every(function (c) { return c.pos === c.label - 1; });
   setStat(info, 'Finished: ' + (game.sorted() ? '<span class="ok">sorted</span>, ' : '') + (off ? 'and every chip $k$ is at site $k-1$, one place left of its label.' : 'positions as shown.')); })();
 }
 btn(rr, 'Play it', function () { go(true); }, true); btn(rr, 'Jump to the end', function () { go(false); }); go(null);
};
VIZ.bounds28 = function (el) {
 var m = 4;
 seg(el, 'Chips', [[3, '6'], [4, '8'], [5, '10'], [6, '12']], m, function (v) { m = v; go(); });
 var svg = H.svgBox(el, 380, 280, 'Ranges visited by each chip'), g = s('g', {}, svg), rr = row(el), info = stat(el);
 function go() {
  var labs = []; for (var k = -m; k <= m; k++) if (k) labs.push(k);
  var game = new Game(labs.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LINE);
  var lo = {}, hi = {}; game.c.forEach(function (c) { lo[c.id] = hi[c.id] = 0; });
  while (game.randomMove()) game.c.forEach(function (c) { lo[c.id] = Math.min(lo[c.id], c.pos); hi[c.id] = Math.max(hi[c.id], c.pos); });
  clear(g); var W = 380, X = function (p) { return 60 + (p + 2 * m) / (4 * m) * (W - 80); }, rowH = 240 / labs.length;
  for (var p = -2 * m; p <= 2 * m; p += m) { H.line(g, X(p), 10, X(p), 252, 'axis faint'); T(g, X(p), 268, minus(p), 'lab small'); }
  var ok = true;
  game.c.forEach(function (c, i) {
   var y = 14 + i * rowH + rowH / 2;
   T(g, 40, y + 4, 'chip ' + minus(c.label), 'lab small', 'end');
   H.line(g, X(lo[c.id]), y, X(hi[c.id]), y, '').setAttribute('style', 'stroke:' + hue(i / (labs.length - 1)) + ';stroke-width:7;stroke-linecap:round');
   var b = c.label < 0 ? c.label + m : c.label - m; var bad = c.label < 0 ? hi[c.id] > b : lo[c.id] < b; if (bad) ok = false;
   s('path', { d: 'M' + X(b) + ' ' + (y - 7) + 'v14', style: 'stroke:#b91c1c;stroke-width:2' }, g);
   circle(g, X(c.pos), y, 3, { style: 'fill:#111216' });
  });
  setStat(info, 'Coloured bar: every position the chip visited in one random game. Red tick: Lemma 2.8’s limit ($k+m$ on the right for negative chips, $k-m$ on the left for positive chips). Dot: where it finished. ' + (ok ? '<span class="ok">No chip crossed its limit.</span>' : '<span class="bad">A limit was crossed!</span>'));
 }
 btn(rr, 'Play another game', go, true); go();
};
VIZ.bounds310 = function (el) {
 var m = 4;
 seg(el, 'Chips', [[2, '7'], [3, '11'], [4, '15'], [5, '19']], m, function (v) { m = v; go(); });
 var svg = H.svgBox(el, 380, 300, 'Lemma 3.10 bounds'), g = s('g', {}, svg), rr = row(el), info = stat(el);
 function ce(a) { return Math.ceil(a / 2); } function fl(a) { return Math.floor(a / 2); }
 function bounds(k) { return k > 0 ? [fl(k - m), fl(k + m)] : k < 0 ? [ce(k - m), ce(k + m)] : [ce(-m), fl(m)]; }
 var played = 0;
 function go() {
  var L = paperLabels(m), lo = {}, hi = {};
  for (var rep = 0; rep < 40; rep++) {
   var game = new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP).run(rep % 4 === 1 ? 'trouble' : rep % 4 === 2 ? 'left' : rep % 4 === 3 ? 'right' : 'rand');
  }
  /* collect ranges per label over 40 games */
  var keys = []; for (var k = -m; k <= m; k++) keys.push(k);
  keys.forEach(function (k) { lo[k] = 0; hi[k] = 0; });
  for (rep = 0; rep < 40; rep++) {
   game = new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP);
   var strat = ['rand', 'trouble', 'left', 'right'][rep % 4];
   while (game.randomMove(strat)) game.c.forEach(function (c) { lo[c.label] = Math.min(lo[c.label], c.pos); hi[c.label] = Math.max(hi[c.label], c.pos); });
  }
  played += 40;
  clear(g); var X = function (p) { return 70 + (p + m) / (2 * m) * 290; }, rh = 270 / keys.length, ok = true;
  for (var p = -m; p <= m; p++) { H.line(g, X(p), 6, X(p), 276, 'axis faint'); T(g, X(p), 292, minus(p), 'lab small'); }
  keys.forEach(function (k, i) {
   var y = 10 + i * rh + rh / 2, b = bounds(k);
   T(g, 50, y + 4, 'label ' + minus(k), 'lab small', 'end');
   s('rect', { x: X(b[0]) - 6, y: y - 7, width: X(b[1]) - X(b[0]) + 12, height: 14, rx: 7, style: 'fill:#eef0ff;stroke:#2f3bff;stroke-width:1' }, g);
   H.line(g, X(lo[k]), y, X(hi[k]), y, '').setAttribute('style', 'stroke:' + hue(i / (keys.length - 1)) + ';stroke-width:6;stroke-linecap:round');
   if (lo[k] < b[0] || hi[k] > b[1]) ok = false;
  });
  setStat(info, 'Blue box: the printed bounds of Lemma 3.10 for each label. Coloured bar: every position chips with that label reached in ' + played + ' games (random and awkward strategies). ' + (ok ? '<span class="ok">The bounds held every time.</span>' : '<span class="bad">A bound failed.</span>'));
 }
 btn(rr, 'Play 40 more games', go, true);
 btn(rr, 'Show the 11-chip example', function () {
  m = 3; H.token();
  var L = paperLabels(3), game = new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP);
  var by = function (lab, skip) { return game.c.filter(function (c) { return c.label === lab && c.pos === 0 && c !== skip; })[0]; };
  var a = by(-3), b = by(-2), c = by(-1); a.tie = 0; b.tie = 1; c.tie = 2; game.fire(0, [a, b, c]);
  var b1 = by(-2), b2 = by(-2, b1), c2 = by(-1); b1.tie = 0; b2.tie = 1; c2.tie = 2; game.fire(0, [b1, b2, c2]);
  drawStacks(g, game.c, { w: 380, lo: -4, hi: 4, base: 240, colour: function (x) { return hue((x.tgt) / 10); }, text: function (x) { return minus(x.label); } });
  setStat(info, '11 chips ($m=3$, paper labels shown). Fire $(-3,-2,-1)$ at $0$, then $(-2,-2,-1)$ at $0$. Both chips labelled $-1$ now sit at site $1$, their upper bound $\\lceil(-1+3)/2\\rceil=1$. As printed, the last sentence of Lemma 3.10 says that when $m-k=4$ is even at most one of them can be there. The main bounds are fine; that sentence is not.');
 });
 go();
};
VIZ.labels = function (el) {
 var m = 3;
 slider(el, 'Number of chips $4m-1$ with $m=$ <b class="v"></b>', 1, 6, 1, m, function (v) { m = v; draw(); });
 var svg = H.svgBox(el, 380, 170, 'The new labelling'), g = s('g', {}, svg), info = stat(el);
 function draw() {
  var L = paperLabels(m), chips = L.map(function (k, i) { return { id: i, label: k, pos: k, tgt: i }; });
  drawStacks(g, chips, { w: 380, lo: -m - 1, hi: m + 1, base: 120, r: m > 4 ? 9 : 11, colour: function (c) { return hue((c.label + m) / (2 * m)); }, text: function (c) { return minus(c.label); } });
  setStat(info, (4 * m - 1) + ' chips: one each labelled $' + minus(-m) + '$, $0$ and $' + m + '$, two each for the other labels. Each label is drawn on the site where the theorem says it ends.');
 }
 draw();
};
VIZ.stuck = function (el) {
 var svg = H.svgBox(el, 380, 120, 'Two stuck chips'), g = s('g', {}, svg);
 drawStacks(g, [{ id: 0, label: 1, pos: -1, tgt: 1 }, { id: 1, label: -1, pos: 1, tgt: 0 }], { w: 380, lo: -3, hi: 3, base: 70, colour: function (c) { return hue(c.tgt); }, text: function (c) { return minus(c.label); } });
 H.cap(el, 'Chip $1$ is left of chip $-1$, so they are out of order, but every site holds at most one chip and nothing can ever fire. Sorting has to come from the process itself, not from some magic of the line.');
};
VIZ.ex21 = function (el) {
 var frames = [[{ 0: [1, 2, 3, 4] }, 'All four chips start at 0.'], [{ '-1': [3], 0: [1, 2], 1: [4] }, 'Fire 3 and 4 at 0: the smaller (3) steps left, the larger (4) steps right.'],
  [{ '-1': [1, 3], 1: [2, 4] }, 'Fire 1 and 2 at 0.'], [{ '-1': [1, 3], 0: [2], 2: [4] }, 'Sites −1 and 1 can both fire. Fire 2 and 4 at site 1.'],
  [{ '-2': [1], 0: [2, 3], 2: [4] }, 'Fire 1 and 3 at site −1.'], [{ '-2': [1], '-1': [2], 1: [3], 2: [4] }, 'Fire 2 and 3 at 0. Every chip is alone: the game is over, and the chips read 1, 2, 3, 4 from left to right.']];
 var svg = H.svgBox(el, 380, 150, 'Example 2.1 step by step'), g = s('g', {}, svg), info = stat(el);
 stepper(el, frames.length, function (i) {
  var chips = []; Object.keys(frames[i][0]).forEach(function (k) { frames[i][0][k].forEach(function (c) { chips.push({ id: c, label: c, pos: +k, tgt: c - 1 }); }); });
  drawStacks(g, chips, { w: 380, lo: -3, hi: 3, base: 100, colour: function (c) { return hue(c.tgt / 3); } });
  setStat(info, frames[i][1]);
 });
};

/* ---------- diagrams from the poset data ---------- */
VIZ.poset = function (el) {
 var P = D.posets || {}, key = 'two10';
 var opts = [['two4', 'line 4'], ['two6', 'line 6'], ['two10', 'line 10'], ['two11', 'line 11'], ['two12', 'line 12'], ['two13', 'line 13'], ['two20', 'line 20'], ['loop7', 'loops 7'], ['loop11', 'loops 11'], ['loop15', 'loops 15'], ['loop16', 'loops 16'], ['loop17', 'loops 17'], ['loop18', 'loops 18'], ['exp3', 'exp t=3']];
 var sel = h('select', { 'aria-label': 'Which poset' }); opts.forEach(function (o) { var op = h('option', { value: o[0] }, o[1] + ' chips'); if (o[0] === 'exp3') op.textContent = 'exponential edges, t = 3 (32 chips)'; sel.appendChild(op); });
 sel.value = key; var r1 = row(el); r1.appendChild(h('span', { 'class': 'stat' }, 'Show:')); r1.appendChild(sel);
 var svgWrap = h('div'); el.appendChild(svgWrap); var info = stat(el);
 function draw() {
  clear(svgWrap); var d = P[key]; if (!d) return;
  var N = d.s.length, smin = Math.min.apply(null, d.s), smax = Math.max.apply(null, d.s), Hm = Math.max.apply(null, d.h);
  var w = 380, dx = (w - 30) / Math.max(1, smax - smin), dy = Math.min(dx * 0.9, Math.max(7, 330 / Math.max(1, Hm))), hh = 30 + Hm * dy + 24;
  var svg = H.svgBox(svgWrap, w, hh, 'Firing order poset');
  var X = function (i) { return 15 + (d.s[i] - smin) * dx; }, Y = function (i) { return hh - 22 - d.h[i] * dy; };
  var inD = {}; d.d.forEach(function (i) { inD[i] = 1; });
  var up = [], down = []; for (var i = 0; i < N; i++) { up.push([]); down.push([]); }
  d.e.forEach(function (e) { down[e[0]].push(e[1]); up[e[1]].push(e[0]); });
  var lines = d.e.map(function (e) { var l = H.line(svg, X(e[0]), Y(e[0]), X(e[1]), Y(e[1]), ''); l.setAttribute('style', 'stroke:' + (inD[e[0]] && inD[e[1]] ? '#16171a' : '#c4c4bc') + ';stroke-width:' + (inD[e[0]] && inD[e[1]] ? 1.4 : 1)); return l; });
  var dots = [];
  for (i = 0; i < N; i++) (function (i) {
   var c = circle(svg, X(i), Y(i), N > 200 ? 2.4 : 3.6, { style: 'fill:' + (inD[i] ? '#16171a' : '#fff') + ';stroke:#5f6670;stroke-width:1.1;cursor:pointer' });
   c.addEventListener('click', function () { pick(i); }); dots.push(c);
  })(i);
  for (var k = smin; k <= smax; k++) T(svg, 15 + (k - smin) * dx, hh - 6, minus(k), 'lab small');
  function reach(i, adj) { var seen = {}, st = [i]; while (st.length) { var a = st.pop(); adj[a].forEach(function (b) { if (!seen[b]) { seen[b] = 1; st.push(b); } }); } return seen; }
  function pick(i) {
   var before = reach(i, up), after = reach(i, down);
   dots.forEach(function (c, j) { c.style.fill = j === i ? '#2f3bff' : before[j] ? '#ea580c' : after[j] ? '#16a34a' : (inD[j] ? '#16171a' : '#fff'); c.setAttribute('r', j === i ? 6 : (N > 200 ? 2.4 : 3.6)); });
   setStat(info, 'Move ' + d.j[i] + (d.j[i] === 1 ? 'st' : d.j[i] === 2 ? 'nd' : d.j[i] === 3 ? 'rd' : 'th') + ' from the end at site $' + minus(d.s[i]) + '$ (blue). <b style="color:#ea580c">' + Object.keys(before).length + '</b> moves must come before it (orange) and <b style="color:#16a34a">' + Object.keys(after).length + '</b> must come after it (green), in every possible game.');
  }
  setStat(info, 'Columns are sites; the bottom row holds each site’s last move. Black dots and lines: the diamond' + (d.b ? ', but here <span class="bad">' + d.b + ' of its grid edges fail</span>, so it is broken' : ', and every grid edge holds') + '. Computed from all ' + d.n.toLocaleString('en-AU') + ' reachable positions. Tap a move.');
 }
 sel.onchange = function () { key = sel.value; draw(); };
 draw();
};
/* diamond geometry shared by several pictures */
function diamondSVG(el, m, o) {
 o = o || {}; var w = 380, dx = (w - 60) / (2 * (m - 1) + 2), dy = dx * 0.85, hh = 50 + 2 * (m - 1) * dy + 34;
 var svg = H.svgBox(el, w, hh, o.label || 'The diamond of final moves');
 var P = function (x, y) { return [w / 2 + (x - y) * dx, hh - 36 - (x + y) * dy]; };
 var gl = s('g', {}, svg), gn = s('g', {}, svg), gt = s('g', {}, svg);
 for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
  var a = P(x, y);
  if (x + 1 < m) { var b = P(x + 1, y); H.line(gl, a[0], a[1], b[0], b[1], 'axis faint'); }
  if (y + 1 < m) { b = P(x, y + 1); H.line(gl, a[0], a[1], b[0], b[1], 'axis faint'); }
 }
 var nodes = {};
 for (x = 0; x < m; x++) for (y = 0; y < m; y++) (function (x, y) { var a = P(x, y); var c = circle(gn, a[0], a[1], 7, { style: 'fill:#fff;stroke:#111216;stroke-width:1.3;cursor:pointer' }); nodes[x + ',' + y] = c; if (o.onNode) c.addEventListener('click', function () { o.onNode(x, y); }); })(x, y);
 for (var k = -(m - 1); k <= m - 1; k++) T(gt, w / 2 + k * dx, hh - 8, minus(k), 'lab small');
 T(gt, 10, hh - 8, 'site', 'lab small', 'start');
 return { svg: svg, P: P, nodes: nodes, gl: gl, gt: gt, dx: dx, dy: dy, hh: hh };
}
VIZ.diamond = function (el) {
 var m = 4, info;
 slider(el, 'Diamond size $m=$ <b class="v"></b>', 2, 6, 1, m, function (v) { m = v; draw(); });
 var wrap = h('div'); el.appendChild(wrap); info = stat(el);
 function draw() {
  clear(wrap);
  var dg = diamondSVG(wrap, m, { onNode: function (x, y) {
   Object.keys(dg.nodes).forEach(function (k) { var p = k.split(',').map(Number); var c = dg.nodes[k]; c.style.fill = (p[0] === x && p[1] === y) ? '#2f3bff' : (p[0] - p[1] === x - y) ? '#c7d2fe' : (p[0] === x || p[1] === y) ? '#ffedd5' : '#fff'; });
   var j = Math.min(x, y) + 1;
   setStat(info, 'Move $(' + x + ',' + y + ')$ is at site $x-y=' + minus(x - y) + '$. It is the ' + j + (j === 1 ? 'st' : j === 2 ? 'nd' : j === 3 ? 'rd' : 'th') + ' move from the end there, since $\\min(x,y)+1=' + j + '$. Light blue: the other moves at the same site (one column). Orange: its row and column of the grid. It happens after $(' + (x + 1) + ',' + y + ')$ and $(' + x + ',' + (y + 1) + ')$, the two moves above it.');
  } });
  setStat(info, 'An $' + m + '\\times' + m + '$ diamond: ' + m * m + ' moves. $(0,0)$ at the bottom is the very last move at site $0$. Up-right adds $1$ to $x$, up-left adds $1$ to $y$. Tap a move.');
 }
 draw();
};
VIZ.counts = function (el) {
 var kind = 'line', m = 4;
 seg(el, 'Which game', [['line', 'Line, 2m chips'], ['loop', 'Self-loops, 4m−1'], ['exp', 'Exponential edges']], kind, function (v) { kind = v; draw(); });
 slider(el, '$m$ (or $t$ for exponential edges) $=$ <b class="v"></b>', 1, 6, 1, m, function (v) { m = v; draw(); });
 var svg = H.svgBox(el, 380, 220, 'How often each site fires'), g = s('g', {}, svg), rr = row(el), info = stat(el);
 function f(k) { return kind === 'line' ? H.binom(m - Math.abs(k) + 1, 2) : kind === 'loop' ? Math.pow(Math.max(0, m - Math.abs(k)), 2) : (Math.abs(k) <= m + 1 ? 2 * (m - Math.abs(k)) + 3 : 0); }
 function sites() { var R = kind === 'exp' ? m + 1 : m - 1, a = []; for (var k = -R; k <= R; k++) a.push(k); return a; }
 function draw(live) {
  clear(g); var ks = sites(), mx = Math.max.apply(null, ks.map(f)), bw = 340 / ks.length;
  ks.forEach(function (k, i) {
   var v = f(k), x = 25 + i * bw, hgt = v / mx * 150;
   s('rect', { x: x + 2, y: 180 - hgt, width: bw - 4, height: hgt, rx: 3, style: 'fill:#c7d2fe' }, g);
   T(g, x + bw / 2, 176 - hgt, String(v), 'lab small'); T(g, x + bw / 2, 196, minus(k), 'lab small');
   if (live) { var lv = live[k] || 0; s('rect', { x: x + bw / 2 - 3, y: 180 - lv / mx * 150, width: 6, height: lv / mx * 150, style: 'fill:#ea580c' }, g); }
  });
  var formula = kind === 'line' ? '\\binom{m-|k|+1}{2}' : kind === 'loop' ? '(m-|k|)^2' : '2(t-|k|)+3';
  setStat(info, 'Blue bars: the formula $' + formula + '$. ' + (live ? '<span class="ok">Orange: a random game just played, counted move by move. They match.</span>' : 'Press the button to count a real game.'));
 }
 btn(rr, 'Play a random game and count', function () {
  var game;
  if (kind === 'line') game = new Game(chipsAt0(2 * m), LINE);
  else if (kind === 'loop') game = new Game(chipsAt0(4 * m - 1), LOOP);
  else { var t = m, E = function (i) { if (i >= 0 && i <= t) return Math.pow(2, t - i); if (i <= -1 && i >= -t - 1) return Math.pow(2, t + i + 1); return 1; }; game = new Game(chipsAt0(Math.pow(2, t + 2)), function (i) { return { L: E(i - 1), R: E(i), loops: 0 }; }); }
  game.run(); var cnt = {}; game.moves.forEach(function (mv) { cnt[mv.site] = (cnt[mv.site] || 0) + 1; }); draw(cnt);
 }, true);
 draw();
};
VIZ.fig5 = function (el) {
 var m = 5, chip = -2, wrap = h('div'), info;
 var labs = []; for (var k = -m; k <= m; k++) if (k) labs.push([k, minus(k)]);
 seg(el, 'Chip', labs.filter(function (l) { return Math.abs(l[0]) <= 3; }), chip, function (v) { chip = v; draw(); });
 el.appendChild(wrap); var rr = row(el); info = stat(el);
 var dg;
 function rowNodes() { var a = []; for (var t = 0; t < m; t++) a.push(chip < 0 ? [t, -chip - 1] : [chip - 1, t]); return a; }
 function draw(actual) {
  clear(wrap); dg = diamondSVG(wrap, m, { label: 'Lemma 2.9 bounds for one chip' });
  rowNodes().forEach(function (p, i) {
   var a = dg.P(p[0], p[1]), b = chip < 0 ? p[0] - p[1] : p[0] - p[1];
   dg.nodes[p[0] + ',' + p[1]].style.fill = '#ffedd5';
   var bound = chip < 0 ? p[0] + chip + 1 : chip - 1 - p[1];
   T(dg.gt, a[0], a[1] - 11, (chip < 0 ? '≤' : '≥') + minus(bound), 'lab small alt');
   if (actual) T(dg.gt, a[0], a[1] + 20, String(minus(actual[i])), 'lab small acc');
  });
  setStat(info, 'Orange: the row of moves Lemma 2.9 uses for chip $' + minus(chip) + '$ ($n=10$). Above each: the bound on the chip’s position just before that move (it equals the move’s own site). ' + (actual ? '<span class="ok">Blue: where the chip really was in a random game. Always within the bound.</span>' : 'Press the button to check a real game.'));
 }
 btn(rr, 'Check a random game', function () {
  var ls = []; for (var k = -m; k <= m; k++) if (k) ls.push(k);
  var total = {}, seen = {}; var g2 = new Game(ls.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LINE).run(); g2.moves.forEach(function (mv) { total[mv.site] = (total[mv.site] || 0) + 1; });
  var pos = [];
  var replay = new Game(ls.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LINE), byId = {}; replay.c.forEach(function (c) { byId[c.id] = c; });
  var cc = replay.c.filter(function (c) { return c.label === chip; })[0];
  g2.moves.forEach(function (mv) { seen[mv.site] = (seen[mv.site] || 0) + 1; var fromEnd = total[mv.site] - seen[mv.site] + 1; pos.push([mv.site, fromEnd, cc.pos]); replay.fire(mv.site, mv.chips.map(function (id) { return byId[id]; })); });
  var actual = rowNodes().map(function (p) { var site = p[0] - p[1], j = Math.min(p[0], p[1]) + 1; var hit = pos.filter(function (q) { return q[0] === site && q[1] === j; })[0]; return hit ? hit[2] : '?'; });
  draw(actual);
 }, true);
 draw();
};
VIZ.fig6 = function (el) {
 var m = 4, wrap = h('div'), info;
 seg(el, 'Chips', [[3, '11'], [4, '15'], [5, '19']], m, function (v) { m = v; draw(); });
 el.appendChild(wrap); var rr = row(el); info = stat(el);
 function bound(x, y) { var k = x - y; if (k <= 0) return (m + k - x) + k + m - 1; var kk = -k; return (m + kk - y) + kk + m - 1; }
 function draw(actual) {
  clear(wrap); var dg = diamondSVG(wrap, m, { label: 'Lemma 3.12 counts on the diamond' });
  for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
   var a = dg.P(x, y); T(dg.gt, a[0], a[1] - 11, String(bound(x, y)), 'lab small alt');
   if (actual) { var v = actual[x + ',' + y]; T(dg.gt, a[0], a[1] + 21, String(v), 'lab small acc'); if (v < bound(x, y)) dg.nodes[x + ',' + y].style.fill = '#fecaca'; else dg.nodes[x + ',' + y].style.fill = '#dcfce7'; }
  }
  setStat(info, 'Orange, above each diamond move at a site $k\\le0$: the lower bound $j+k+m-1$ for chips of value below $k$ that sit left of $k$ just after the move ($j$ counts the site’s diamond moves from the top). Right half: the mirror count. ' + (actual ? '<span class="ok">Blue: the real counts in a random game; green means the bound held.</span>' : 'Press the button to play a real game.'));
 }
 btn(rr, 'Play a game and count', function () {
  var L = paperLabels(m), game = new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP).run();
  var total = {}; game.moves.forEach(function (mv) { total[mv.site] = (total[mv.site] || 0) + 1; });
  var replay = new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP), byId = {}; replay.c.forEach(function (c) { byId[c.id] = c; });
  var seen = {}, actual = {};
  game.moves.forEach(function (mv) {
   seen[mv.site] = (seen[mv.site] || 0) + 1; var fromEnd = total[mv.site] - seen[mv.site] + 1, k = mv.site;
   replay.fire(k, mv.chips.map(function (id) { return byId[id]; }));
   if (fromEnd <= m - Math.abs(k)) { /* a diamond move: coordinates */
    var mn = fromEnd - 1, x = k >= 0 ? k + mn : mn, y = x - k;
    actual[x + ',' + y] = k <= 0 ? replay.c.filter(function (c) { return c.label < k && c.pos < k; }).length : replay.c.filter(function (c) { return c.label > k && c.pos > k; }).length;
   }
  });
  draw(actual);
 }, true);
 draw();
};
VIZ.dcfg311 = function (el) {
 var m = 4;
 seg(el, 'Chips', [[3, '11'], [4, '15'], [5, '19']], m, function (v) { m = v; go(); });
 var svg = H.svgBox(el, 380, 210, 'The diamond configuration'), g = s('g', {}, svg), tbl = h('div'); el.appendChild(tbl);
 var rr = row(el), info = stat(el);
 function go() {
  var L = paperLabels(m), mk = function () { return new Game(L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LOOP); };
  var game = mk().run(), total = {}; game.moves.forEach(function (mv) { total[mv.site] = (total[mv.site] || 0) + 1; });
  var seen = {}, isD = game.moves.map(function (mv) { seen[mv.site] = (seen[mv.site] || 0) + 1; return total[mv.site] - seen[mv.site] < m - Math.abs(mv.site); });
  var p2 = mk(), byId = {}; p2.c.forEach(function (c) { byId[c.id] = c; });
  game.moves.forEach(function (mv, i) { if (!isD[i]) p2.fire(mv.site, mv.chips.map(function (id) { return byId[id]; })); });
  drawStacks(g, p2.c, { w: 380, lo: -m - 1, hi: m + 1, base: 165, r: 8, colour: function (c) { return hue((c.label + m) / (2 * m)); }, text: function (c) { return minus(c.label); } });
  /* Lemma 3.11 table for k = -1 .. -m+1 at l = 0 */
  var rows = '<table class="mini"><tr><th>$k$</th><th>$l$</th><th>chips of value $&lt;k$ on sites $&gt;l$</th><th>allowed $k+m-l-1$</th></tr>', ok = true;
  for (var k = 0; k >= -m + 1; k--) for (var l = 0; l <= k + m - 1; l++) {
   var c = p2.c.filter(function (x) { return x.label < k && x.pos > l; }).length, a = k + m - l - 1; if (c > a) ok = false;
   if (l <= 1) rows += '<tr><td>' + minus(k) + '</td><td>' + l + '</td><td>' + c + '</td><td>' + a + '</td></tr>';
  }
  tbl.innerHTML = rows + '</table>'; H.math(tbl);
  setStat(info, 'A random game, replayed with all its non-diamond moves first. It stops at $s\'$: $3$ chips at $0$ and $2$ at every other site from $' + minus(1 - m) + '$ to $' + (m - 1) + '$, each chip where its first diamond move will happen. ' + (ok ? '<span class="ok">Every count in Lemma 3.11 is within its limit</span> (the table shows $l=0,1$).' : '<span class="bad">A count broke Lemma 3.11.</span>'));
 }
 btn(rr, 'Another game', go, true); go();
};
VIZ.balance39 = function (el) {
 var m = 4;
 slider(el, '$m=$ <b class="v"></b> ($4m-1$ chips)', 2, 7, 1, m, function (v) { m = v; draw(); });
 var svg = H.svgBox(el, 380, 190, 'Chip balance across each edge'), g = s('g', {}, svg), info = stat(el);
 function draw() {
  clear(g); var f = [], gap = 340 / (2 * m + 1), X = function (k) { return 20 + (k + m + 0.5) * gap; };
  for (var k = -m; k <= m; k++) f[k + m] = Math.pow(m - Math.abs(k), 2);
  for (k = -m; k <= m; k++) {
   var x = X(k); s('rect', { x: x - gap / 2 + 3, y: 120 - f[k + m] / (m * m) * 80, width: gap - 6, height: f[k + m] / (m * m) * 80, rx: 3, style: 'fill:#c7d2fe' }, g);
   T(g, x, 115 - f[k + m] / (m * m) * 80, String(f[k + m]), 'lab small'); T(g, x, 172, minus(k), 'lab small');
   var fin = Math.abs(k) === m || k === 0 ? 1 : 2; T(g, x, 140, fin + '', 'lab small acc');
  }
  T(g, 6, 140, 'end', 'lab small acc', 'start');
  var lines = [], fk = 0; for (k = m - 1; k >= 1; k--) lines.push('$f(' + k + ')=f(' + (k + 1) + ')+2(' + m + '-' + k + ')-1=' + Math.pow(m - k - 1, 2) + '+' + (2 * (m - k) - 1) + '=' + Math.pow(m - k, 2) + '$');
  setStat(info, 'Bars: firings $f(k)=(m-|k|)^2$; blue digits: chips each site keeps at the end. Working from the edge inwards: ' + lines.join('; ') + '. At the origin $f(0)=\\tfrac12(2\\cdot' + Math.pow(m - 1, 2) + '+4\\cdot' + m + '-2)=' + m * m + '$.');
 }
 draw();
};
VIZ.final210 = function (el) {
 var m = 5;
 film(el, { w: 380, h: 200, dur: 18, label: 'The last moves send every chip home',
  setup: function (svg) {
   var ls = []; for (var k = -m; k <= m; k++) if (k) ls.push(k);
   var mk = function () { return new Game(ls.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), LINE); };
   var g0 = mk().run(), total = {}; g0.moves.forEach(function (mv) { total[mv.site] = (total[mv.site] || 0) + 1; });
   /* states before the final row: replay until the bottom-row moves (last at each site) begin */
   var seen = {}, idx = g0.moves.map(function (mv) { seen[mv.site] = (seen[mv.site] || 0) + 1; return total[mv.site] - seen[mv.site] + 1; });
   var start = idx.indexOf(1); var rp = mk(), byId = {}; rp.c.forEach(function (c) { byId[c.id] = c; });
   var frames = [];
   g0.moves.forEach(function (mv, i) { if (i === start) frames.push(rp.c.map(function (c) { return c.pos; })); rp.fire(mv.site, mv.chips.map(function (id) { return byId[id]; })); if (i >= start) frames.push(rp.c.map(function (c) { return c.pos; })); });
   return { g: s('g', {}, svg), frames: frames, chips: rp.c, last: -1 };
  },
  draw: function (st, t) {
   var i = Math.min(st.frames.length - 1, Math.floor(t / 18 * st.frames.length)); if (i === st.last) return; st.last = i;
   st.chips.forEach(function (c, j) { c.pos = st.frames[i][j]; });
   drawStacks(st.g, st.chips, { w: 380, lo: -m - 1, hi: m + 1, base: 150, r: 10, colour: function (c) { return hue(c.tgt / (2 * m - 1)); }, text: function (c) { return minus(c.label); } });
  },
  caps: [[0, 'A real game with $10$ chips, paused just before the first of the “last moves”, the bottom row of the diamond.'], [5, 'Each last move fires exactly two chips. By Lemma 2.9 the chip that must go home is the smaller (or larger) one there, so it steps onto its own site.'], [14, 'Nothing fires at a site after its last move, so every chip stays where it lands: chip $k$ at site $k$.']] });
};
VIZ.stage38 = function (el) {
 var m = 3;
 film(el, { w: 380, h: 190, dur: 26, label: 'Lemma 3.8: one way to play 4m−1 identical chips',
  setup: function (svg) {
   /* staged sequence: fire 0 once, then fire any other site with 3+ chips until none, repeat */
   var cnt = {}; cnt[0] = 4 * m - 1; var frames = [JSON.stringify(cnt)];
   function fire(k) { cnt[k] -= 2; cnt[k - 1] = (cnt[k - 1] || 0) + 1; cnt[k + 1] = (cnt[k + 1] || 0) + 1; frames.push(JSON.stringify(cnt)); }
   while (true) {
    if ((cnt[0] || 0) >= 3) fire(0); else { var any = Object.keys(cnt).filter(function (k) { return cnt[k] >= 3; }); if (!any.length) break; }
    var go = true; while (go) { go = false; Object.keys(cnt).map(Number).sort(function (a, b) { return Math.abs(a) - Math.abs(b); }).forEach(function (k) { if (k !== 0 && cnt[k] >= 3) { fire(k); go = true; } }); }
   }
   return { g: s('g', {}, svg), frames: frames, last: -1 };
  },
  draw: function (st, t) {
   var i = Math.min(st.frames.length - 1, Math.floor(t / 26 * st.frames.length)); if (i === st.last) return; st.last = i;
   var cnt = JSON.parse(st.frames[i]); clear(st.g); var gap = 340 / (2 * m + 3), X = function (k) { return 20 + (k + m + 1.5) * gap; };
   for (var k = -m - 1; k <= m + 1; k++) { T(st.g, X(k), 178, minus(k), 'lab small'); var v = cnt[k] || 0;
    for (var j = 0; j < v; j++) circle(st.g, X(k), 155 - j * 13, 6, { style: 'fill:' + (v >= 3 ? '#fed7aa' : '#c7d2fe') + ';stroke:#111216' });
    if (v) T(st.g, X(k), 157 - v * 13, String(v), 'lab small'); }
   T(st.g, 10, 16, 'move ' + i + ' of ' + (st.frames.length - 1), 'lab small', 'start');
  },
  caps: [[0, 'Start: $4m-1=11$ identical chips at $0$. Orange piles can fire.'], [3, 'Each stage fires the origin once, sending one chip each way, then lets the ripple run out: piles of $3$ fire and leave $1$, so a run of alternating $1$s and $3$s travels outwards.'], [14, 'When the ripple reaches the edge it drops the extra chips on the outermost sites that still hold fewer than $2$, then the run shrinks back.'], [23, 'The end: $1,2,2,1,2,2,1$, exactly as Lemma 3.8 says. Since the unlabelled game always ends the same way, one route is enough.']] });
};
VIZ.unlab = function (el) {
 var m = 4;
 film(el, { w: 380, h: 190, dur: 20, label: 'Unlabelled chip-firing on a line',
  setup: function (svg) {
   var cnt = {}; cnt[0] = 2 * m; var fired = {}, frames = [JSON.stringify([cnt, fired])];
   while (true) { var ks = Object.keys(cnt).map(Number).filter(function (k) { return cnt[k] >= 2; }); if (!ks.length) break; var k = ks[rnd(ks.length)]; cnt[k] -= 2; cnt[k - 1] = (cnt[k - 1] || 0) + 1; cnt[k + 1] = (cnt[k + 1] || 0) + 1; fired[k] = (fired[k] || 0) + 1; frames.push(JSON.stringify([cnt, fired])); }
   return { g: s('g', {}, svg), frames: frames, last: -1 };
  },
  draw: function (st, t) {
   var i = Math.min(st.frames.length - 1, Math.floor(t / 20 * st.frames.length)); if (i === st.last) return; st.last = i;
   var d = JSON.parse(st.frames[i]), cnt = d[0], fired = d[1]; clear(st.g); var gap = 340 / (2 * m + 3), X = function (k) { return 20 + (k + m + 1.5) * gap; };
   for (var k = -m - 1; k <= m + 1; k++) { T(st.g, X(k), 168, minus(k), 'lab small'); T(st.g, X(k), 184, String(fired[k] || 0), 'lab small acc');
    for (var j = 0; j < (cnt[k] || 0); j++) circle(st.g, X(k), 145 - j * 13, 6, { style: 'fill:#e5e7eb;stroke:#111216' }); }
   T(st.g, 6, 184, 'fired', 'lab small acc', 'start');
  },
  caps: [[0, '$8$ identical chips at $0$. Any pile of $2$ or more may fire, sending one chip to each neighbour.'], [4, 'The order is random here, yet the blue tallies of firings always end the same: $1,3,6,10,6,3,1$.'], [16, 'The end: one chip on each of $-4,\\dots,-1$ and $1,\\dots,4$, and none at $0$. Without labels, the end never depends on the order.']] });
};
VIZ.base26 = function (el) {
 var m = 5;
 film(el, { w: 380, h: 200, dur: 20, label: 'The chip budget of site 0',
  setup: function (svg) { return { g: s('g', {}, svg) }; },
  draw: function (st, t) {
   clear(st.g); var g = st.g, F0 = m * (m + 1) / 2, F1 = (m - 1) * m / 2;
   var start = 2 * m, lost = 2 * (F0 - 1), gained = 2 * F1, need = 2;
   var p = [ph(t, 1, 4), ph(t, 6, 9), ph(t, 11, 14), ph(t, 15, 18)];
   function bar(y, label, v, col, scale) { T(g, 10, y + 13, label, 'lab', 'start'); s('rect', { x: 170, y: y, width: Math.max(0, v * scale), height: 18, rx: 4, style: 'fill:' + col }, g); T(g, 176 + v * scale, y + 13, String(Math.round(v)), 'lab', 'start'); }
   var sc = 180 / (lost + 2);
   bar(20, 'chips at the start', start * p[0], '#c7d2fe', sc);
   bar(52, 'lost in ' + (F0 - 1) + ' firings', lost * p[1], '#fecaca', sc);
   bar(84, 'needed for the last firing', need * p[1], '#fed7aa', sc);
   bar(116, 'must have come in', (lost + need - start) * p[2], '#dcfce7', sc);
   bar(148, 'all firings at ±1', gained * p[3], '#bbf7d0', sc);
  },
  caps: [[0, 'Site $0$ with $n=10$ chips ($m=5$). It fires $15$ times in all; sites $\\pm1$ fire $10$ times each.'], [5, 'Before its last firing it has fired $14$ times, losing $28$ chips, and it still needs $2$.'], [10, 'It started with $10$, so at least $28+2-10=20$ chips must have arrived from its neighbours: $(m-1)m=20$.'], [15, 'The neighbours fire $10+10=20$ times in all, each sending one chip to $0$. So every one of those firings comes first, and the last firing at $0$ finds exactly $2$ chips.']] });
};
VIZ.step26 = function (el) {
 film(el, { w: 380, h: 240, dur: 16, label: 'The inductive step of Lemma 2.6',
  setup: function (svg) {
   var w = 380, P = function (x, y) { return [w / 2 + (x - y) * 50, 210 - (x + y) * 45]; };
   var pts = { a: [1, 1], b: [0, 1], c: [1, 0], d: [0, 0], e: [2, 1], f: [1, 2] }, g = s('g', {}, svg);
   return { g: g, P: P, pts: pts };
  },
  draw: function (st, t) {
   clear(st.g); var P = st.P, pts = st.pts, g = st.g;
   function L(p, q, col, wdt, alpha) { var A = P.apply(null, pts[p]), B = P.apply(null, pts[q]); var l = H.line(g, A[0], A[1], B[0], B[1], ''); l.setAttribute('style', 'stroke:' + col + ';stroke-width:' + wdt + ';opacity:' + alpha); }
   L('a', 'b', '#111216', 2.4, ph(t, 0.5, 2)); L('a', 'c', '#111216', 2.4, ph(t, 0.5, 2)); L('b', 'd', '#111216', 2.4, ph(t, 0.5, 2)); L('c', 'd', '#111216', 2.4, ph(t, 0.5, 2));
   L('e', 'a', '#ea580c', 3, ph(t, 11, 13)); L('f', 'a', '#ea580c', 3, ph(t, 11, 13));
   var names = { a: '(x,y)', b: '(x−1,y)', c: '(x,y−1)', d: '(x−1,y−1)', e: '(x+1,y)', f: '(x,y+1)' };
   Object.keys(pts).forEach(function (k) { var p = P.apply(null, pts[k]); circle(g, p[0], p[1], 7, { style: 'fill:' + (k === 'a' ? '#2f3bff' : '#fff') + ';stroke:#111216;stroke-width:1.4;opacity:' + ((k === 'e' || k === 'f') ? ph(t, 10, 12) : 1) }); T(g, p[0] + (k === 'b' || k === 'f' ? -12 : 12), p[1] + 4, names[k], 'lab small', k === 'b' || k === 'f' ? 'end' : 'start'); });
   var cnt = t < 4 ? '' : t < 6 ? 'site x−y just before (x,y): ? chips' : t < 8 ? '(x,y) takes away 2' : t < 10 ? '(x−1,y) and (x,y−1) bring at least 2' : 'so (x,y) found exactly 2, and nothing else could happen next door';
   T(g, 190, 24, cnt, 'lab', 'middle');
  },
  caps: [[0, 'Assumed (black): $(x,y)$ comes before $(x-1,y)$ and $(x,y-1)$, both come before $(x-1,y-1)$, and those three find exactly $2$ chips.'], [4, 'Count chips at site $x-y$ between “just before $(x,y)$” and “just before $(x-1,y-1)$”.'], [6, 'It loses $2$ to the move $(x,y)$ and gains at least $2$ from its neighbours’ moves $(x-1,y)$ and $(x,y-1)$, and it must end with exactly $2$.'], [9, 'So $(x,y)$ also found exactly $2$, and no other neighbour move fits in that window.'], [11, 'That forces the moves $(x+1,y)$ and $(x,y+1)$ to come before $(x,y)$: the two orange edges. The grid grows by one layer.']] });
};
VIZ.local = function (el) {
 var mode = 'u', svgw = h('div'), info;
 seg(el, 'Version', [['u', 'Unlabelled'], ['l', 'Labelled']], mode, function (v) { mode = v; draw(); });
 el.appendChild(svgw); info = stat(el);
 function cfg(g, x, y, c, labelled) { /* c: object site->list */ var gap = 26; Object.keys(c).forEach(function (k) { c[k].forEach(function (lab, j) { circle(g, x + (+k) * gap, y - j * 15, 7, { style: 'fill:' + (labelled ? hue((lab - 1) / 3) : '#e5e7eb') + ';stroke:#111216' }); if (labelled) T(g, x + (+k) * gap, y - j * 15 + 4, String(lab), 'lab small'); }); }); for (var k = -2; k <= 2; k++) T(g, x + k * gap, y + 18, minus(k), 'lab small'); }
 function arrow(g, x1, y1, x2, y2, txt) { H.line(g, x1, y1, x2, y2, 'axis'); circle(g, x2, y2, 2.5, { style: 'fill:#111216' }); T(g, (x1 + x2) / 2 + (x2 > x1 ? 6 : -6), (y1 + y2) / 2, txt, 'lab small', x2 > x1 ? 'start' : 'end'); }
 function draw() {
  clear(svgw); var svg = H.svgBox(svgw, 380, 300, 'Local confluence'), g = s('g', {}, svg);
  if (mode === 'u') {
   cfg(g, 190, 60, { '-1': [1, 1], 1: [1, 1] }, false);
   arrow(g, 160, 80, 95, 135, 'fire −1'); arrow(g, 220, 80, 285, 135, 'fire 1');
   cfg(g, 95, 175, { '-2': [1], 0: [1], 1: [1, 1] }, false); cfg(g, 285, 175, { '-1': [1, 1], 0: [1], 2: [1] }, false);
   arrow(g, 95, 195, 165, 245, 'fire 1'); arrow(g, 285, 195, 215, 245, 'fire −1');
   cfg(g, 190, 280, { '-2': [1], 0: [1, 1], 2: [1] }, false);
   setStat(info, 'Two moves are available (fire site $-1$ or site $1$). Whichever comes first, the other is still available, and doing both, in either order, lands in the same place. That is local confluence, and with Newman’s Lemma it gives a unique end.');
  } else {
   cfg(g, 190, 60, { 0: [1, 2, 3] }, true);
   arrow(g, 160, 80, 95, 135, 'fire 1, 2'); arrow(g, 220, 80, 285, 135, 'fire 2, 3');
   cfg(g, 95, 175, { '-1': [1], 0: [3], 1: [2] }, true); cfg(g, 285, 175, { '-1': [2], 0: [1], 1: [3] }, true);
   T(g, 190, 250, 'These two can never meet again:', 'lab', 'middle'); T(g, 190, 268, 'nothing can fire in either one.', 'lab', 'middle');
   setStat(info, 'With three labelled chips at one site (made up for this picture) there are different choices of pair. Fire $1,2$ or fire $2,3$: both results are stuck, and they differ. So labelled chip-firing is not locally confluent, and Newman’s Lemma does not apply.');
  }
 }
 draw();
};
VIZ.newman = function (el) {
 var svg = H.svgBox(el, 380, 260, 'Why local confluence plus termination gives one answer'), g = s('g', {}, svg), info = stat(el);
 var P = function (x, y) { return [190 + (x - y) * 40, 30 + (x + y) * 36]; };
 stepper(el, 4, function (i) {
  clear(g);
  var edges = [];
  for (var x = 0; x <= 3; x++) for (var y = 0; y <= 3; y++) { if (x < 3) edges.push([x, y, x + 1, y]); if (y < 3) edges.push([x, y, x, y + 1]); }
  edges.forEach(function (e) {
   var show = i === 0 ? (e[0] + e[1] === 0) : i === 1 ? (e[0] <= 1 && e[1] <= 1 && e[2] <= 1 && e[3] <= 1) : i === 2 ? (e[2] + e[3] <= 4) : true;
   if (!show) return; var a = P(e[0], e[1]), b = P(e[2], e[3]); H.line(g, a[0], a[1], b[0], b[1], 'axis');
  });
  for (var x2 = 0; x2 <= 3; x2++) for (var y2 = 0; y2 <= 3; y2++) { var vis = i === 0 ? x2 + y2 <= 1 : i === 1 ? x2 <= 1 && y2 <= 1 : i === 2 ? x2 + y2 <= 4 : true; if (vis) { var p = P(x2, y2); circle(g, p[0], p[1], 5, { style: 'fill:' + (x2 + y2 === 0 ? '#2f3bff' : x2 === 3 && y2 === 3 ? '#16a34a' : '#fff') + ';stroke:#111216' }); } }
  setStat(info, ['Start at the top. Two different first moves split the path in two.', 'Local confluence closes the first gap with a small diamond: one more move on each side and the paths meet.', 'Every new split gets its own small diamond, and they tile together. Termination guarantees the tiling stops.', 'However you went down, you reach the same bottom point (green): one final state. Labelled chip-firing lacks the small diamonds, so the paper has to find a big one by other means.'][i]);
 }, ['Split', 'One diamond', 'Tiling', 'One end']);
};
VIZ.discuss5 = function (el) {
 var svg = H.svgBox(el, 380, 240, 'The two conditions of Section 5'), g = s('g', {}, svg), info = stat(el);
 stepper(el, 3, function (i) {
  clear(g);
  for (var k = 0; k < 9; k++) { var x0 = 40 + k * 37; var p = s('path', { d: 'M' + x0 + ' 20 C ' + x0 + ' 90, 190 80, 190 130', style: 'fill:none;stroke:' + (i >= 2 ? '#16a34a' : '#9ca3af') + ';stroke-width:1.5' }, g); }
  s('path', { d: 'M190 130 L250 180 L190 230 L130 180 Z', style: 'fill:' + (i >= 1 ? '#e0e7ff' : '#f3f4f6') + ';stroke:#111216;stroke-width:1.5' }, g);
  T(g, 190, 184, 'final diamond', 'lab', 'middle');
  T(g, 190, 13, 'Different orders of play', 'lab small', 'middle');
  setStat(info, ['Early on there are many different ways to play (grey paths).', 'Condition 1: the process ends in a locally confluent region, the diamond. Once you enter it, the end is decided by the state you enter with.', 'Condition 2: every way of reaching the diamond brings a state that leads to the same end. In the paper the position bounds (Lemmas 2.8–2.9 and 3.10–3.12) supply this.'][i]);
 }, ['Paths', 'Condition 1', 'Condition 2']);
};
VIZ.mod42 = function (el) {
 var m = 1, wrap = h('div'), info;
 seg(el, 'Chips', [[1, '5'], [2, '9']], m, function (v) { m = v; build(); });
 el.appendChild(wrap); info = stat(el);
 var svg = H.svgBox(wrap, 380, 190, 'The 4m+1 construction'), g = s('g', {}, svg), st;
 function labs() { var a = [0]; for (var k = -m; k <= m; k++) if (k) a.push(k, k); return a.sort(function (x, y) { return x - y; }); }
 function build() {
  var L = labs(), frames = [], c0 = L.map(function (k, i) { return { id: i, label: k, pos: 0, tgt: i }; }), game = new Game(c0, LOOP);
  var held = [c0[0], c0[1]];
  frames.push([game.clone(), 'Start: $' + (4 * m + 1) + '$ chips at $0$. The two chips labelled $' + minus(-m) + '$ (bottom of the pile) are held back.']);
  while (true) {
   var rd = game.ready().filter(function (k) { return game.at(k).filter(function (c) { return held.indexOf(c) < 0; }).length >= 3; }); if (!rd.length) break;
   var k = rd[0], here = shuffle(game.at(k).filter(function (c) { return held.indexOf(c) < 0; })).slice(0, 3); here.forEach(function (c) { c.tie = Math.random(); }); game.fire(k, here);
   frames.push([game.clone(), 'Play every move that does not use the held chips: the other $' + (4 * m - 1) + '$ chips behave like the $4m-1$ game, which sorts.']);
  }
  frames.push([game.clone(), 'Now a chip labelled $' + minus(-m + 1 > 0 ? 0 : -m + 1) + '$ (the smallest free chip) has been carried out to site $' + minus(-m) + '$, and site $' + minus(-m) + '$ has finished firing.']);
  game.run(); frames.push([game, 'Release the held chips and play to the end. Site $' + minus(-m) + '$ never fires again, so the wrong chip stays there: <span class="bad">not sorted</span>.']);
  st = frames; stepper2();
 }
 var stp;
 function stepper2() { if (stp) stp.parentNode.removeChild(stp); stp = h('div'); el.appendChild(stp); stepper(stp, st.length, function (i) { drawStacks(g, st[i][0].c, { w: 380, lo: -m - 2, hi: m + 2, base: 140, r: 10, colour: function (c) { return c.label === -m && st[i][0].c.indexOf(c) < 2 ? '#fde68a' : hue((c.label + m) / (2 * m)); }, text: function (c) { return minus(c.label); } }); setStat(info, st[i][1]); }); }
 build();
};
VIZ.story = function (el) {
 film(el, { w: 380, h: 220, dur: 40, label: 'The OPAC-006 question in 40 seconds',
  setup: function (svg) {
   var m = 2, mk = function () { return new Game(chipsAt0(7, null, function (i) { return loopTarget(m, i); }), LOOP); };
   var g0 = mk().run(), rp = mk(), byId = {}; rp.c.forEach(function (c) { byId[c.id] = c; });
   var frames = [rp.c.map(function (c) { return c.pos; })];
   g0.moves.forEach(function (mv) { rp.fire(mv.site, mv.chips.map(function (id) { return byId[id]; })); frames.push(rp.c.map(function (c) { return c.pos; })); });
   return { g: s('g', {}, svg), t: s('g', {}, svg), frames: frames, chips: rp.c, last: -1 };
  },
  draw: function (st, t) {
   var i = t < 8 ? 0 : Math.min(st.frames.length - 1, Math.floor((t - 8) / 16 * st.frames.length));
   if (i !== st.last) { st.last = i; st.chips.forEach(function (c, j) { c.pos = st.frames[i][j]; }); drawStacks(st.g, st.chips, { w: 380, lo: -3, hi: 3, base: 181, r: 10, colour: function (c) { return hue((c.tgt + 2) / 4); } }); }
   clear(st.t); T(st.t, 190, 22, t < 8 ? 'Seven numbered chips on the number line' : t < 24 ? 'Fire three at a time: smallest left, largest right' : t < 32 ? 'Final: 1 | 2 3 | 4 | 5 6 | 7  — sorted' : 'Always? Klivans and Liscio: yes, for 4k+3 chips', 'lab', 'middle');
  },
  caps: [[0, 'Chips numbered $1$ to $7$ all start at site $0$.'], [4, 'A pile with at least $3$ chips may fire: choose any three, the smallest steps left, the largest steps right, the middle one stays.'], [8, 'Here is one random game, move by move.'], [24, 'When no pile has $3$ chips the game stops. The chips read in order from left to right, with ties allowed on a site: “weakly sorted”.'], [32, 'OPAC-006 asked whether this always happens, whatever choices you make, when the number of chips is $4k+3$. This paper proved it does (Theorem 3.13).']] });
};
});
