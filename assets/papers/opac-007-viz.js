/* Shared helpers (same as the OPAC-038 reader): film, axes, seg, slider. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s;
H.D = window.OPAC07 || {};
H.$ = function (sel, root) { return root.querySelector(sel); };
H.clear = function (g) { while (g.firstChild) g.removeChild(g.firstChild); };
/* a row of mutually exclusive buttons; onpick(value) */
H.seg = function (el, label, options, value, onpick) {
 var box = h('div', { 'class': 'seg', role: 'group', 'aria-label': label });
 options.forEach(function (o) {
  var v = Array.isArray(o) ? o[0] : o, t = Array.isArray(o) ? o[1] : String(o);
  var b = h('button', { type: 'button', 'aria-pressed': String(v === value) }, t);
  b.onclick = function () { H.token(); Array.prototype.forEach.call(box.children, function (c) { c.setAttribute('aria-pressed', 'false'); }); b.setAttribute('aria-pressed', 'true'); onpick(v); };
  box.appendChild(b);
 });
 el.appendChild(box); return box;
};
/* a labelled range input; labelHtml may contain <b class="v"></b> which shows the value */
H.slider = function (el, labelHtml, min, max, step, value, oninput, fmtv) {
 var lab = h('label', { 'class': 'slider' }, '<span>' + labelHtml + '</span>');
 var r = h('input', { type: 'range', min: String(min), max: String(max), step: String(step), value: String(value), 'aria-label': labelHtml.replace(/<[^>]+>|\$/g, '') });
 lab.appendChild(r); el.appendChild(lab); H.math(lab);
 var out = lab.querySelector('.v');
 function show() { if (out) out.textContent = fmtv ? fmtv(+r.value) : r.value; }
 r.oninput = function () { H.token(); show(); oninput(+r.value); };
 show(); r.show = show; return r;
};
/* axes with a few ticks; xt, yt are arrays of [value, label] */
H.axes = function (svg, F, xr, yr, xt, yt, xlabel, ylabel) {
 H.line(svg, F.X(xr[0]), F.Y(yr[0]), F.X(xr[1]), F.Y(yr[0]), 'axis');
 H.line(svg, F.X(xr[0]), F.Y(yr[0]), F.X(xr[0]), F.Y(yr[1]), 'axis');
 (xt || []).forEach(function (t) { H.line(svg, F.X(t[0]), F.Y(yr[0]), F.X(t[0]), F.Y(yr[0]) + 4, 'axis'); H.text(svg, F.X(t[0]), F.Y(yr[0]) + 15, t[1], 'lab small'); });
 (yt || []).forEach(function (t) { H.line(svg, F.X(xr[0]) - 4, F.Y(t[0]), F.X(xr[0]), F.Y(t[0]), 'axis'); H.text(svg, F.X(xr[0]) - 6, F.Y(t[0]) + 4, t[1], 'lab small', 'end'); });
 if (xlabel) H.text(svg, F.X(xr[1]), F.Y(yr[0]) + 28, xlabel, 'lab small', 'end');
 if (ylabel) H.text(svg, F.X(xr[0]) + 4, F.Y(yr[1]) - 4, ylabel, 'lab small', 'start');
};
/* A short animation that behaves like a video: play/pause, a scrub bar, captions.
   opts: w, h, label, dur (seconds), caps [[t, html], ...], setup(svg) -> state, draw(state, t).
   It never starts by itself. */
H.film = function (el, opts) {
 var w = opts.w || 340, hh = opts.h || 220, dur = opts.dur || 20;
 var wrap = h('div', { 'class': 'film' }); el.appendChild(wrap);
 var svg = H.svgBox(wrap, w, hh, opts.label || 'Animation');
 var st = opts.setup ? opts.setup(svg) : {};
 var bar = h('div', { 'class': 'film-bar' }); wrap.appendChild(bar);
 var btn = h('button', { type: 'button', 'class': 'film-btn', 'aria-label': 'Play' }); bar.appendChild(btn);
 var rng = h('input', { type: 'range', min: '0', max: String(dur * 10), step: '1', value: '0', 'aria-label': 'Position in the animation' }); bar.appendChild(rng);
 var clock = h('span', { 'class': 'film-time' }, ''); bar.appendChild(clock);
 var capEl = h('p', { 'class': 'vcap film-cap', 'aria-live': 'polite' }, ''); wrap.appendChild(capEl);
 var t = 0, playing = false, lastCap = -1;
 function icon() { btn.innerHTML = playing ? '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 4h4v16H6zM14 4h4v16h-4z" fill="currentColor"/></svg>' : '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4v16l13-8z" fill="currentColor"/></svg>'; btn.setAttribute('aria-label', playing ? 'Pause' : 'Play'); }
 function mmss(x) { x = Math.round(x); return Math.floor(x / 60) + ':' + ('0' + (x % 60)).slice(-2); }
 function show() {
  opts.draw(st, t);
  rng.value = String(Math.round(t * 10));
  clock.textContent = mmss(t) + ' / ' + mmss(dur);
  var caps = opts.caps || [], k = -1;
  for (var i = 0; i < caps.length; i++) if (caps[i][0] <= t + 1e-9) k = i;
  if (k !== lastCap) { lastCap = k; capEl.innerHTML = k >= 0 ? caps[k][1] : (opts.intro || 'Press play.'); H.math(capEl); }
 }
 async function run() {
  var tk = H.token(); playing = true; icon();
  if (t >= dur - 0.05) t = 0;
  var last = performance.now();
  while (playing && H.alive(tk, wrap) && t < dur) {
   await new Promise(function (r) { (window.requestAnimationFrame || setTimeout)(r, 33); });
   var now = performance.now(); t = Math.min(dur, t + (H.reduce ? 0.5 : (now - last) / 1000)); last = now; show();
  }
  if (H.alive(tk, wrap)) { playing = false; icon(); }
 }
 btn.onclick = function () { if (playing) { playing = false; H.token(); icon(); } else run(); };
 rng.oninput = function () { playing = false; H.token(); icon(); t = +rng.value / 10; show(); };
 icon(); show();
 return { svg: svg, state: st, seek: function (x) { t = x; show(); } };
};
H.ease = function (x) { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); };
H.phase = function (t, a, b) { return H.ease((t - a) / (b - a)); };
H.num = function (v, d) { return (v < 0 ? '−' : '') + Math.abs(v).toLocaleString('en-AU', { maximumFractionDigits: d == null ? 0 : d, minimumFractionDigits: d == null ? 0 : d }); };
});
/* Chip-firing engine for the OPAC-007 reader's pictures (read/opac-007.html).
   Adds H.CF: a simulator for labeled chip-firing on the line (any numbers of left edges,
   self-loops and right edges per site), a board that draws chips, an interactive game,
   a step-by-step replay, bar charts and a firing-order poset viewer.
   Everything moves only when pressed. Drawn by this site. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s;
var CF = H.CF = {};
CF.D = window.OPAC07 || {};
/* a poset from the data file, with cover pairs unpacked */
CF.poset = function (name) {
 var d = (CF.D.posets || {})[name]; if (!d) return null;
 if (!d._p) { var c = []; for (var i = 0; i < d.cover.length; i += 2) c.push([d.cover[i], d.cover[i + 1]]); d._p = { moves: d.moves, cover: c, n: d.n, states: d.states }; }
 return d._p;
};
/* figures inside the paper: H.FIG[key](el) draws into <div class="pfig-art" data-fig="key"> once the page loads */
H.FIG = H.FIG || {};
var uid = 0;

/* ---------- graphs: deg(k) = [left edges, self-loops, right edges] ---------- */
CF.LINE = function () { return [1, 0, 1]; };
CF.multi = function (r) { return function () { return [r, 0, r]; }; };
CF.loops0 = function (sl) { return function (k) { return [1, k === 0 ? sl : 0, 1]; }; };
CF.loopAll = function (r) { r = r || 1; return function () { return [r, r, r]; }; };
CF.expo = function (t) {
 return function (k) {
  var a = Math.abs(k), L, R;
  if (k > 0) { L = k - 1 <= t ? Math.pow(2, t - (k - 1)) : 1; R = k <= t ? Math.pow(2, t - k) : 1; }
  else if (k < 0) { L = a <= t ? Math.pow(2, t - a) : 1; R = a - 1 <= t ? Math.pow(2, t - (a - 1)) : 1; }
  else { L = R = Math.pow(2, t); }
  return [L, 0, R];
 };
};
function need(deg, k) { var d = deg(k); return d[0] + d[1] + d[2]; }
CF.need = need;

/* ---------- states: {site: [labels in increasing order]} ---------- */
function num(a, b) { return a - b; }
CF.copy = function (st) { var o = {}; for (var k in st) o[k] = st[k].slice(); return o; };
CF.start = function (labels, site) { var o = {}; o[site || 0] = labels.slice().sort(num); return o; };
CF.sites = function (st) { return Object.keys(st).map(Number).filter(function (k) { return st[k].length; }).sort(num); };
CF.firable = function (st, deg) { return CF.sites(st).filter(function (k) { return st[k].length >= need(deg, k); }); };
/* fire the chosen chips at site k: smallest L go left, largest R go right, the rest stay */
CF.fire = function (st, k, chosen, deg) {
 var d = deg(k), ch = chosen.slice().sort(num), o = CF.copy(st);
 var left = ch.slice(0, d[0]), right = ch.slice(d[0] + d[1]);
 var rest = o[k].slice();
 left.concat(right).forEach(function (c) { rest.splice(rest.indexOf(c), 1); });
 o[k] = rest;
 o[k - 1] = (o[k - 1] || []).concat(left).sort(num);
 o[k + 1] = (o[k + 1] || []).concat(right).sort(num);
 for (var q in o) if (!o[q].length) delete o[q];
 return o;
};
CF.rng = function (seed) { seed = seed >>> 0 || 1; return function () { seed = (seed + 0x6D2B79F5) | 0; var t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; };
function sample(arr, m, rnd) { var a = arr.slice(), out = []; for (var i = 0; i < m; i++) { var j = Math.floor(rnd() * a.length); out.push(a.splice(j, 1)[0]); } return out; }
CF.sample = sample;
/* one random legal move, or null */
CF.randomMove = function (st, deg, rnd) {
 var f = CF.firable(st, deg); if (!f.length) return null;
 var k = f[Math.floor(rnd() * f.length)];
 return { site: k, chosen: sample(st[k], need(deg, k), rnd).sort(num), present: st[k].length };
};
/* run to the end; returns {final, log:[{site, chosen, present, before}]} */
CF.run = function (st, deg, rnd, keepStates) {
 var log = [], guard = 0;
 for (;;) {
  var mv = CF.randomMove(st, deg, rnd); if (!mv || ++guard > 20000) break;
  if (keepStates) mv.before = st;
  st = CF.fire(st, mv.site, mv.chosen, deg); log.push(mv);
 }
 return { final: st, log: log };
};
/* flat list of labels left to right; weakly sorted if non-decreasing */
CF.flat = function (st) { var out = []; CF.sites(st).forEach(function (k) { out = out.concat(st[k]); }); return out; };
CF.sorted = function (st) { var f = CF.flat(st); for (var i = 1; i < f.length; i++) if (f[i] < f[i - 1]) return false; return true; };
CF.key = function (st) { return CF.sites(st).map(function (k) { return k + ':' + st[k].join(','); }).join(' '); };
/* first pair out of order, for messages */
CF.disorder = function (st) {
 var pos = {}; CF.sites(st).forEach(function (k) { st[k].forEach(function (c) { pos[c] = k; }); });
 var labs = Object.keys(pos).map(Number).sort(num);
 for (var i = 0; i < labs.length; i++) for (var j = i + 1; j < labs.length; j++) if (pos[labs[i]] > pos[labs[j]]) return [labs[i], labs[j], pos[labs[i]], pos[labs[j]]];
 return null;
};
/* the moves of a log at each site, numbered from the end: name[t] = [site, j] (j = 1 for the last) */
CF.namesFromEnd = function (log) {
 var count = {}, seen = {}, out = [];
 log.forEach(function (m) { count[m.site] = (count[m.site] || 0) + 1; });
 log.forEach(function (m, t) { seen[m.site] = (seen[m.site] || 0) + 1; out[t] = [m.site, count[m.site] - seen[m.site] + 1]; });
 return out;
};
CF.minus = function (v) { return v < 0 ? '−' + (-v) : String(v); };
CF.labels = function (n, signed) { /* 1..n, or -m..-1,1..m when signed and n even */
 var out = [], i;
 if (signed && n % 2 === 0) { for (i = -n / 2; i <= n / 2; i++) if (i) out.push(i); return out; }
 for (i = 1; i <= n; i++) out.push(i);
 return out;
};

/* ---------- colours: small labels orange, large labels blue ---------- */
function mix(a, b, t) { var A = parseInt(a.slice(1), 16), B = parseInt(b.slice(1), 16), o = '#'; [16, 8, 0].forEach(function (sh) { var x = Math.round(((A >> sh) & 255) * (1 - t) + ((B >> sh) & 255) * t); o += ('0' + x.toString(16)).slice(-2); }); return o; }
CF.fillOf = function (t) { return t < 0.5 ? mix('#ffedd5', '#f4f1ea', t * 2) : mix('#f4f1ea', '#e0e7ff', t * 2 - 1); };
CF.strokeOf = function (t) { return t < 0.5 ? mix('#ea580c', '#8a8378', t * 2) : mix('#8a8378', '#2f3bff', t * 2 - 1); };
var PAIRS = ['#ea580c', '#b45309', '#0f766e', '#2563eb', '#7c3aed', '#be123c', '#15803d', '#2f3bff', '#a21caf', '#0891b2'];
CF.groupColour = function (g) { return PAIRS[((g % PAIRS.length) + PAIRS.length) % PAIRS.length]; };

/* ---------- the board ----------
   opts: lo, hi (sites shown), w, h, r (chip radius), onSite(k), onChip(k, label), colourOf(label) -> [fill, stroke],
         label(label) -> text, siteName(k) -> text. Returns {svg, draw(state, hl)} where
   hl = {site, chips: {label: true}, ok: {site: true}, cap: html}. Chips glide between sites. */
CF.board = function (el, opts) {
 var lo = opts.lo, hi = opts.hi, nS = hi - lo + 1;
 var r = opts.r || 11, cw = Math.max(2 * r + 8, opts.cw || 0);
 var w = opts.w || Math.max(300, nS * cw + 20), hh = opts.h || 200;
 cw = (w - 20) / nS;
 var base = hh - 26;
 var svg = H.svgBox(el, w, hh, (typeof opts.label === 'string' && opts.label) || opts.aria || 'Chips on a number line');
 svg.classList.add('cf-board');
 var gSites = s('g', {}, svg), gChips = s('g', {}, svg);
 var X = function (k) { return 10 + (k - lo + 0.5) * cw; };
 var sitesEls = {};
 for (var k = lo; k <= hi; k++) (function (k) {
  var g = s('g', { 'class': 'cf-site' }, gSites);
  s('rect', { x: X(k) - cw / 2 + 2, y: 6, width: cw - 4, height: base - 2, rx: 8, 'class': 'cf-col' }, g);
  s('line', { x1: X(k) - cw / 2 + 4, y1: base + 3, x2: X(k) + cw / 2 - 4, y2: base + 3, 'class': 'cf-base' }, g);
  H.text(g, X(k), hh - 8, opts.siteName ? opts.siteName(k) : CF.minus(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
  if (opts.onSite) {
   g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', 'Site ' + CF.minus(k));
   g.addEventListener('click', function (e) { if (!e.target.closest('.cf-chip')) opts.onSite(k); });
   g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); opts.onSite(k); } });
  }
  sitesEls[k] = g;
 })(k);
 var chipEls = {};
 function chip(label) {
  if (chipEls[label]) return chipEls[label];
  var g = s('g', { 'class': 'cf-chip' }, gChips);
  var c = opts.colourOf ? opts.colourOf(label) : ['#f4f1ea', '#8a8378'];
  s('circle', { cx: 0, cy: 0, r: r, fill: c[0], stroke: c[1], 'stroke-width': 1.6 }, g);
  var t = H.text(g, 0, r * 0.38, typeof opts.label === 'function' ? opts.label(label) : (opts.chipText ? opts.chipText(label) : CF.minus(label)), 'cf-num');
  t.style.fontSize = (r > 10 ? 12 : 10) + 'px';
  if (opts.onChip) {
   g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', 'Chip ' + CF.minus(label));
   g.addEventListener('click', function () { var k = g.__site; if (k != null) opts.onChip(k, label); });
   g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); var k = g.__site; if (k != null) opts.onChip(k, label); } });
  }
  chipEls[label] = g; return g;
 }
 function draw(st, hl) {
  hl = hl || {};
  for (var k = lo; k <= hi; k++) {
   var g = sitesEls[k];
   g.classList.toggle('on', hl.site === k);
   g.classList.toggle('ok', !!(hl.ok && hl.ok[k]));
  }
  var shown = {};
  Object.keys(st).forEach(function (kk) {
   var k = +kk, arr = st[k].slice().sort(num), n = arr.length;
   var step = Math.min(2 * r + 2, (base - 14) / Math.max(1, n));
   arr.forEach(function (c, i) {
    var g = chip(c); shown[c] = 1; g.__site = k;
    var x = X(Math.max(lo, Math.min(hi, k))), y = base - r - 2 - i * step;
    g.style.transform = 'translate(' + x.toFixed(1) + 'px,' + y.toFixed(1) + 'px)';
    g.classList.toggle('pick', !!(hl.chips && hl.chips[c]));
    g.classList.toggle('dim', !!(hl.dim && hl.dim[c]));
    g.style.display = '';
   });
  });
  for (var c in chipEls) if (!shown[c]) chipEls[c].style.display = 'none';
 }
 return { svg: svg, draw: draw, X: X, base: base, cw: cw, w: w, h: hh, clear: function () { for (var c in chipEls) { chipEls[c].remove(); delete chipEls[c]; } } };
};
/* colour helper for a set of labels */
CF.rangeColour = function (labels) {
 var lo = Math.min.apply(null, labels), hi = Math.max.apply(null, labels);
 return function (c) { var t = hi === lo ? 0.5 : (c - lo) / (hi - lo); return [CF.fillOf(t), CF.strokeOf(t)]; };
};
CF.pairColour = function (labels, size) {
 var lo = Math.min.apply(null, labels);
 return function (c) { var g = Math.floor((c - lo) / size); var col = CF.groupColour(g); return ['#fff', col]; };
};
CF.siteRange = function (n, deg) { /* a generous window for the final configuration */
 var fin = CF.run(CF.start(CF.labels(n)), deg, CF.rng(5)).final, ks = CF.sites(fin);
 return [Math.min(-1, ks[0]) - 0, Math.max(1, ks[ks.length - 1])];
};

/* ---------- small UI pieces ---------- */
CF.btn = function (bar, label, fn, cls) { var b = h('button', { type: 'button', 'class': 'btn' + (cls ? ' ' + cls : '') }, label); b.onclick = fn; bar.appendChild(b); return b; };
CF.bar = function (el) { var b = h('div', { 'class': 'vbar' }); el.appendChild(b); return b; };
CF.cap = function (el, html) { var p = h('p', { 'class': 'vcap' }, html || ''); el.appendChild(p); if (html) H.math(p); return p; };
CF.set = function (node, html) { node.innerHTML = html; H.math(node); };
CF.wait = function (ms) { return H.sleep(ms); };

/* ---------- the interactive game ----------
   opts: deg, ns: [n choices], n, signed (labels -m..m), lo, hi, sort: 'strict' | 'weak',
         colour: 'range' | 'pairs', groupSize, intro (html), init(n) -> state (optional), extra(state) -> html */
CF.game = function (el, opts) {
 var deg = opts.deg, n = opts.n || opts.ns[0], st, hist, pickSite = null, pick = {}, endings = {}, rnd = CF.rng(opts.seed || 7);
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 if (opts.ns && opts.ns.length > 1) H.seg(top, 'Number of chips', opts.ns.map(function (v) { return [v, v + ' chips']; }), n, function (v) { n = v; endings = {}; build(); });
 var holder = h('div', { 'class': 'cf-holder' }); el.appendChild(holder);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bRand = CF.btn(bar, 'Random move', function () { H.token(); random(); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 var bUndo = CF.btn(bar, 'Undo', function () { H.token(); if (hist.length > 1) { hist.pop(); st = hist[hist.length - 1]; pickSite = null; pick = {}; show(); } });
 CF.btn(bar, 'Start again', function () { H.token(); build(); });
 var foot = CF.cap(el, '');
 var board;
 function labs() { return opts.init ? CF.flat(opts.init(n)) : CF.labels(n, opts.signed); }
 function build() {
  holder.innerHTML = '';
  var L = labs(), r = opts.range ? opts.range(n) : null;
  var lo = r ? r[0] : opts.lo, hi = r ? r[1] : opts.hi;
  board = CF.board(holder, { lo: lo, hi: hi, w: opts.w || 340, h: opts.h || (n > 8 ? 230 : 190), r: n > 10 ? 10 : 11,
   colourOf: opts.colour === 'pairs' ? CF.pairColour(L, opts.groupSize || 2) : CF.rangeColour(L),
   onSite: tapSite, onChip: tapChip, label: 'Chip-firing game with ' + n + ' chips' });
  st = opts.init ? opts.init(n) : CF.start(L, 0); hist = [st]; pickSite = null; pick = {};
  show();
 }
 function moveNow(k, chosen) {
  st = CF.fire(st, k, chosen, deg); hist.push(st); pickSite = null; pick = {}; show(k);
 }
 function tapSite(k) {
  H.token();
  var d = need(deg, k), here = st[k] || [];
  if (here.length < d) { CF.set(cap, 'Site ' + CF.minus(k) + ' has ' + here.length + ' chip' + (here.length === 1 ? '' : 's') + '. A site needs ' + d + ' to fire.'); return; }
  if (here.length === d) { moveNow(k, here.slice()); return; }
  pickSite = k; pick = {}; show();
 }
 function tapChip(k, c) {
  H.token();
  if (pickSite !== k) { tapSite(k); if (pickSite !== k) return; }
  if (pick[c]) delete pick[c]; else pick[c] = 1;
  var chosen = Object.keys(pick).map(Number);
  if (chosen.length === need(deg, k)) { moveNow(k, chosen); return; }
  show();
 }
 function random() {
  var mv = CF.randomMove(st, deg, rnd); if (!mv) return false;
  moveNow(mv.site, mv.chosen); return true;
 }
 play.onclick = async function () {
  var t = H.token();
  while (CF.firable(st, deg).length) { if (!H.alive(t, el)) return; random(); await H.sleep(n > 8 ? 220 : 420); }
 };
 function show(last) {
  var f = CF.firable(st, deg), ok = {};
  f.forEach(function (k) { ok[k] = 1; });
  board.draw(st, { site: pickSite, chips: pick, ok: ok });
  bUndo.disabled = hist.length < 2;
  bRand.disabled = !f.length;
  var moves = hist.length - 1;
  if (!f.length) {
   var key = CF.key(st), isNew = !endings[key]; endings[key] = 1;
   var nE = Object.keys(endings).length, sorted = CF.sorted(st), bad = CF.disorder(st);
   CF.set(cap, '<b>Finished</b> after ' + moves + ' moves. ' + (sorted ? (opts.sort === 'weak' ? 'The chips are <b>weakly sorted</b>: no chip is to the right of a bigger one.' : 'The chips are <b>sorted</b>.') : '<b>Not sorted</b>: chip ' + CF.minus(bad[0]) + ' is to the right of chip ' + CF.minus(bad[1]) + '.'));
   CF.set(foot, 'Different endings you have reached with ' + n + ' chips: <b>' + nE + '</b>' + (isNew && nE > 1 ? ' (a new one!)' : '') + '. Press <b>Start again</b> and make different choices.' + (opts.extra ? ' ' + opts.extra(n, nE) : ''));
  } else if (pickSite != null) {
   var d = need(deg, pickSite), got = Object.keys(pick).length;
   CF.set(cap, 'Site ' + CF.minus(pickSite) + ' has ' + (st[pickSite] || []).length + ' chips: tap ' + d + ' of them to fire (' + got + ' chosen). ' + (opts.ruleText ? opts.ruleText.charAt(0).toUpperCase() + opts.ruleText.slice(1) + '.' : ''));
  } else {
   CF.set(cap, (moves ? moves + ' move' + (moves === 1 ? '' : 's') + ' so far. ' : (opts.intro || '')) + ' Tap a highlighted site to fire it' + (opts.ruleText ? ' (' + opts.ruleText + ')' : '') + '.');
   CF.set(foot, '');
  }
 }
 build();
 return { get state() { return st; } };
};

/* ---------- a replay of given frames ----------
   frames: [{state, cap, hl}], opts like board. Prev / Next / Play. */
CF.replay = function (el, frames, opts) {
 var i = 0;
 var board = CF.board(el, opts);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bPrev = CF.btn(bar, 'Back', function () { H.token(); go(i - 1); });
 var bNext = CF.btn(bar, 'Next move', function () { H.token(); go(i + 1); }, 'primary');
 var play = H.playButton(opts.playLabel || 'Play'); bar.appendChild(play);
 var counter = h('span', { 'class': 'cf-count' }); bar.appendChild(counter);
 function go(j) {
  i = Math.max(0, Math.min(frames.length - 1, j));
  var f = frames[i];
  board.draw(f.state, f.hl || {});
  CF.set(cap, f.cap || '');
  bPrev.disabled = i === 0; bNext.disabled = i === frames.length - 1;
  counter.textContent = (i + 1) + ' / ' + frames.length;
  if (opts.onFrame) opts.onFrame(i, f);
 }
 play.onclick = async function () { var t = H.token(); if (i === frames.length - 1) go(0); while (i < frames.length - 1) { await H.sleep(opts.speed || 900); if (!H.alive(t, el)) return; go(i + 1); } };
 go(0);
 return { go: go, board: board };
};
/* frames from a log of moves (each move highlights the chips that fire) */
CF.framesFrom = function (start, log, deg, capOf) {
 var st = start, out = [{ state: st, cap: capOf ? capOf(-1, null, st) : 'The start.' }];
 log.forEach(function (m, t) {
  var ch = {}; m.chosen.forEach(function (c) { ch[c] = 1; });
  out.push({ state: st, hl: { site: m.site, chips: ch }, cap: capOf ? capOf(t, m, st, true) : '' });
  st = CF.fire(st, m.site, m.chosen, deg);
  out.push({ state: st, cap: capOf ? capOf(t, m, st, false) : '' });
 });
 return out;
};

/* ---------- bar charts ----------
   data: [{x: label, v: value, hot: bool, note: text}], opts: w, h, title, fmt, ylog */
CF.bars = function (el, data, opts) {
 opts = opts || {};
 var w = opts.w || 340, hh = opts.h || 190, pad = 30;
 var svg = H.svgBox(el, w, hh, opts.label || 'Bar chart');
 var vmax = Math.max.apply(null, data.map(function (d) { return d.v; })) || 1;
 var tr = opts.ylog ? function (v) { return v > 0 ? Math.log10(v) + 1 : 0; } : function (v) { return v; };
 var tmax = tr(vmax);
 var bw = (w - pad - 10) / data.length;
 var rects = [];
 H.line(svg, pad, hh - 22, w - 6, hh - 22, 'axis');
 data.forEach(function (d, i) {
  var x = pad + i * bw + bw * 0.15, bh = (hh - 50) * tr(d.v) / tmax;
  var g = s('g', { 'class': 'cf-barg' + (d.hot ? ' hot' : '') }, svg);
  var rc = s('rect', { x: x, y: hh - 22 - bh, width: bw * 0.7, height: Math.max(0, bh), rx: 3, 'class': 'cf-bar' }, g);
  H.text(g, x + bw * 0.35, hh - 8, String(d.x), 'lab small');
  var tv = H.text(g, x + bw * 0.35, hh - 26 - bh, opts.fmt ? opts.fmt(d.v) : H.num(d.v), 'lab small cf-val');
  rects.push({ rc: rc, tv: tv, bh: bh, y: hh - 22 - bh });
  if (d.note && opts.onPick) { g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', d.x + ': ' + d.v); g.style.cursor = 'pointer'; g.addEventListener('click', function () { opts.onPick(d, i); }); }
 });
 if (opts.yl) H.text(svg, 4, 12, opts.yl, 'lab small', 'start');
 return {
  svg: svg,
  grow: async function () { var t = H.token(); rects.forEach(function (r) { r.rc.setAttribute('height', 0); r.rc.setAttribute('y', hh - 22); r.tv.style.opacity = 0; }); for (var i = 0; i < rects.length; i++) { await H.sleep(260); if (!H.alive(t, el)) return; var r = rects[i]; r.rc.setAttribute('height', Math.max(0, r.bh)); r.rc.setAttribute('y', r.y); r.tv.style.opacity = 1; } }
 };
};

/* ---------- firing-order posets ----------
   P = {moves: [[site, j], ...], cover: [[a, b], ...]} with a before b. Layout: column = site,
   height = longest chain of later moves below it (the very last moves at the bottom). */
CF.layout = function (P) {
 var M = P.moves.length, succ = [], pred = [], i;
 for (i = 0; i < M; i++) { succ.push([]); pred.push([]); }
 P.cover.forEach(function (e) { succ[e[0]].push(e[1]); pred[e[1]].push(e[0]); });
 var ht = new Array(M).fill(-1);
 function H_(a) { if (ht[a] >= 0) return ht[a]; var v = 0; succ[a].forEach(function (b) { v = Math.max(v, H_(b) + 1); }); return (ht[a] = v); }
 for (i = 0; i < M; i++) H_(i);
 var sites = P.moves.map(function (m) { return m[0]; });
 return { M: M, succ: succ, pred: pred, ht: ht, lo: Math.min.apply(null, sites), hi: Math.max.apply(null, sites), top: Math.max.apply(null, ht) };
};
function closure(start, nbr) { var seen = {}, st = [start]; while (st.length) { var a = st.pop(); nbr[a].forEach(function (b) { if (!seen[b]) { seen[b] = 1; st.push(b); } }); } return seen; }
CF.closure = closure;
/* draw a poset; opts: w, h, m (diamond size to outline, or 0), labels ('kj' | 'xy' | none), onPick, heat: [values], tapToTrace */
CF.posetView = function (el, P, opts) {
 opts = opts || {};
 var Lo = CF.layout(P), M = Lo.M;
 var w = opts.w || 340, nS = Lo.hi - Lo.lo + 1, colW = (w - 24) / nS;
 var rowH = opts.rowH || Math.max(9, Math.min(26, (opts.maxH || 360) / (Lo.top + 1)));
 var hh = opts.h || Math.round((Lo.top + 1) * rowH + 30);
 var svg = H.svgBox(el, w, hh, opts.label || 'Hasse diagram of the firing order');
 svg.classList.add('cf-poset');
 var X = function (a) { return 12 + (P.moves[a][0] - Lo.lo + 0.5) * colW; };
 var Y = function (a) { return hh - 16 - Lo.ht[a] * rowH; };
 var m = opts.m || 0;
 function inDiamond(a) { if (!m) return false; var k = P.moves[a][0], j = P.moves[a][1]; var x = k >= 0 ? k + j - 1 : j - 1, y = k >= 0 ? j - 1 : -k + j - 1; return x <= m - 1 && y <= m - 1; }
 CF.xyOf = function (a) { var k = P.moves[a][0], j = P.moves[a][1]; return k >= 0 ? [k + j - 1, j - 1] : [j - 1, -k + j - 1]; };
 var gE = s('g', {}, svg), gN = s('g', {}, svg), edges = [], nodes = [];
 P.cover.forEach(function (e) { var a = e[0], b = e[1]; var ln = H.line(gE, X(a), Y(a), X(b), Y(b), 'cf-edge' + (inDiamond(a) && inDiamond(b) ? ' dia' : '')); edges.push({ a: a, b: b, el: ln }); });
 var r = Math.max(2.5, Math.min(7, colW * 0.28, rowH * 0.32));
 for (var a = 0; a < M; a++) (function (a) {
  var g = s('g', { 'class': 'cf-node' + (inDiamond(a) ? ' dia' : '') }, gN);
  var c = s('circle', { cx: X(a), cy: Y(a), r: r }, g);
  if (opts.heat) { var v = opts.heat[a]; c.setAttribute('class', 'heat h' + Math.min(4, v)); }
  if (opts.labels === 'kj' && r >= 6) { var t = H.text(g, X(a), Y(a) + 3.2, CF.minus(P.moves[a][0]), 'cf-tiny'); t.style.fontSize = '8px'; }
  if (opts.onPick || opts.trace !== false) {
   g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', 'Move ' + CF.minus(P.moves[a][0]) + ' sub ' + P.moves[a][1]);
   g.style.cursor = 'pointer';
   var fn = function () { pick(a); };
   g.addEventListener('click', fn);
   g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
  }
  nodes.push(g);
 })(a);
 /* site numbers under the columns */
 for (var k = Lo.lo; k <= Lo.hi; k++) if (nS < 24 || k % 2 === 0) H.text(svg, 12 + (k - Lo.lo + 0.5) * colW, hh - 2, CF.minus(k), 'lab small');
 var current = null;
 function pick(a) {
  current = a;
  var before = closure(a, Lo.pred), after = closure(a, Lo.succ);
  nodes.forEach(function (g, i) { g.classList.toggle('on', i === a); g.classList.toggle('before', !!before[i]); g.classList.toggle('after', !!after[i]); });
  edges.forEach(function (e) { e.el.classList.toggle('hot', (e.a === a || before[e.a]) && (e.b === a || before[e.b]) || (e.a === a || after[e.a]) && (e.b === a || after[e.b])); });
  if (opts.onPick) opts.onPick(a, Object.keys(before).length, Object.keys(after).length);
 }
 return { svg: svg, pick: pick, layout: Lo, nodes: nodes, X: X, Y: Y, inDiamond: inDiamond };
};
/* a sentence about a picked move */
CF.moveText = function (P, a, nb, na) {
 var k = P.moves[a][0], j = P.moves[a][1];
 return 'Move $' + (k < 0 ? '(' + k + ')' : k) + '_{' + j + '}$: the ' + (j === 1 ? 'last' : CF.ord(j) + ' to last') + ' firing at site ' + CF.minus(k) + '. <b>' + nb + '</b> move' + (nb === 1 ? '' : 's') + ' must come before it (green) and <b>' + na + '</b> after it (blue), in every run.';
};
CF.ord = function (j) { var s2 = ['th', 'st', 'nd', 'rd'], v = j % 100; return j + (s2[(v - 20) % 10] || s2[v] || s2[0]); };
});
/* OPAC-007 reader pictures, part 1: the film, the two games, the firing-order posets,
   and the pictures for Section 3.2 (OPAC-007 itself). Drawn by this site. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, CF = H.CF;
function range(a, b) { var o = []; for (var i = a; i <= b; i++) o.push(i); return o; }
function legend(el, items) { var p = h('p', { 'class': 'cf-legend' }, items.map(function (it) { return '<span><i style="background:' + it[0] + '"></i>' + it[1] + '</span>'; }).join('')); el.appendChild(p); return p; }

/* ---------- film-intro: the four-chip game, then the two-chip game ---------- */
VIZ['film-intro'] = function (el) {
 var labels = range(1, 8), col = CF.rangeColour(labels);
 var lo = -4, hi = 4, w = 340, hh = 236, r = 11, cw = (w - 20) / (hi - lo + 1), base = hh - 30;
 var X = function (k) { return 10 + (k - lo + 0.5) * cw; };
 var S0 = CF.start(labels);
 var log4 = CF.run(S0, CF.multi(2), CF.rng(11)).log, log2 = CF.run(S0, CF.LINE, CF.rng(3)).log;
 /* segments: [t0, t1, from, to, move or null, kind] */
 var segs = [], t = 4, st = S0;
 segs.push([0, 4, S0, S0, null]);
 log4.forEach(function (m) { var nx = CF.fire(st, m.site, m.chosen, CF.multi(2)); segs.push([t, t + 3.2, st, nx, m]); st = nx; t += 3.2; });
 var end4 = st;
 segs.push([t, 27, end4, end4, null, 'pairs']);
 segs.push([27, 30, end4, S0, null, 'back']);
 st = S0; t = 30;
 var step2 = 24 / log2.length;
 log2.forEach(function (m) { var nx = CF.fire(st, m.site, m.chosen, CF.LINE); segs.push([t, t + step2, st, nx, m]); st = nx; t += step2; });
 segs.push([t, 60, st, st, null, 'sorted']);
 function pos(state) {
  var p = {};
  Object.keys(state).forEach(function (k) {
   var arr = state[k], step = Math.min(2 * r + 2, (base - 20) / Math.max(1, arr.length));
   arr.forEach(function (c, i) { p[c] = [X(+k), base - r - 2 - i * step]; });
  });
  return p;
 }
 H.film(el, {
  w: w, h: hh, dur: 60, label: 'Animation: eight numbered chips play the four-chip game, then the two-chip game, and end sorted',
  intro: 'Press play: a one-minute film of the two games this paper is about.',
  caps: [
   [0, 'Eight numbered chips start together at site 0 of a number line. This is the game of OPAC-007.'],
   [4, 'One move: pick any <b>four</b> chips on the same site. The two smallest step one site left, the two largest one site right.'],
   [10.5, 'The choices here are random. Different choices lead through different positions on the way...'],
   [16, '...but when the number of chips is a multiple of 4, the game always stops in the same place.'],
   [21, 'Finished: chips 1, 2 at site −2; 3, 4 at −1; 5, 6 at 1; 7, 8 at 2. No chip is to the right of a bigger one: <b>weakly sorted</b>.'],
   [27, 'The older two-chip game: a move takes <b>two</b> chips on a site. The smaller steps left, the larger steps right.'],
   [35, 'With eight chips it always takes ' + log2.length + ' moves, whatever you choose, and each move only touches two chips.'],
   [54, 'It ends with one chip on each site from −4 to 4 except 0, in order 1 to 8: <b>sorted</b>. This paper explains why both games always sort themselves.']
  ],
  setup: function (svg) {
   for (var k = lo; k <= hi; k++) {
    H.line(svg, X(k) - cw / 2 + 4, base + 3, X(k) + cw / 2 - 4, base + 3, 'cf-base');
    H.text(svg, X(k), hh - 12, CF.minus(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
   }
   var title = H.text(svg, w / 2, 16, '', 'lab'); title.style.fontWeight = '600';
   var gBr = s('g', {}, svg), chips = {};
   labels.forEach(function (c) {
    var g = s('g', {}, svg), cc = col(c);
    var ci = s('circle', { cx: 0, cy: 0, r: r, fill: cc[0], stroke: cc[1], 'stroke-width': 1.6 }, g);
    H.text(g, 0, 4.2, String(c), 'cf-num');
    chips[c] = { g: g, ci: ci, stroke: cc[1] };
   });
   return { chips: chips, title: title, gBr: gBr };
  },
  draw: function (S, tt) {
   var sg = segs[segs.length - 1];
   for (var i = 0; i < segs.length; i++) if (tt >= segs[i][0] && tt < segs[i][1]) { sg = segs[i]; break; }
   var dur = sg[1] - sg[0], u = (tt - sg[0]) / dur, a = pos(sg[2]), b = pos(sg[3]), m = sg[4];
   var glide = m ? H.phase(u, 0.38, 0.82) : (sg[5] === 'back' ? H.phase(u, 0.1, 0.9) : 0);
   var picked = {};
   if (m && u < 0.85) m.chosen.forEach(function (c) { picked[c] = 1; });
   labels.forEach(function (c) {
    var p = a[c], q = b[c], x = p[0] + (q[0] - p[0]) * glide, y = p[1] + (q[1] - p[1]) * glide;
    if (m && glide > 0 && glide < 1 && p[0] !== q[0]) y -= 16 * Math.sin(Math.PI * glide);
    S.chips[c].g.setAttribute('transform', 'translate(' + x.toFixed(1) + ',' + y.toFixed(1) + ')');
    S.chips[c].ci.setAttribute('stroke', picked[c] ? '#111216' : S.chips[c].stroke);
    S.chips[c].ci.setAttribute('stroke-width', picked[c] ? 3.2 : 1.6);
   });
   S.title.textContent = tt < 27 ? 'Four-chip game (OPAC-007)' : 'Two-chip game';
   H.clear(S.gBr);
   if (sg[5] === 'pairs' && u > 0.1) [-2, -1, 1, 2].forEach(function (k) { var y = base - 2 * (2 * r + 2) - 6; H.line(S.gBr, X(k) - 13, y, X(k) + 13, y, 'cf-edge red'); });
  }
 });
};

/* ---------- the two games ---------- */
VIZ.sandbox2 = function (el) {
 var E = {}; (CF.D.endings2 || []).forEach(function (e) { E[e[0]] = e[1]; });
 CF.game(el, {
  deg: CF.LINE, ns: [6, 4, 8, 5, 7], n: 6, sort: 'strict', colour: 'range', w: 340,
  range: function (n) { var m = Math.ceil(n / 2); return [-m, m]; },
  ruleText: 'the smaller chip steps left, the larger steps right',
  intro: 'All the chips start at site 0. A site with 2 or more chips can fire.',
  extra: function (n) { return E[n] != null ? 'A computer search of every possible game finds <b>' + E[n] + '</b> possible ending' + (E[n] === 1 ? '' : 's') + ' with ' + n + ' chips.' : ''; }
 });
};
VIZ.sandbox4 = function (el) {
 var E = {}; (CF.D.endings4 || []).forEach(function (e) { E[e[0]] = e[1]; });
 CF.game(el, {
  deg: CF.multi(2), ns: [8, 12, 4, 6, 10], n: 8, sort: 'weak', colour: 'pairs', groupSize: 2, w: 340,
  range: function (n) { var m = Math.ceil(n / 4); return [-m, m]; },
  ruleText: 'the two smallest step left, the two largest step right',
  intro: 'This is OPAC-007’s game. All the chips start at site 0; a site with 4 or more chips can fire. Chips of the same colour form a pair.',
  extra: function (n) { return E[n] != null ? 'A computer search of every possible game finds <b>' + H.num(E[n]) + '</b> possible ending' + (E[n] === 1 ? '' : 's') + ' with ' + n + ' chips' + (n % 4 === 0 ? ', as OPAC-007 predicts for a multiple of 4.' : '; ' + n + ' is not a multiple of 4.') : ''; }
 });
};

/* ---------- firing-order posets ---------- */
var LEG = [['#111216', 'the diamond'], ['#ea580c', 'the move you tapped'], ['#16a34a', 'must come before it'], ['#2f3bff', 'must come after it']];
VIZ.poset = function (el) {
 var pair = 10, odd = false;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Number of chips', [[6, '6 / 7'], [8, '8 / 9'], [10, '10 / 11'], [12, '12 / 13']], pair, function (v) { pair = v; draw(); });
 H.seg(top, 'Even or odd', [[false, 'Even'], [true, 'Odd (one more)']], odd, function (v) { odd = v; draw(); });
 var holder = h('div'); el.appendChild(holder);
 legend(el, LEG);
 var cap = CF.cap(el, '');
 function draw() {
  var n = pair + (odd ? 1 : 0), P = CF.poset('line' + n), v;
  holder.innerHTML = '';
  v = CF.posetView(holder, P, { w: 340, maxH: 300, m: odd ? 0 : n / 2, label: 'Firing order poset for ' + n + ' chips',
   onPick: function (a, nb, na) { CF.set(cap, CF.moveText(P, a, nb, na) + (v.inDiamond(a) ? ' It is part of the diamond.' : '')); } });
  CF.set(cap, '<b>' + n + ' chips</b>: ' + P.moves.length + ' moves, worked out by searching all ' + H.num(P.states) + ' positions the game can reach. Each dot is one move; a line means the lower move must come after the upper one in every game. ' + (odd ? 'With an odd number of chips there is <b>no diamond</b> at the bottom: the last moves can happen in different orders. ' : 'The black diamond at the bottom is the part Lemma 2.6 is about. ') + 'Tap a dot.');
 }
 draw();
};
VIZ.bigposet = function (el) {
 var n = 20, wide = false, has21 = !!CF.poset('line21');
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 if (has21) H.seg(top, 'Number of chips', [[20, '20 chips'], [21, '21 chips']], n, function (v) { n = v; draw(); });
 var zb = CF.btn(top, 'Zoom in', function () { wide = !wide; zb.textContent = wide ? 'Zoom out' : 'Zoom in'; draw(); });
 var holder = h('div', { 'class': 'cf-scroll' }); el.appendChild(holder);
 legend(el, LEG);
 var cap = CF.cap(el, '');
 function draw() {
  var P = CF.poset('line' + n), v;
  holder.innerHTML = '';
  v = CF.posetView(holder, P, { w: wide ? 780 : 340, maxH: wide ? 760 : 380, m: n % 2 ? 0 : n / 2, label: 'Firing order poset for ' + n + ' chips',
   onPick: function (a, nb, na) { CF.set(cap, CF.moveText(P, a, nb, na)); } });
  if (wide) { v.svg.style.width = '780px'; v.svg.style.maxWidth = 'none'; }
  CF.set(cap, '<b>' + n + ' chips</b>: ' + P.moves.length + ' moves. This site found the order by searching all ' + H.num(P.states) + ' positions the game can reach. ' + (n % 2 ? 'Odd: no diamond at the bottom.' : 'Even: a 10 by 10 diamond of 100 moves at the bottom.') + ' Tap a dot to see what must come before and after it.');
 }
 draw();
};

/* ---------- Figure 3: the bottom of the poset for 10 chips ---------- */
CF.drawBottom = function (el, opts) {
 opts = opts || {};
 var m = 5, w = 340, dx = 30, dy = 23, hh = 40 + (2 * m - 1) * dy + 24;
 var svg = H.svgBox(el, w, hh, 'Bottom of the firing move poset for 10 chips: a 5 by 5 diamond with six extra edges');
 var X = function (p) { return w / 2 + (p[0] - p[1]) * dx; }, Y = function (p) { return hh - 22 - (p[0] + p[1]) * dy; };
 var nodes = [], x, y;
 for (x = 0; x < m; x++) for (y = 0; y < m; y++) nodes.push([x, y]);
 var extra = [[2, 5], [3, 5], [4, 5], [5, 4], [5, 3], [5, 2]];
 var gE = s('g', {}, svg), gN = s('g', {}, svg), out = { svg: svg, nodes: [] };
 nodes.forEach(function (p) {
  if (p[0] + 1 < m) H.line(gE, X(p), Y(p), X([p[0] + 1, p[1]]), Y([p[0] + 1, p[1]]), 'cf-edge dia');
  if (p[1] + 1 < m) H.line(gE, X(p), Y(p), X([p[0], p[1] + 1]), Y([p[0], p[1] + 1]), 'cf-edge dia');
 });
 extra.forEach(function (p) { var q = p[0] === 5 ? [4, p[1]] : [p[0], 4]; H.line(gE, X(p), Y(p), X(q), Y(q), 'cf-edge red'); });
 nodes.concat(extra).forEach(function (p) {
  var g = s('g', { 'class': 'cf-node' + (p[0] < m && p[1] < m ? ' dia' : '') }, gN);
  s('circle', { cx: X(p), cy: Y(p), r: 5 }, g);
  var k = p[0] - p[1], j = Math.min(p[0], p[1]) + 1;
  if (opts.names !== 'none') {
   var t = s('text', { x: X(p) + 7, y: Y(p) - 5, 'class': 'lab small', 'text-anchor': 'start' }, g);
   if (opts.names === 'xy') t.textContent = '(' + p[0] + ',' + p[1] + ')';
   else { t.textContent = CF.minus(k); var sub = s('tspan', { dy: '3', 'font-size': '8' }, t); sub.textContent = String(j); }
  }
  out.nodes.push({ p: p, g: g, k: k, j: j });
 });
 for (var k = -m; k <= m; k++) H.text(svg, w / 2 + k * dx, hh - 4, CF.minus(k), 'lab small');
 return out;
};
VIZ.bottom10 = function (el) {
 var names = 'kj', pick = null;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Labels', [['kj', 'Names $k_j$'], ['xy', 'Coordinates $(x,y)$'], ['none', 'No labels']], names, function (v) { names = v; draw(); });
 H.math(top);
 var holder = h('div'); el.appendChild(holder);
 var cap = CF.cap(el, '');
 function draw() {
  holder.innerHTML = '';
  var D = CF.drawBottom(holder, { names: names });
  D.nodes.forEach(function (nd) {
   nd.g.setAttribute('tabindex', '0'); nd.g.setAttribute('role', 'button'); nd.g.setAttribute('aria-label', 'Move at coordinates ' + nd.p.join(',')); nd.g.style.cursor = 'pointer';
   var fn = function () { pick = nd.p; mark(D); explain(nd); };
   nd.g.addEventListener('click', fn);
   nd.g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
  });
  if (pick) { mark(D); D.nodes.forEach(function (nd) { if (nd.p[0] === pick[0] && nd.p[1] === pick[1]) explain(nd); }); }
  else CF.set(cap, 'The bottom of the firing order for 10 chips ($m=5$): a 5 by 5 diamond (black) and six extra edges (orange). Columns are sites; the very last moves are at the bottom. Tap a dot.');
 }
 function mark(D) { D.nodes.forEach(function (nd) { var a = nd.p[0] === pick[0] && nd.p[1] === pick[1], up = (nd.p[0] === pick[0] + 1 && nd.p[1] === pick[1]) || (nd.p[0] === pick[0] && nd.p[1] === pick[1] + 1); nd.g.classList.toggle('on', a); nd.g.classList.toggle('before', up); }); }
 function explain(nd) {
  var p = nd.p, k = nd.k, j = nd.j, inD = p[0] < 5 && p[1] < 5;
  CF.set(cap, 'Coordinates $(' + p[0] + ',' + p[1] + ')$: site $x-y=' + k + '$, and it is the ' + (j === 1 ? 'last' : CF.ord(j) + ' to last') + ' move there, so its name is $' + (k < 0 ? '(' + k + ')' : k) + '_{' + j + '}$ (here $j=\\min(x,y)+1$). ' + (inD ? 'Lemma 2.6 says it happens <b>after</b> moves $(' + (p[0] + 1) + ',' + p[1] + ')$ and $(' + p[0] + ',' + (p[1] + 1) + ')$ (green, where they are drawn), with exactly 2 chips on its site.' : 'It lies just outside the diamond; the orange edge says the diamond move below it must wait for it.'));
 }
 draw();
};

/* ---------- Section 3.2: the four-chip game is the two-chip game doubled ---------- */
VIZ.divide = function (el) {
 var n = 8, seed = 4, log, i, topSt, botSt, topB, botB;
 var bar0 = h('div', { 'class': 'cf-top' }); el.appendChild(bar0);
 H.seg(bar0, 'Number of chips', [[8, '8 chips'], [12, '12 chips']], n, function (v) { n = v; build(); });
 var t1 = h('p', { 'class': 'vcap' }, '<b>Four-chip game</b> (OPAC-007): numbered chips'); el.appendChild(t1);
 var hTop = h('div'); el.appendChild(hTop);
 var t2 = h('p', { 'class': 'vcap' }, ''); el.appendChild(t2);
 var hBot = h('div'); el.appendChild(hBot);
 var tbl = h('div'); el.appendChild(tbl);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bNext = CF.btn(bar, 'Next move', function () { H.token(); step(); }, 'primary');
 var play = H.playButton('Play'); bar.appendChild(play);
 CF.btn(bar, 'New game', function () { H.token(); seed++; build(); });
 function build() {
  var L = range(1, n), m = n / 4;
  log = CF.run(CF.start(L), CF.multi(2), CF.rng(seed)).log; i = 0;
  topSt = CF.start(L); botSt = CF.start(range(1, n / 2));
  hTop.innerHTML = ''; hBot.innerHTML = '';
  topB = CF.board(hTop, { lo: -m, hi: m, w: 340, h: n > 8 ? 210 : 180, r: n > 8 ? 10 : 11, colourOf: CF.pairColour(L, 2), label: 'Four-chip game with ' + n + ' chips' });
  botB = CF.board(hBot, { lo: -m, hi: m, w: 340, h: n > 8 ? 150 : 120, r: 9, colourOf: function () { return ['#ecebe6', '#8a8378']; }, label: function () { return ''; }, siteName: CF.minus });
  CF.set(t2, '<b>Two-chip game</b> with ' + (n / 2) + ' plain chips: every pile is half the size');
  show(null);
 }
 function counts(st) { var o = []; for (var k = -n / 4; k <= n / 4; k++) o.push((st[k] || []).length); return o; }
 function show(mv) {
  topB.draw(topSt, mv ? { site: mv.site } : {}); botB.draw(botSt, mv ? { site: mv.site } : {});
  var a = counts(topSt), b = counts(botSt), sites = range(-n / 4, n / 4);
  tbl.innerHTML = '<table class="cf-tbl"><tr><th>site</th>' + sites.map(function (k) { return '<th>' + CF.minus(k) + '</th>'; }).join('') + '</tr><tr><td>four-chip pile</td>' + a.map(function (v) { return '<td>' + v + '</td>'; }).join('') + '</tr><tr><td>two-chip pile</td>' + b.map(function (v) { return '<td>' + v + '</td>'; }).join('') + '</tr></table>';
  var ok = a.every(function (v, j) { return v === 2 * b[j]; });
  if (!mv) CF.set(cap, 'Press <b>Next move</b>. Each time the four-chip game fires a site, the two-chip game fires the same site. Watch the table: the top pile is always exactly twice the bottom pile.');
  else CF.set(cap, 'Move ' + i + ' of ' + log.length + ': site ' + CF.minus(mv.site) + ' fires. On top it had ' + mv.present + ' chips and sends chips ' + mv.chosen.slice(0, 2).join(' and ') + ' left, ' + mv.chosen.slice(2).join(' and ') + ' right; below, the same site sends one chip each way. ' + (ok ? 'Top piles = 2 × bottom piles.' : '') + (i === log.length ? ' <b>Both games have stopped at the same moment</b>, after the same moves: so they have the same firing order, the same diamond, and the paper’s Section 2 proof carries over to pairs of chips.' : ''));
  bNext.disabled = i >= log.length;
 }
 function step() {
  if (i >= log.length) return false;
  var mv = log[i++];
  var here = botSt[mv.site] || [];
  topSt = CF.fire(topSt, mv.site, mv.chosen, CF.multi(2));
  botSt = CF.fire(botSt, mv.site, here.slice(0, 2), CF.LINE);
  show({ site: mv.site, chosen: mv.chosen, present: 2 * here.length });
  return true;
 }
 play.onclick = async function () { var t = H.token(); if (i >= log.length) build(); while (i < log.length) { await H.sleep(i ? 900 : 200); if (!H.alive(t, el)) return; step(); } };
 build();
};
VIZ.groups = function (el) {
 var g;
 function pairs(st) {
  var pos = {}; CF.sites(st).forEach(function (k) { st[k].forEach(function (c) { pos[c] = k; }); });
  var n = Object.keys(pos).length, rows = [], ok = true, last = -Infinity;
  for (var a = 1; a < n; a += 2) { var same = pos[a] === pos[a + 1]; if (!same || pos[a] <= last) ok = false; last = pos[a]; rows.push('{' + a + ',' + (a + 1) + '} → ' + (same ? 'site ' + CF.minus(pos[a]) : 'split')); }
  return rows.join('; ') + '. ' + (ok ? '<b>Each pair sits together on its own site, in order</b>, just as single chips do in the two-chip game.' : 'A pair is split.');
 }
 g = CF.game(el, {
  deg: CF.multi(2), ns: [8, 12], n: 8, sort: 'weak', colour: 'pairs', groupSize: 2, w: 340, seed: 21,
  range: function (n) { return [-n / 4, n / 4]; },
  ruleText: 'the two smallest go left, the two largest go right',
  intro: 'Chips of one colour form a pair: {1,2}, {3,4}, and so on. The proof treats each pair like one chip of the two-chip game.',
  extra: function () { return '<br>' + pairs(g.state); }
 });
};
VIZ.endings = function (el) {
 var logScale = false, E = CF.D.endings4 || [];
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Scale', [[false, 'Ordinary scale'], [true, 'Log scale']], logScale, function (v) { logScale = v; draw(); });
 var holder = h('div'); el.appendChild(holder);
 var bar = CF.bar(el), play = H.playButton('Grow the bars'); bar.appendChild(play);
 var B;
 CF.cap(el, 'How many different endings can the four-chip game reach? A computer tried every possible sequence of moves for each number of chips. Blue bars are multiples of 4: exactly <b>one</b> ending each, as OPAC-007 asked. (For 8 chips the game can pass through 91 different positions, for 12 chips 23,892, yet every route ends in the same place.) For other numbers of chips the endings multiply: 2,640 with 11 chips.');
 function draw() {
  holder.innerHTML = '';
  B = CF.bars(holder, E.map(function (e) { return { x: e[0], v: e[1], hot: e[0] % 4 === 0 }; }), { w: 340, h: 200, ylog: logScale, label: 'Number of different endings of the four-chip game for 4 to 12 chips', yl: logScale ? 'endings (log scale)' : 'endings' });
 }
 play.onclick = function () { if (B) B.grow(); };
 draw();
};
});
/* OPAC-007 reader pictures: Sections 1 and 2 (ordinary chip-firing, confluence, move names k_j, grid coordinates,
   Example 2.1, Theorems 2.4 and 2.5, Lemmas 2.6 to 2.9, Theorem 2.10). Drawn by this site; every number is
   computed live by the simulator in core.js or by the formulas of the paper. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, CF = H.CF;
var M = CF.minus, uid = 0;
var INK = '#111216', ACC = '#2f3bff', ORA = '#ea580c', GRN = '#15803d', MUT = '#8a8378', SOFT = '#e0e7ff';

/* ---------- small helpers ---------- */
function tapable(g, label, fn) {
 g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', label); g.style.cursor = 'pointer';
 g.addEventListener('click', fn);
 g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
}
function nameTex(k, j) { return (k < 0 ? '(' + k + ')' : String(k)) + '_{' + j + '}'; }
function fires(m, k) { return H.binom(m - Math.abs(k) + 1, 2); }
function kj2xy(k, j) { return k >= 0 ? [k + j - 1, j - 1] : [j - 1, -k + j - 1]; }
function posOf(st) { var p = {}; Object.keys(st).forEach(function (k) { st[k].forEach(function (c) { p[c] = +k; }); }); return p; }
function svgName(g, x, y, k, j, cls) {
 var t = H.text(g, x, y, k < 0 ? '(' + M(k) + ')' : String(k), cls);
 var ts = s('tspan', { 'baseline-shift': 'sub', 'font-size': '72%' }, t); ts.textContent = j == null ? '?' : String(j);
 return t;
}
function arrowDef(svg, col) {
 var id = 'v2mk' + (++uid), d = s('defs', {}, svg);
 var mk = s('marker', { id: id, viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 7, markerHeight: 7, orient: 'auto-start-reverse' }, d);
 s('path', { d: 'M0 0L10 5L0 10z', fill: col }, mk);
 return 'url(#' + id + ')';
}
function txt(g, x, y, str, size, fill, anchor, weight) {
 var t = H.text(g, x, y, str, '', anchor || 'middle');
 t.setAttribute('style', 'font:' + (weight || 400) + ' ' + (size || 11) + 'px var(--sans);fill:' + (fill || '#5f6670'));
 return t;
}
function el2(tag, style, html) { var e = h(tag, { style: style || '' }, html || ''); return e; }
/* a dot that glides from one point to another (uses the board's chip transition) */
function fly(svg, x1, y1, x2, y2, r, fill, stroke) {
 var g = s('g', { 'class': 'cf-chip' }, svg);
 s('circle', { cx: 0, cy: 0, r: r, fill: fill, stroke: stroke || 'none', 'stroke-width': 1.2 }, g);
 g.style.transform = 'translate(' + x1 + 'px,' + y1 + 'px)';
 if (g.getBoundingClientRect) g.getBoundingClientRect();
 return new Promise(function (res) {
  setTimeout(function () { g.style.transform = 'translate(' + x2 + 'px,' + y2 + 'px)'; }, 20);
  H.sleep(430).then(function () { g.remove(); res(); });
 });
}
/* screen position of grid point (x,y): (0,0) at the bottom, x up-right, y up-left */
function gridPos(cx, by, dx, dy) { return function (x, y) { return [cx + (x - y) * dx, by - (x + y) * dy]; }; }
/* a random labeled game with 2m chips; returns states before every move too */
function game(m, seed) {
 var L = CF.labels(2 * m, true), st = CF.start(L, 0);
 var r = CF.run(st, CF.LINE, CF.rng(seed), true);
 var names = CF.namesFromEnd(r.log);
 r.log.forEach(function (mv, t) { mv.name = names[t]; mv.xy = kj2xy(names[t][0], names[t][1]); mv.after = t + 1 < r.log.length ? r.log[t + 1].before : r.final; });
 r.start = st; r.labels = L;
 return r;
}
var seedBase = 1000;
function nextSeed() { seedBase += 7919; return seedBase; }

/* =====================================================================
   unlabeled: ordinary chip-firing on small graphs
   ===================================================================== */
VIZ.unlabeled = function (el) {
 var GR = {
  line: { name: 'Number line', V: [], E: [], start: {}, note: 'The number line goes on forever both ways; every site has 2 neighbours, so it fires with 2 chips.' },
  grid: { name: 'Small grid', V: [[70, 60], [170, 60], [270, 60], [70, 160], [170, 160], [270, 160]], E: [[0, 1], [1, 2], [3, 4], [4, 5], [0, 3], [1, 4], [2, 5]], start: { 2: 3, 5: 4 } },
  wheel: { name: 'Wheel', V: [[170, 112]], E: [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [2, 3], [3, 4], [4, 5], [5, 1]], start: { 5: 9 } }
 };
 var i;
 for (i = 0; i < 9; i++) { GR.line.V.push([22 + i * 37, 120]); if (i) GR.line.E.push([i - 1, i]); }
 GR.line.start[4] = 6;
 for (i = 0; i < 5; i++) { var a = -Math.PI / 2 + 2 * Math.PI * i / 5; GR.wheel.V.push([170 + 88 * Math.cos(a), 116 + 88 * Math.sin(a)]); }
 var key = 'line', G, adj, c, fired, busy = false, finishes = [];
 H.seg(el, 'Graph', [['line', 'Number line'], ['grid', 'Grid'], ['wheel', 'Wheel']], key, function (v) { key = v; finishes = []; build(); });
 var svg = H.svgBox(el, 340, 230, 'Ordinary chip-firing: tap a vertex that has at least as many chips as neighbours');
 var gE = s('g', {}, svg), gV = s('g', {}, svg), gF = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bR = CF.btn(bar, 'Fire a random vertex', function () { H.token(); var f = firable(); if (f.length) fire(f[Math.floor(Math.random() * f.length)]); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 CF.btn(bar, 'Start again', function () { H.token(); busy = false; reset(); });
 var foot = CF.cap(el, '');
 function deg(v) { return adj[v].length + (key === 'line' ? (v === 0 || v === 8 ? 1 : 0) : 0); }
 function firable() { var f = []; for (var v = 0; v < G.V.length; v++) if (c[v] >= deg(v)) f.push(v); return f; }
 function build() {
  G = GR[key]; adj = G.V.map(function () { return []; });
  G.E.forEach(function (e) { adj[e[0]].push(e[1]); adj[e[1]].push(e[0]); });
  reset();
 }
 var recorded = false;
 function reset() { c = G.V.map(function (_, v) { return G.start[v] || 0; }); fired = c.map(function () { return 0; }); recorded = false; draw(); }
 function labelPos(v) {
  var p = G.V[v], dx = p[0] - 170, dy = p[1] - 112, L0 = Math.sqrt(dx * dx + dy * dy);
  if (L0 < 1) { dx = 0.75; dy = 0.66; L0 = 1; }
  return [Math.max(30, Math.min(310, p[0] + dx / L0 * 50)), Math.max(12, Math.min(206, p[1] + dy / L0 * 46))];
 }
 function chipPos(v, k, n) { /* small dots around a vertex */
  var p = G.V[v], ang = -Math.PI / 2 + 2 * Math.PI * k / Math.max(n, 6), rr = n > 8 ? 29 : 27;
  return [p[0] + rr * Math.cos(ang), p[1] + rr * Math.sin(ang)];
 }
 function draw(hot) {
  H.clear(gE); H.clear(gV);
  G.E.forEach(function (e) { var a = G.V[e[0]], b = G.V[e[1]]; s('line', { x1: a[0], y1: a[1], x2: b[0], y2: b[1], stroke: '#b9b9b0', 'stroke-width': 2 }, gE); });
  if (key === 'line') { s('line', { x1: 0, y1: 120, x2: 22, y2: 120, stroke: '#b9b9b0', 'stroke-width': 2, 'stroke-dasharray': '3 3' }, gE); s('line', { x1: 318, y1: 120, x2: 340, y2: 120, stroke: '#b9b9b0', 'stroke-width': 2, 'stroke-dasharray': '3 3' }, gE); }
  var f = firable();
  G.V.forEach(function (p, v) {
   var g = s('g', {}, gV), ok = f.indexOf(v) >= 0;
   var rad = key === 'line' ? 15 : 18;
   s('circle', { cx: p[0], cy: p[1], r: rad + 8, fill: 'transparent' }, g);
   s('circle', { cx: p[0], cy: p[1], r: rad, fill: v === hot ? ACC : ok ? SOFT : '#fff', stroke: ok || v === hot ? ACC : INK, 'stroke-width': ok ? 2.4 : 1.6 }, g);
   txt(g, p[0], p[1] + 5, String(c[v]), 15, v === hot ? '#fff' : INK, 'middle', 700);
   if (key === 'line') { txt(g, p[0], p[1] + 70, M(v - 4), 11); }
   var lp = labelPos(v);
   if (key !== 'line') txt(g, lp[0], lp[1], deg(v) + ' neighbours', 9.5);
   if (fired[v]) txt(g, lp[0], key === 'line' ? p[1] + 86 : lp[1] + 12, 'fired ' + fired[v], 10, ACC, 'middle', 600);
   var n = c[v];
   if (key === 'line') { for (var k = 0; k < n; k++) s('circle', { cx: p[0], cy: p[1] - 24 - k * 9, r: 3.6, fill: MUT }, g); }
   else for (var k2 = 0; k2 < Math.min(n, 12); k2++) { var q = chipPos(v, k2, n); s('circle', { cx: q[0], cy: q[1], r: 3.4, fill: MUT }, g); }
   var G0 = G;
   tapable(g, 'Vertex with ' + c[v] + ' chips and ' + deg(v) + ' neighbours', function () { if (G0 !== G) return; H.token(); tapV(v); });
  });
  if (key === 'line') txt(gV, 170, 222, 'sites of the number line', 10);
  bR.disabled = !f.length || busy;
  var total = fired.reduce(function (a, b) { return a + b; }, 0);
  if (hot != null) { CF.set(cap, 'Firing: one chip goes along each of the ' + deg(hot) + ' edges.'); return; }
  if (!f.length) {
   var sig = c.join(',') + '|' + fired.join(',');
   if (!recorded) { finishes.push(sig); recorded = true; }
   var same = finishes.every(function (x) { return x === finishes[0]; });
   CF.set(cap, '<b>Stopped</b> after ' + total + ' firings: no vertex has as many chips as neighbours.');
   CF.set(foot, 'You have finished ' + finishes.length + ' time' + (finishes.length > 1 ? 's' : '') + ' on this graph. ' + (finishes.length > 1 ? (same ? '<b>Every time</b> the chips ended in the same places and each vertex fired the same number of times, whatever order you chose.' : 'Different endings?') : 'Press <b>Start again</b> and fire in a different order: the ending and the number of firings at each vertex will be the same.'));
  } else {
   CF.set(cap, (total ? total + ' firing' + (total > 1 ? 's' : '') + ' so far. ' : (G.note ? G.note + ' ' : '')) + 'A vertex may <b>fire</b> when it has at least as many chips as neighbours: it sends one chip along each edge. Tap a highlighted vertex.');
   if (!total) CF.set(foot, '');
  }
 }
 async function fire(v, t) {
  if (busy) return; busy = true;
  var p = G.V[v], ps = [];
  c[v] -= deg(v); fired[v]++;
  draw(v);
  var targets = adj[v].map(function (u) { return G.V[u]; });
  if (key === 'line' && (v === 0 || v === 8)) targets.push([v === 0 ? -10 : 350, 120]);
  targets.forEach(function (q) { ps.push(fly(svg, p[0], p[1], q[0], q[1], 4, ACC)); });
  await Promise.all(ps);
  adj[v].forEach(function (u) { c[u]++; });
  busy = false;
  if (t == null || H.alive(t, el)) draw();
 }
 function tapV(v) {
  if (busy) return;
  if (c[v] < deg(v)) { CF.set(cap, 'This vertex has ' + c[v] + ' chip' + (c[v] === 1 ? '' : 's') + ' but ' + deg(v) + ' neighbours, so it cannot fire yet.'); return; }
  fire(v);
 }
 play.onclick = async function () {
  var t = H.token();
  for (;;) { var f = firable(); if (!f.length || !H.alive(t, el)) return; if (busy) { await H.sleep(60); continue; } await fire(f[Math.floor(Math.random() * f.length)], t); await H.sleep(120); }
 };
 build();
};

/* =====================================================================
   abelian: two firings in either order give the same result
   ===================================================================== */
VIZ.abelian = function (el) {
 var LO = -3, HI = 3, start, A, B, shown = { a1: false, a2: false, b1: false, b2: false };
 var PRE = [{ c: { '-2': 1, '-1': 2, '0': 3, '1': 1 } }, { c: { '-2': 2, '-1': 1, '1': 1, '2': 2 } }];
 var which = 0;
 var svg = H.svgBox(el, 340, 330, 'Two firings done in either order reach the same configuration');
 var mkA = arrowDef(svg, ORA), mkB = arrowDef(svg, ACC);
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 CF.btn(bar, 'A, then B', function () { go('a'); }, 'primary');
 CF.btn(bar, 'B, then A', function () { go('b'); });
 CF.btn(bar, 'New example', function () { H.token(); which++; pick(); });
 function firable(c) { var f = []; for (var k = LO; k <= HI; k++) if ((c[k] || 0) >= 2) f.push(k); return f; }
 function fire(c, k) { var o = {}; for (var q in c) o[q] = c[q]; o[k] -= 2; o[k - 1] = (o[k - 1] || 0) + 1; o[k + 1] = (o[k + 1] || 0) + 1; return o; }
 function same(a, b) { for (var k = LO - 1; k <= HI + 1; k++) if ((a[k] || 0) !== (b[k] || 0)) return false; return true; }
 function pick() {
  if (which < PRE.length) start = PRE[which].c;
  else { /* a random start with exactly two sites that can fire, and room to fire */
   var rnd = CF.rng(77 + which * 13);
   for (;;) { var c = {}; for (var k = -2; k <= 2; k++) c[k] = Math.floor(rnd() * 4); if (firable(c).length === 2) { start = c; break; } }
  }
  var f = firable(start); A = f[0]; B = f[1];
  shown = { a1: false, a2: false, b1: false, b2: false }; draw();
 }
 function mini(x0, y0, w, c, opts) { /* a short number line with identical chips */
  opts = opts || {};
  var gg = s('g', { opacity: opts.ghost ? 0.45 : 1 }, g), n = HI - LO + 1, cw = w / n;
  s('rect', { x: x0 - 4, y: y0 - 64, width: w + 8, height: 84, rx: 10, fill: opts.box || '#f7f7f3', stroke: opts.stroke || 'none', 'stroke-width': 2 }, gg);
  for (var k = LO; k <= HI; k++) {
   var x = x0 + (k - LO + 0.5) * cw;
   if (opts.hot === k) s('rect', { x: x - cw / 2 + 1, y: y0 - 60, width: cw - 2, height: 62, rx: 5, fill: opts.hotCol === 'B' ? SOFT : '#ffedd5' }, gg);
   s('line', { x1: x - cw / 2 + 3, y1: y0, x2: x + cw / 2 - 3, y2: y0, stroke: '#c9c9c0', 'stroke-width': 2 }, gg);
   for (var i = 0; i < (opts.ghost ? 0 : c[k] || 0); i++) s('circle', { cx: x, cy: y0 - 6 - i * 9, r: 3.8, fill: MUT }, gg);
   txt(gg, x, y0 + 13, M(k), 9.5, k === 0 ? INK : '#5f6670');
   if (opts.ghost && k === 0) txt(gg, x, y0 - 22, '?', 20, '#9ca3af', 'middle', 700);
   if (opts.mark && (k === A || k === B)) txt(gg, x, y0 - 48, k === A ? 'A' : 'B', 11, k === A ? ORA : ACC, 'middle', 700);
  }
  return gg;
 }
 function arrow(x1, y1, x2, y2, col, mk, label, lx, anchor) {
  s('line', { x1: x1, y1: y1, x2: x2, y2: y2, stroke: col, 'stroke-width': 2, 'marker-end': mk }, g);
  txt(g, lx, (y1 + y2) / 2 + 4, label, 11, col, anchor, 600);
 }
 function draw() {
  H.clear(g);
  var a1 = fire(start, A), b1 = fire(start, B), ab = fire(a1, B), ba = fire(b1, A);
  mini(95, 70, 150, start, { mark: true });
  txt(g, 170, 92, 'start: sites A and B can both fire', 10);
  arrow(130, 98, 90, 125, ORA, mkA, 'fire A', 100, 'end');
  arrow(210, 98, 250, 125, ACC, mkB, 'fire B', 240, 'start');
  mini(8, 190, 150, a1, { ghost: !shown.a1, hot: shown.a1 ? A : null, hotCol: 'A' });
  mini(182, 190, 150, b1, { ghost: !shown.b1, hot: shown.b1 ? B : null, hotCol: 'B' });
  arrow(83, 212, 83, 245, ACC, mkB, 'then B', 90, 'start');
  arrow(257, 212, 257, 245, ORA, mkA, 'then A', 250, 'end');
  var both = shown.a2 && shown.b2;
  mini(8, 310, 150, ab, { ghost: !shown.a2, hot: shown.a2 ? B : null, hotCol: 'B', box: both ? '#ecfdf3' : null, stroke: both ? GRN : null });
  mini(182, 310, 150, ba, { ghost: !shown.b2, hot: shown.b2 ? A : null, hotCol: 'A', box: both ? '#ecfdf3' : null, stroke: both ? GRN : null });
  if (both) txt(g, 170, 284, same(ab, ba) ? '=' : '≠', 26, GRN, 'middle', 700);
  var adjNote = Math.abs(A - B) === 1 ? ' A and B are neighbours here: firing one gives the other an extra chip, but it can still fire, and the extra chip makes no difference to the end.' : '';
  if (both) CF.set(cap, '<b>Same configuration both ways.</b> Each order fires site A once and site B once, so every site gets and loses exactly the same chips.' + adjNote + ' This is why ordinary chip-firing is <b>locally confluent</b>.');
  else CF.set(cap, 'Sites A (site ' + M(A) + ') and B (site ' + M(B) + ') can both fire. Press <b>A, then B</b> and <b>B, then A</b> to fire them in the two orders and compare the bottom row.');
 }
 async function go(w) {
  var t = H.token();
  if (w === 'a') { shown.a1 = true; shown.a2 = false; draw(); await H.sleep(650); if (!H.alive(t, el)) return; shown.a2 = true; draw(); }
  else { shown.b1 = true; shown.b2 = false; draw(); await H.sleep(650); if (!H.alive(t, el)) return; shown.b2 = true; draw(); }
 }
 pick();
};

/* =====================================================================
   nolocal: labeled chip-firing is not locally confluent
   ===================================================================== */
VIZ.nolocal = function (el) {
 var L = [1, 2, 3, 4], col = CF.rangeColour(L), deg = CF.LINE;
 var wrap = el2('div', 'display:grid;grid-template-columns:1fr 1fr;gap:6px');
 el.appendChild(wrap);
 var br = [mk('Choice A'), mk('Choice B')];
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bNext = CF.btn(bar, 'Next move on both', function () { H.token(); step(); }, 'primary');
 var play = H.playButton('Play both to the end'); bar.appendChild(play);
 CF.btn(bar, 'The paper\'s example', function () { H.token(); preset([1, 2], [1, 3]); });
 CF.btn(bar, 'Choose again', function () { H.token(); preset(null, null); });
 var rnd = CF.rng(11);
 function mk(title) {
  var box = el2('div', ''), head = el2('div', 'font:600 13px var(--sans);text-align:center;margin-bottom:2px', title);
  box.appendChild(head); wrap.appendChild(box);
  var b = { head: head, title: title, st: null, pick: {}, stage: 0, moves: 0 };
  b.board = CF.board(box, { lo: -2, hi: 2, w: 170, h: 150, r: 10, colourOf: col, label: title + ': four labeled chips', onChip: function (k, c) { H.token(); tapChip(b, k, c); }, onSite: function () {} });
  return b;
 }
 function key(st) { return CF.key(st); }
 function preset(a, b) {
  br.forEach(function (x, i) {
   x.st = CF.start(L, 0); x.pick = {}; x.stage = 0; x.moves = 0; x.first = null;
   var p = i ? b : a;
   if (p) { x.st = CF.fire(x.st, 0, p, deg); x.first = p; x.stage = 1; x.moves = 1; }
  });
  show();
 }
 function tapChip(b, k, c) {
  if (b.stage !== 0 || k !== 0) return;
  if (b.pick[c]) delete b.pick[c]; else b.pick[c] = 1;
  var ch = Object.keys(b.pick).map(Number);
  if (ch.length === 2) { b.first = ch.sort(function (x, y) { return x - y; }); b.st = CF.fire(b.st, 0, b.first, deg); b.pick = {}; b.stage = 1; b.moves = 1; }
  show();
 }
 function step() {
  if (br.some(function (x) { return x.stage === 0; })) return;
  br.forEach(function (x) { var mv = CF.randomMove(x.st, deg, rnd); if (mv) { x.st = CF.fire(x.st, mv.site, mv.chosen, deg); x.moves++; x.stage = 2; } });
  if (br.every(function (x) { return !CF.firable(x.st, deg).length; })) br.forEach(function (x) { x.stage = 3; });
  show();
 }
 play.onclick = async function () {
  var t = H.token();
  while (br.every(function (x) { return x.stage > 0; }) && br.some(function (x) { return CF.firable(x.st, deg).length; })) { step(); await H.sleep(700); if (!H.alive(t, el)) return; }
 };
 function show() {
  br.forEach(function (x) {
   var ok = {}; CF.firable(x.st, deg).forEach(function (k) { ok[k] = 1; });
   x.board.draw(x.st, { chips: x.pick, ok: x.stage === 0 ? { 0: 1 } : ok, site: x.stage === 0 ? 0 : null });
   x.head.textContent = x.title + (x.first ? ': fired ' + x.first.join(' and ') : '');
  });
  var a = br[0], b = br[1];
  bNext.disabled = !(a.stage > 0 && b.stage > 0) || !br.some(function (x) { return CF.firable(x.st, deg).length; });
  if (a.stage === 0 || b.stage === 0) {
   CF.set(cap, 'Four chips 1, 2, 3, 4 at site 0. For each choice, tap <b>two chips</b> at site 0 to fire first (the smaller goes left, the larger right). Pick two <b>different</b> first moves for A and B.');
   return;
  }
  var same = a.first.join() === b.first.join();
  if (a.moves === 1 && b.moves === 1) {
   CF.set(cap, (same ? 'You picked the same move twice; pick two different ones to see something. ' : '') + 'Each side now has exactly <b>one</b> move left: the two chips still at site 0 must fire. Press <b>Next move on both</b>.');
   return;
  }
  if (a.moves === 2 && b.moves === 2) {
   var eq = key(a.st) === key(b.st);
   CF.set(cap, eq ? 'These two branches <b>did</b> meet again: your two first moves used opposite pairs, so each side just made the same two moves in the other order. Try the paper\'s pair {1, 2} against {1, 3}.' :
    '<b>The branches do not meet.</b> Each side had only one possible move, and they led to different configurations: site ' + M(-1) + ' holds {' + a.st[-1].join(', ') + '} on one side but {' + b.st[-1].join(', ') + '} on the other. So labeled chip-firing is <b>not locally confluent</b>. Now play both to the end.');
   return;
  }
  if (a.stage === 3) {
   var fin = key(a.st) === key(b.st);
   CF.set(cap, fin ? 'Both sides <b>finish in the same sorted ending</b>: 1, 2, 3, 4 at sites ' + M(-2) + ', ' + M(-1) + ', 1, 2. Local confluence failed, but the final answer is still unique (global confluence). That is what the paper has to explain without Newman\'s Lemma.' : 'Different endings.');
  } else CF.set(cap, 'Keep going: press <b>Next move on both</b>.');
 }
 preset([1, 2], [1, 3]);
};

/* =====================================================================
   newman: small diamonds tile into a big one
   ===================================================================== */
VIZ.newman = function (el) {
 var N = 4, cx = 170, top = 22, d = 30;
 var svg = H.svgBox(el, 340, 290, 'States as dots and moves as arrows; small diamonds tile into one big diamond');
 var mk = arrowDef(svg, '#b9b9b0'), mkP = arrowDef(svg, ACC);
 var gT = s('g', {}, svg), gA = s('g', {}, svg), gP = s('g', {}, svg), gN = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bTile = H.playButton('Close the forks'); bar.appendChild(bTile);
 CF.btn(bar, 'Random path', function () { H.token(); randomPath(); });
 CF.btn(bar, 'Clear', function () { H.token(); clearAll(); });
 var foot = CF.cap(el, '');
 var cur = null, path = [], done = 0, tiles = [];
 function P(i, j) { return [cx + (j - i) * d, top + (i + j) * d]; }
 var nodes = {};
 for (var i = 0; i <= N; i++) for (var j = 0; j <= N; j++) {
  if (i < N && j < N) { var a = P(i, j), b = P(i + 1, j), c = P(i + 1, j + 1), e = P(i, j + 1); tiles.push({ i: i, j: j, el: s('path', { d: 'M' + a + 'L' + b + 'L' + c + 'L' + e + 'Z', fill: '#dcfce7', stroke: GRN, 'stroke-width': 1, opacity: 0 }, gT) }); }
  [[1, 0], [0, 1]].forEach(function (st) { var ii = i + st[0], jj = j + st[1]; if (ii > N || jj > N) return; var a2 = P(i, j), b2 = P(ii, jj); s('line', { x1: a2[0] + (b2[0] - a2[0]) * 0.22, y1: a2[1] + (b2[1] - a2[1]) * 0.22, x2: a2[0] + (b2[0] - a2[0]) * 0.75, y2: a2[1] + (b2[1] - a2[1]) * 0.75, stroke: '#b9b9b0', 'stroke-width': 1.5, 'marker-end': mk }, gA); });
 }
 tiles.sort(function (x, y) { return x.i + x.j - y.i - y.j; });
 for (i = 0; i <= N; i++) for (j = 0; j <= N; j++) (function (i, j) {
  var p = P(i, j), g = s('g', {}, gN);
  s('circle', { cx: p[0], cy: p[1], r: 13, fill: 'transparent' }, g);
  var c0 = s('circle', { cx: p[0], cy: p[1], r: i + j === 0 || i + j === 2 * N ? 8 : 5.5, fill: '#fff', stroke: INK, 'stroke-width': 1.5 }, g);
  nodes[i + ',' + j] = { g: g, c: c0 };
  tapable(g, 'State ' + (i + 1) + ', ' + (j + 1), function () { H.token(); tapNode(i, j); });
 })(i, j);
 txt(svg, cx + 16, top - 6, 'start', 11, INK, 'start', 600);
 txt(svg, cx + 16, top + 2 * N * d + 4, 'end', 11, INK, 'start', 600);
 var finishedPaths = 0;
 function paint() {
  for (var k in nodes) { var n = nodes[k]; var on = cur && k === cur.join(','), inP = path.some(function (q) { return q.join(',') === k; }); var next = cur && ((k === (cur[0] + 1) + ',' + cur[1]) || (k === cur[0] + ',' + (cur[1] + 1))); n.c.setAttribute('fill', on ? ACC : inP ? SOFT : next ? '#ffedd5' : '#fff'); n.c.setAttribute('stroke', next ? ORA : inP || on ? ACC : INK); }
  H.clear(gP);
  for (var t = 1; t < path.length; t++) { var a = P(path[t - 1][0], path[t - 1][1]), b = P(path[t][0], path[t][1]); s('line', { x1: a[0], y1: a[1], x2: a[0] + (b[0] - a[0]) * 0.8, y2: a[1] + (b[1] - a[1]) * 0.8, stroke: ACC, 'stroke-width': 3, 'marker-end': mkP }, gP); }
 }
 function clearAll() { cur = [0, 0]; path = [[0, 0]]; done = 0; tiles.forEach(function (t) { t.el.setAttribute('opacity', 0); }); paint(); say(); }
 function say(extra) {
  if (extra) { CF.set(cap, extra); return; }
  CF.set(cap, 'Each dot is a state and each arrow a move. Walk from <b>start</b>: tap one of the two orange dots below you to choose a move. Every route ends at the same place. Then press <b>Close the forks</b> to see why.');
 }
 function tapNode(i, j) {
  if (!cur) return;
  if (!((i === cur[0] + 1 && j === cur[1]) || (i === cur[0] && j === cur[1] + 1))) { say('From your current state (the blue dot) you can only move to one of the two orange dots just below it.'); return; }
  cur = [i, j]; path.push(cur);
  if (i === N && j === N) { finishedPaths++; paint(); say('<b>You reached the end.</b> Every route has the same number of moves (' + (2 * N) + ') and ends at the same state. Routes walked so far: ' + finishedPaths + '. Press <b>Clear</b> and choose differently.'); return; }
  paint(); say('Keep going: ' + (2 * N - i - j) + ' moves to the bottom.');
 }
 function randomPath() {
  cur = [0, 0]; path = [[0, 0]];
  while (cur[0] < N || cur[1] < N) { var down = cur[0] < N && (cur[1] === N || Math.random() < 0.5); cur = down ? [cur[0] + 1, cur[1]] : [cur[0], cur[1] + 1]; path.push(cur); }
  finishedPaths++; paint(); say('A random route from start to end, ' + (2 * N) + ' moves long. Every route ends at the same bottom dot. Routes so far: ' + finishedPaths + '.');
 }
 bTile.onclick = async function () {
  var t = H.token();
  if (done >= tiles.length) { done = 0; tiles.forEach(function (x) { x.el.setAttribute('opacity', 0); }); }
  while (done < tiles.length) {
   var tl = tiles[done]; tl.el.setAttribute('opacity', 0.85); done++;
   say('A <b>fork</b>: two moves leave the same state. <b>Local confluence</b> says one more move on each side meets again, which closes a small diamond (green). Diamonds closed: ' + done + ' of ' + tiles.length + '.');
   await H.sleep(380); if (!H.alive(t, el)) return;
  }
  say('<b>The small diamonds tile the whole picture.</b> So any two routes can be bent into each other one diamond at a time, and they must end at the same state. Newman\'s Lemma makes this work for any system where every route stops, even when the picture is not a neat grid.');
 };
 CF.set(foot, 'In ordinary chip-firing every fork closes like this. In labeled chip-firing some forks never close (see the next picture), so this argument is not available.');
 clearAll();
};

/* =====================================================================
   kj: name every move by counting from the end at its site
   ===================================================================== */
VIZ.kj = function (el) {
 var m = 3, st, hist, log, rnd = CF.rng(29), sel = null;
 H.seg(el, 'Number of chips', [[2, '4 chips'], [3, '6 chips'], [4, '8 chips']], m, function (v) { m = v; build(); });
 var holder = el2('div', ''); el.appendChild(holder);
 var tl = H.svgBox(el, 340, 120, 'The moves of the game in order, each named by its site and its place counted from the end');
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bR = CF.btn(bar, 'Random move', function () { H.token(); move(); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 CF.btn(bar, 'Start again', function () { H.token(); build(); });
 var board, L;
 function build() {
  H.clear(holder); L = CF.labels(2 * m, true);
  board = CF.board(holder, { lo: -m, hi: m, w: 340, h: 170, r: m > 3 ? 10 : 11, colourOf: CF.rangeColour(L), label: 'A game with ' + 2 * m + ' chips', onSite: tapSite });
  st = CF.start(L, 0); hist = [st]; log = []; sel = null; show();
 }
 function fireAt(k) { var ch = CF.sample(st[k], 2, rnd).sort(function (a, b) { return a - b; }); log.push({ site: k, chosen: ch }); st = CF.fire(st, k, ch, CF.LINE); hist.push(st); sel = null; show(); }
 function tapSite(k) { H.token(); if ((st[k] || []).length >= 2 && sel === null) fireAt(k); else if (sel !== null) { sel = null; show(); } }
 function move() { var f = CF.firable(st, CF.LINE); if (!f.length) return false; fireAt(f[Math.floor(rnd() * f.length)]); return true; }
 play.onclick = async function () { var t = H.token(); sel = null; while (CF.firable(st, CF.LINE).length) { move(); await H.sleep(260); if (!H.alive(t, el)) return; } };
 function siteCol(k) { var t = (k + m) / (2 * m); return [CF.fillOf(t), CF.strokeOf(t)]; }
 function show() {
  var over = !CF.firable(st, CF.LINE).length, names = over ? CF.namesFromEnd(log) : null;
  var view = sel === null ? st : hist[sel], hl = {};
  if (sel !== null) { var ch = {}; log[sel].chosen.forEach(function (c) { ch[c] = 1; }); hl = { site: log[sel].site, chips: ch }; }
  else { var ok = {}; CF.firable(st, CF.LINE).forEach(function (k) { ok[k] = 1; }); hl = { ok: ok }; }
  board.draw(view, hl);
  H.clear(tl);
  var per = 10, tw = 32, th = 34, total = 0;
  for (var k = -m; k <= m; k++) total += fires(m, k);
  var rows = Math.ceil(total / per);
  tl.setAttribute('viewBox', '0 0 340 ' + (rows * (th + 6) + 4));
  for (var t = 0; t < total; t++) (function (t) {
   var x = 6 + (t % per) * (tw + 1.5), y = 2 + Math.floor(t / per) * (th + 6), g = s('g', {}, tl);
   if (t >= log.length) { s('rect', { x: x, y: y, width: tw, height: th, rx: 6, fill: 'none', stroke: '#e4e4de', 'stroke-dasharray': '3 3' }, g); return; }
   var k = log[t].site, c = siteCol(k);
   s('rect', { x: x, y: y, width: tw, height: th, rx: 6, fill: c[0], stroke: sel === t ? INK : c[1], 'stroke-width': sel === t ? 2.6 : 1.2 }, g);
   txt(g, x + tw / 2, y + 11, String(t + 1), 8.5, '#5f6670');
   var nm = svgName(g, x + tw / 2, y + 27, k, names ? names[t][1] : null, '');
   nm.setAttribute('style', 'font:600 12px var(--sans);fill:' + INK);
   if (over) tapable(g, 'Move ' + (t + 1) + ': ' + M(k) + ' sub ' + names[t][1], function () { H.token(); sel = sel === t ? null : t; show(); });
  })(t);
  bR.disabled = over;
  if (sel !== null) {
   var nk = names[sel];
   CF.set(cap, 'Move ' + (sel + 1) + ' of ' + log.length + ' fired site ' + M(nk[0]) + ' (chips ' + log[sel].chosen.map(M).join(' and ') + ', the board shows the moment just before). Site ' + M(nk[0]) + ' fired ' + fires(m, nk[0]) + ' times in all, and this was the ' + (nk[1] === 1 ? 'last' : CF.ord(nk[1]) + ' to last') + ', so its name is $' + nameTex(nk[0], nk[1]) + '$. Tap it again to go back to the end.');
  } else if (over) CF.set(cap, '<b>Finished</b> after ' + log.length + ' moves. Now each move can be named: $k_j$ means the $j$-th to last firing at site $k$, so $k_1$ is the last firing there. Tap any tile to see that move on the board. The names <b>could not be given until the end</b>, because they count backwards.');
  else CF.set(cap, (log.length ? log.length + ' move' + (log.length > 1 ? 's' : '') + ' so far. ' : '') + 'Tap a highlighted site to fire two chips there (chosen at random). Each tile below is one move, labelled by its site. Its number $j$ shows as ? until the game ends, because $k_j$ counts from the <b>end</b>.');
 }
 build();
};

/* =====================================================================
   coords: grid coordinates (x, y) of the diamond moves
   ===================================================================== */
VIZ.coords = function (el) {
 var m = 5, pick = [2, 1];
 H.seg(el, 'Number of chips', [[3, '6 chips'], [4, '8 chips'], [5, '10 chips']], m, function (v) { m = v; pick = [Math.min(2, m - 1), Math.min(1, m - 1)]; draw(); });
 var svg = H.svgBox(el, 340, 270, 'The diamond of last moves with grid coordinates (x, y)');
 var mkA = arrowDef(svg, ORA), mkB = arrowDef(svg, ACC), mkP = arrowDef(svg, INK);
 var g = s('g', {}, svg);
 var cap = CF.cap(el, '');
 function draw() {
  H.clear(g);
  var dx = 34, dy = 24, by = 226, cx = 170, Pt = gridPos(cx, by, dx, dy), x, y, k;
  var ks = pick[0] - pick[1];
  /* column of the picked site */
  var cxk = cx + ks * dx;
  s('rect', { x: cxk - 15, y: 8, width: 30, height: by + 4 - 8, rx: 8, fill: '#f5f6ff', stroke: '#c7cdfa' }, g);
  for (k = -(m - 1); k <= m - 1; k++) txt(g, cx + k * dx, by + 26, M(k), 11, k === ks ? ACC : '#5f6670', 'middle', k === ks ? 700 : 400);
  txt(g, 6, by + 26, 'site', 10, '#5f6670', 'start');
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) {
   var p = Pt(x, y);
   if (x + 1 < m) { var q = Pt(x + 1, y); H.line(g, p[0], p[1], q[0], q[1], 'cf-edge dia'); }
   if (y + 1 < m) { var q2 = Pt(x, y + 1); H.line(g, p[0], p[1], q2[0], q2[1], 'cf-edge dia'); }
  }
  /* path from (0,0): x steps up-right, then y steps up-left */
  var o = Pt(0, 0), a = Pt(pick[0], 0), b = Pt(pick[0], pick[1]);
  if (pick[0]) s('line', { x1: o[0], y1: o[1], x2: a[0], y2: a[1], stroke: ORA, 'stroke-width': 4, 'stroke-linecap': 'round', opacity: 0.75 }, g);
  if (pick[1]) s('line', { x1: a[0], y1: a[1], x2: b[0], y2: b[1], stroke: ACC, 'stroke-width': 4, 'stroke-linecap': 'round', opacity: 0.75 }, g);
  /* axis hints */
  var e1 = Pt(m - 1, 0), e2 = Pt(0, m - 1);
  s('line', { x1: o[0] + 14, y1: o[1] + 12, x2: e1[0] + 14, y2: e1[1] + 12, stroke: ORA, 'stroke-width': 1.4, 'marker-end': mkA }, g);
  txt(g, (o[0] + e1[0]) / 2 + 26, (o[1] + e1[1]) / 2 + 22, 'x grows', 10, ORA, 'start', 600);
  s('line', { x1: o[0] - 14, y1: o[1] + 12, x2: e2[0] - 14, y2: e2[1] + 12, stroke: ACC, 'stroke-width': 1.4, 'marker-end': mkB }, g);
  txt(g, (o[0] + e2[0]) / 2 - 26, (o[1] + e2[1]) / 2 + 22, 'y grows', 10, ACC, 'end', 600);
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) (function (x, y) {
   var p = Pt(x, y), on = x === pick[0] && y === pick[1], inCol = x - y === ks;
   var gg = s('g', { 'class': 'cf-node dia' }, g);
   s('circle', { cx: p[0], cy: p[1], r: 13, fill: 'transparent', stroke: 'none' }, gg);
   var c = s('circle', { cx: p[0], cy: p[1], r: on ? 8 : 6 }, gg);
   if (on) c.setAttribute('style', 'fill:' + ORA + ';stroke:#9a3412;stroke-width:2');
   else if (inCol) c.setAttribute('style', 'fill:' + ACC + ';stroke:' + ACC);
   if (inCol) txt(gg, p[0] + 11, p[1] + 4, String(Math.min(x, y) + 1), 10, ACC, 'start', 700);
   tapable(gg, 'Move (' + x + ', ' + y + ')', function () { H.token(); pick = [x, y]; draw(); });
  })(x, y);
  var X = pick[0], Y = pick[1], j = Math.min(X, Y) + 1, F = fires(m, ks), inD = m - Math.abs(ks);
  CF.set(cap, 'Tap any dot. You picked $(x,y)=(' + X + ',' + Y + ')$: go ' + X + ' step' + (X === 1 ? '' : 's') + ' up-right (orange) and ' + Y + ' up-left (blue). It sits in the column of <b>site $x-y=' + ks + '$</b>, and counting up that column from the bottom it is number $\\min(x,y)+1=' + j + '$, the ' + (j === 1 ? 'last' : CF.ord(j) + ' to last') + ' firing there: the move $' + nameTex(ks, j) + '$. Site ' + M(ks) + ' fires $\\binom{' + (m - Math.abs(ks) + 1) + '}{2}=' + F + '$ times in all; its last ' + inD + ' are in the diamond.');
 }
 draw();
};

/* =====================================================================
   ex21: Example 2.1 move by move
   ===================================================================== */
VIZ.ex21 = function (el) {
 var L = [1, 2, 3, 4], deg = CF.LINE;
 var moves = [{ site: 0, chosen: [3, 4] }, { site: 0, chosen: [1, 2] }, { site: 1, chosen: [2, 4] }, { site: -1, chosen: [1, 3] }, { site: 0, chosen: [2, 3] }];
 var before = ['<b>Move 1.</b> Any pair of chips at the origin may be fired. Here chips <b>3 and 4</b> are chosen: 3 (the smaller) will go left, 4 right.',
  '<b>Move 2.</b> Next chips <b>1 and 2</b> are fired: 1 goes left, 2 goes right.',
  '<b>Move 3.</b> Now two sites can fire, ' + M(-1) + ' and 1. Here chips <b>2 and 4</b> at site 1 are chosen: 2 goes left to site 0, 4 goes right to site 2.',
  '<b>Move 4.</b> That leaves two more firing moves. First site ' + M(-1) + ' fires chips <b>1 and 3</b>: 1 goes to ' + M(-2) + ', 3 comes back to 0.',
  '<b>Move 5.</b> Site 0 fires chips <b>2 and 3</b>: 2 goes to ' + M(-1) + ', 3 goes to 1.'];
 var after = ['3 is at site ' + M(-1) + ', 4 at site 1, and 1 and 2 stay at 0.', 'Site 0 is empty. Sites ' + M(-1) + ' and 1 each have two chips, so either may fire.', '', '', ''];
 var names = CF.namesFromEnd(moves);
 var frames = [], st = CF.start(L, 0);
 function ok(st2) { var o = {}; CF.firable(st2, deg).forEach(function (k) { o[k] = 1; }); return o; }
 frames.push({ state: st, hl: { ok: ok(st) }, cap: 'Chips labeled 1 to 4 start at the origin, site 0. A site with at least two chips may fire. Press <b>Next move</b>.' });
 moves.forEach(function (mv, t) {
  var ch = {}; mv.chosen.forEach(function (c) { ch[c] = 1; });
  frames.push({ state: st, hl: { site: mv.site, chips: ch }, cap: before[t] });
  st = CF.fire(st, mv.site, mv.chosen, deg);
  var end = t === moves.length - 1;
  frames.push({ state: st, hl: { ok: ok(st) }, cap: end ? '<b>No more firing moves are possible</b>: every chip is alone. The chips are <b>sorted</b>, 1, 2, 3, 4 from left to right at sites ' + M(-2) + ', ' + M(-1) + ', 1, 2. Site 0 fired 3 times and sites ' + M(-1) + ' and 1 once each: ' + moves.length + ' moves. Counted from the end at each site, the moves were $' + names.map(function (n) { return nameTex(n[0], n[1]); }).join(',\\ ') + '$.' : (after[t] || 'Two sites can fire: ' + CF.firable(st, deg).map(M).join(' and ') + '.') });
 });
 CF.replay(el, frames, { lo: -2, hi: 2, w: 340, h: 180, r: 13, colourOf: CF.rangeColour(L), label: 'Example 2.1: four labeled chips, five firing moves', speed: 1100, playLabel: 'Play' });
};

/* =====================================================================
   spread: unlabeled 2m chips spreading out, with fire counters
   ===================================================================== */
VIZ.spread = function (el) {
 var m = 4, c, fired, moves;
 var slot = el2('div', ''); el.appendChild(slot);
 H.slider(slot, 'Chips: $2m$ with $m=$<b class="v"></b>', 2, 6, 1, m, function (v) { m = v; reset(); }, function (v) { return v + ' (' + 2 * v + ' chips)'; });
 var svg = H.svgBox(el, 340, 220, 'Identical chips spreading out from site 0');
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bOne = CF.btn(bar, 'Fire a random site', function () { H.token(); step(); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 CF.btn(bar, 'Start again', function () { H.token(); reset(); });
 var hot = null;
 function firable() { var f = []; for (var k = -m; k <= m; k++) if ((c[k] || 0) >= 2) f.push(k); return f; }
 function reset() { c = {}; c[0] = 2 * m; fired = {}; moves = 0; hot = null; draw(); }
 function fireAt(k) { c[k] -= 2; c[k - 1] = (c[k - 1] || 0) + 1; c[k + 1] = (c[k + 1] || 0) + 1; fired[k] = (fired[k] || 0) + 1; moves++; hot = k; draw(); }
 function step() { var f = firable(); if (!f.length) return false; fireAt(f[Math.floor(Math.random() * f.length)]); return true; }
 play.onclick = async function () { var t = H.token(); while (firable().length) { step(); await H.sleep(m > 4 ? 90 : 170); if (!H.alive(t, el)) return; } hot = null; draw(); };
 function draw() {
  H.clear(g);
  var n = 2 * m + 1, cw = 300 / n, base = 150, f = firable(), over = !f.length;
  txt(g, 4, 178, 'site', 9.5, '#5f6670', 'start'); txt(g, 4, 196, 'fired', 9.5, ACC, 'start');
  if (over) txt(g, 4, 213, 'formula', 9.5, GRN, 'start');
  for (var k = -m; k <= m; k++) (function (k) {
   var x = 38 + (k + m + 0.5) * cw, gg = s('g', {}, g);
   s('rect', { x: x - cw / 2 + 1, y: 4, width: cw - 2, height: base, rx: 6, fill: k === hot ? '#e0e7ff' : f.indexOf(k) >= 0 ? '#f5f6ff' : 'transparent' }, gg);
   s('line', { x1: x - cw / 2 + 3, y1: base + 3, x2: x + cw / 2 - 3, y2: base + 3, stroke: '#c9c9c0', 'stroke-width': 2 }, gg);
   var nn = c[k] || 0, stp = Math.min(10, (base - 10) / Math.max(1, nn));
   for (var i = 0; i < nn; i++) s('circle', { cx: x, cy: base - 4 - i * stp, r: Math.min(4.2, cw * 0.18), fill: MUT }, gg);
   txt(gg, x, 178, M(k), 10, k === 0 ? INK : '#5f6670');
   txt(gg, x, 196, String(fired[k] || 0), 10.5, ACC, 'middle', 600);
   if (over) txt(gg, x, 213, String(fires(m, k)), 10.5, (fired[k] || 0) === fires(m, k) ? GRN : ORA, 'middle', 600);
   if (nn >= 2) tapable(gg, 'Fire site ' + M(k), function () { H.token(); fireAt(k); });
  })(k);
  bOne.disabled = over;
  if (over) {
   var ok = true; for (var k2 = -m; k2 <= m; k2++) if ((fired[k2] || 0) !== fires(m, k2) || (c[k2] || 0) !== (k2 ? 1 : 0)) ok = false;
   CF.set(cap, '<b>Stopped</b> after ' + moves + ' firings with ' + (ok ? '<b>one chip at each site</b> from ' + M(-m) + ' to ' + M(-1) + ' and 1 to ' + m + ', and site 0 empty (Theorem 2.4).' : 'an unexpected ending.') + ' The fire counts match the formula $\\binom{m-|k|+1}{2}$ of Theorem 2.5 in the green row' + (ok ? '' : ' (check)') + '. Start again with a different order: the same counts come out.');
  } else CF.set(cap, (moves ? moves + ' firing' + (moves > 1 ? 's' : '') + ' so far. ' : '') + 'The chips are identical. Any site with 2 or more chips may fire (tap it, or let the computer choose): one chip goes each way. The blue row counts how often each site has fired.');
 }
 reset();
};

/* =====================================================================
   counts: how often each site fires, checked by simulation
   ===================================================================== */
VIZ.counts = function (el) {
 var m = 5, sim = null, games = 0, good = 0;
 var slot = el2('div', ''); el.appendChild(slot);
 H.slider(slot, '$m=$<b class="v"></b>', 1, 8, 1, m, function (v) { m = v; sim = null; games = 0; good = 0; draw(); }, function (v) { return v + ' (' + 2 * v + ' chips)'; });
 var svg = H.svgBox(el, 340, 220, 'How many times each site fires');
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var play = H.playButton('Run a random game'); bar.appendChild(play);
 CF.btn(bar, 'Run 50 games', function () { H.token(); for (var i = 0; i < 50; i++) { var r = game(m, nextSeed()); check(r.log); sim = countOf(r.log, r.log.length); } draw(); });
 function countOf(log, upto) { var o = {}; for (var t = 0; t < upto; t++) o[log[t].site] = (o[log[t].site] || 0) + 1; return o; }
 function check(log) { games++; var o = countOf(log, log.length), ok = true; for (var k = -m - 1; k <= m + 1; k++) if ((o[k] || 0) !== fires(m, k)) ok = false; if (ok) good++; }
 function total() { var t = 0; for (var k = -m; k <= m; k++) t += fires(m, k); return t; }
 function draw(nowMoves) {
  H.clear(g);
  var n = 2 * m + 1, bw = 310 / n, vmax = fires(m, 0), top = 30, base = 186, sc = (base - top) / vmax;
  H.line(g, 24, base, 336, base, 'axis');
  for (var k = -m; k <= m; k++) {
   var v = fires(m, k), x = 26 + (k + m) * bw, hh = v * sc;
   s('rect', { x: x + bw * 0.12, y: base - hh, width: bw * 0.76, height: hh, rx: 3, fill: 'none', stroke: '#9aa3f5', 'stroke-width': 1.4, 'stroke-dasharray': '4 3' }, g);
   if (sim) { var sv = sim[k] || 0; s('rect', { x: x + bw * 0.12, y: base - sv * sc, width: bw * 0.76, height: sv * sc, rx: 3, fill: sv === v ? ACC : '#c7cdfa' }, g); }
   txt(g, x + bw / 2, base - hh - 5, String(v), n > 13 ? 9 : 10.5, INK, 'middle', 600);
   txt(g, x + bw / 2, base + 14, M(k), n > 13 ? 8.5 : 10);
  }
  txt(g, 4, 16, 'dashed: formula ' + '(m−|k|+1 choose 2); blue: one random game', 10, '#5f6670', 'start');
  var T = total();
  var lead = 'Site $k$ fires $\\binom{m-|k|+1}{2}$ times, shown by the dashed bars: with $m=' + m + '$ that is ' + T + ' moves in all. ';
  if (nowMoves != null) CF.set(cap, lead + 'Playing a random game: ' + nowMoves + ' of ' + T + ' moves made.');
  else if (games) CF.set(cap, lead + 'Random games played: <b>' + games + '</b>. In <b>' + good + '</b> of them every site fired exactly as the formula says' + (good === games ? ', whatever order the moves came in.' : '.'));
  else CF.set(cap, lead + 'Press <b>Run a random game</b> to fill the bars from a real game with ' + 2 * m + ' labeled chips.');
 }
 play.onclick = async function () {
  var t = H.token(), r = game(m, nextSeed()), L = r.log.length, stepN = Math.max(1, Math.ceil(L / 60));
  for (var i = 0; i <= L; i += stepN) { sim = countOf(r.log, i); draw(i); await H.sleep(40); if (!H.alive(t, el)) return; }
  sim = countOf(r.log, L); check(r.log); draw();
 };
 draw();
};

/* =====================================================================
   ledger0 / ledgerx: the chip ledgers of Lemma 2.6
   ===================================================================== */
function ledgerPicture(el, getNums, simCheck, intro) {
 var svg = H.svgBox(el, 340, 150, 'Chips that must leave the site compared with chips that can arrive');
 var g = s('g', {}, svg);
 var tab = el2('div', ''); tab.className = 'cf-ledger'; el.appendChild(tab);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var play = H.playButton('Count the neighbour firings'); bar.appendChild(play);
 CF.btn(bar, 'Check with a random game', function () { H.token(); CF.set(cap, simCheck()); });
 var shownN = null;
 function draw() {
  var d = getNums(); H.clear(g);
  var out = 2 * d.F, sc = 300 / out, x0 = 20, n = shownN == null ? d.U : shownN;
  txt(g, x0, 16, 'Must have left by the end of its last firing: ' + out, 11, INK, 'start', 600);
  s('rect', { x: x0, y: 22, width: 2 * (d.F - 1) * sc, height: 22, fill: '#fed7aa', stroke: ORA }, g);
  s('rect', { x: x0 + 2 * (d.F - 1) * sc, y: 22, width: 2 * sc, height: 22, fill: ORA, stroke: '#9a3412' }, g);
  txt(g, x0 + 4, 37, 'lost earlier: ' + 2 * (d.F - 1), 10, d.F > 1 ? '#9a3412' : '#fff', 'start', 600);
  txt(g, x0 + out * sc + 4, 37, '+2', 10, '#9a3412', 'start', 700);
  txt(g, x0, 72, 'Can have arrived: ' + (d.S ? 'start ' + d.S + ' + ' : '') + 'neighbour firings ' + n, 11, INK, 'start', 600);
  if (d.S) { s('rect', { x: x0, y: 78, width: d.S * sc, height: 22, fill: '#e7e7e1', stroke: MUT }, g); txt(g, x0 + 4, 93, 'start ' + d.S, 10, INK, 'start', 600); }
  var w1 = sc;
  for (var i = 0; i < d.U; i++) s('rect', { x: x0 + (d.S + i) * sc, y: 78, width: w1, height: 22, fill: i < n ? '#c7cdfa' : 'none', stroke: i < n ? ACC : '#d4d4cc', 'stroke-width': w1 > 4 ? 0.8 : 0.3 }, g);
  if (d.extra) { var xe = x0 + (d.S + d.U) * sc; s('rect', { x: xe + 3, y: 78, width: Math.max(6, sc), height: 22, fill: '#fff', stroke: MUT, 'stroke-dasharray': '2 2' }, g); txt(g, 336, 118, '1 neighbour firing comes after (dashed)', 9.5, '#5f6670', 'end'); }
  var full = n === d.U;
  s('line', { x1: x0 + out * sc, y1: 18, x2: x0 + out * sc, y2: 104, stroke: full ? GRN : '#9ca3af', 'stroke-width': 1.6, 'stroke-dasharray': '4 3' }, g);
  if (full) txt(g, 170, 140, 'exactly enough: no spare chip anywhere', 11.5, GRN, 'middle', 700);
  tab.innerHTML = d.rows.map(function (r) { return '<span' + (r[2] ? ' class="tot"' : '') + '>' + r[0] + '</span><span' + (r[2] ? ' class="tot"' : '') + ' style="text-align:right">' + r[1] + '</span>'; }).join('');
  H.math(tab);
  if (shownN == null) CF.set(cap, intro(d));
 }
 play.onclick = async function () {
  var t = H.token(), d = getNums(), stp = Math.max(1, Math.ceil(d.U / 30));
  for (var i = 0; i <= d.U; i += stp) { shownN = i; draw(); CF.set(cap, 'Each firing at a neighbour sends one chip here. Counted so far: ' + i + ' of the ' + d.U + ' available.'); await H.sleep(70); if (!H.alive(t, el)) return; }
  shownN = null; draw();
 };
 return { draw: function () { shownN = null; draw(); } };
}
VIZ.ledger0 = function (el) {
 var m = 5;
 var slot = el2('div', ''); el.appendChild(slot);
 H.slider(slot, '$m=$<b class="v"></b>', 2, 8, 1, m, function (v) { m = v; P.draw(); }, function (v) { return v + ' (' + 2 * v + ' chips)'; });
 function nums() {
  var F = fires(m, 0), N1 = fires(m, 1);
  return { F: F, S: 2 * m, U: 2 * N1, rows: [
   ['Site 0 fires $\\binom{m+1}{2}$ times', F],
   ['Sites $1$ and $-1$ fire $\\binom{m}{2}$ times each', N1 + ' + ' + N1],
   ['Chips lost before its last firing, $2\\left(\\binom{m+1}{2}-1\\right)$', 2 * (F - 1)],
   ['Chips needed for the last firing', 2],
   ['Chips it started with', 2 * m],
   ['So it must receive at least', 2 * F - 2 * m, true],
   ['Its neighbours can send at most (one per firing)', 2 * N1, true]] };
 }
 var P = ledgerPicture(el, nums, function () {
  var r = game(m, nextSeed()), last = -1, nb = 0, totNb = 0;
  r.log.forEach(function (mv, t) { if (mv.site === 0) last = t; });
  r.log.forEach(function (mv, t) { if (Math.abs(mv.site) === 1) { totNb++; if (t < last) nb++; } });
  return 'A random game with ' + 2 * m + ' chips: the last firing at site 0 was move ' + (last + 1) + ' of ' + r.log.length + '. Before it, <b>' + nb + ' of the ' + totNb + '</b> firings at sites $\\pm1$ had happened, and it fired with <b>' + r.log[last].present + ' chips</b> present. Press again for another game.';
 }, function (d) { return 'The bottom bar can only reach the dashed line if <b>every</b> firing at sites $\\pm1$ comes before the last firing at site 0, the move $(0,0)$. With no chip to spare, $(0,0)$ fires with exactly 2 chips. Move the slider: it is a tie for every $m$, since $2\\binom{m+1}{2}-2m=(m-1)m=2\\binom{m}{2}$.'; });
 P.draw();
};
VIZ.ledgerx = function (el) {
 var m = 5, x = 2, sx;
 var slot = el2('div', ''); el.appendChild(slot);
 H.slider(slot, '$m=$<b class="v"></b>', 2, 8, 1, m, function (v) { m = v; if (x > m - 1) x = m - 1; sx.max = String(m - 1); sx.value = String(x); sx.show(); P.draw(); }, function (v) { return v + ' (' + 2 * v + ' chips)'; });
 sx = H.slider(slot, 'site $x=$<b class="v"></b>', 1, m - 1, 1, x, function (v) { x = Math.min(v, m - 1); P.draw(); });
 function nums() {
  var a = m - x, F = fires(m, x), Nl = fires(m, x - 1), Nr = fires(m, x + 1);
  return { F: F, S: 0, U: Nl + Nr - 1, extra: true, rows: [
   ['Site $x=' + x + '$ fires $\\binom{m-x+1}{2}$ times', F],
   ['Chips lost before its last firing', 2 * (F - 1)],
   ['Chips needed for the last firing (it started with none)', 2],
   ['So it must receive at least $(m-x)(m-x+1)$', 2 * F, true],
   ['Sites $' + (x - 1) + '$ and $' + (x + 1) + '$ fire', Nl + ' + ' + Nr],
   ['One of those (the last at site $' + (x - 1) + '$) comes after', '−1'],
   ['So at most $(m-x+1)(m-x)$ arrive in time', Nl + Nr - 1, true]], a: a };
 }
 var P = ledgerPicture(el, nums, function () {
  var r = game(m, nextSeed()), last = -1, lastL = -1, nb = 0, totNb = 0;
  r.log.forEach(function (mv, t) { if (mv.site === x) last = t; if (mv.site === x - 1) lastL = t; });
  r.log.forEach(function (mv, t) { if (Math.abs(mv.site - x) === 1) { totNb++; if (t < last) nb++; } });
  return 'A random game with ' + 2 * m + ' chips: the last firing at site ' + x + ' was move ' + (last + 1) + ' of ' + r.log.length + '. Before it, <b>' + nb + ' of the ' + totNb + '</b> firings at sites ' + (x - 1) + ' and ' + (x + 1) + ' had happened; the one after was ' + (lastL > last ? 'the last firing at site ' + (x - 1) : 'a different one') + '. It fired with <b>' + r.log[last].present + ' chips</b>. Press again for another game.';
 }, function (d) { return 'Site $x$ starts empty, so every chip it fires must first arrive from sites $x\\pm1$. The two bars tie exactly: all neighbour firings but one must come before the last firing at site $x$, and that firing has exactly 2 chips. (The paper calls this move $(0,x)$; in grid coordinates $(0,x)$ is at site $-x$, the mirror image, which works the same way.)'; });
 P.draw();
};

/* =====================================================================
   induction: Lemma 2.6 proved row by row (film)
   ===================================================================== */
VIZ.induction = function (el) {
 var m = 5;
 var holder = el2('div', ''); el.appendChild(holder);
 H.seg(el, 'Number of chips', [[4, '8 chips'], [5, '10 chips']], m, function (v) { m = v; build(); });
 el.insertBefore(el.lastChild, holder);
 function build() {
  H.clear(holder);
  /* the steps: which edges (above which node) each step proves */
  var steps = [{ x: 0, y: 0, kind: 'base' }], x, y, k;
  for (k = 1; k <= m - 1; k++) { steps.push({ x: k, y: 0, kind: 'edge' }); steps.push({ x: 0, y: k, kind: 'edge' }); }
  for (k = 2; k <= 2 * m - 2; k++) for (x = 1; x < k; x++) { y = k - x; if (x <= m - 1 && y <= m - 1) steps.push({ x: x, y: y, kind: 'main', row: k }); }
  var t0 = 4, tb = 1.1, tm = 1.0, nb = 2 * (m - 1), T = [];
  steps.forEach(function (st, i) { st.t = i === 0 ? 1 : i <= nb ? t0 + (i - 1) * tb : t0 + nb * tb + 2 + (i - 1 - nb) * tm; });
  var dur = Math.ceil(steps[steps.length - 1].t + 4);
  var caps = [[0, 'The diamond of the last ' + m * m + ' moves with ' + 2 * m + ' chips. Grey lines are the edges still to be proved. An edge means: the upper move must happen <b>before</b> the lower one.'],
   [1, '<b>Base case.</b> Counting chips at site 0 shows its last move $(0,0)$ must come after the last moves at sites $\\pm1$, $(1,0)$ and $(0,1)$, and it fires with exactly 2 chips (black dot).'],
   [t0, '<b>The bottom edges.</b> Assume the last move at a site is known to come before the last move at the next site in. The chip count at that site then forces two more edges above it, going outwards along both lower borders.'],
   [t0 + nb * tb, 'Now both lower borders are done, together with the little 1 by 1 diamond at the bottom.'],
   [t0 + nb * tb + 2, '<b>Main step, row by row.</b> For a move $(x,y)$, the four edges just below it (green) are already known. Its site loses 2 chips at $(x,y)$ and gains 2 before $(x-1,y-1)$, which has 2 chips; so $(x,y)$ has exactly 2 chips, and the moves above it, $(x+1,y)$ and $(x,y+1)$, must come first (blue).'],
   [steps[steps.length - 1].t + 1.2, '<b>The whole diamond is proved:</b> every one of these ' + m * m + ' moves happens in this order in every game, each with exactly 2 chips present. That is Lemma 2.6.']];
  H.film(holder, { w: 340, h: 260, dur: dur, label: 'The edges of the diamond proved step by step', caps: caps,
   intro: 'Press play to watch Lemma 2.6 being proved, edge by edge, for ' + 2 * m + ' chips.',
   setup: function (svg) {
    var Pt = gridPos(170, 236, m === 5 ? 34 : 38, m === 5 ? 25 : 29), st = { edges: [], nodes: {}, rings: [] };
    for (var k2 = -(m - 1); k2 <= m - 1; k2++) txt(svg, 170 + k2 * (m === 5 ? 34 : 38), 256, M(k2), 9.5);
    for (var x2 = 0; x2 < m; x2++) for (var y2 = 0; y2 < m; y2++) {
     var p = Pt(x2, y2);
     [[1, 0], [0, 1]].forEach(function (dd) { var xx = x2 + dd[0], yy = y2 + dd[1]; if (xx > m - 1 || yy > m - 1) return; var q = Pt(xx, yy); st.edges.push({ lo: [x2, y2], hi: [xx, yy], el: s('line', { x1: p[0], y1: p[1], x2: q[0], y2: q[1], stroke: '#d4d4cc', 'stroke-width': 2, 'stroke-linecap': 'round' }, svg) }); });
    }
    for (x2 = 0; x2 < m; x2++) for (y2 = 0; y2 < m; y2++) { var p2 = Pt(x2, y2); st.nodes[x2 + ',' + y2] = s('circle', { cx: p2[0], cy: p2[1], r: 6.5, fill: '#fff', stroke: INK, 'stroke-width': 1.5 }, svg); }
    st.lab = txt(svg, 6, 16, '', 11, INK, 'start', 600);
    st.Pt = Pt;
    return st;
   },
   draw: function (st, t) {
    var doneAt = {}, cur = null;
    steps.forEach(function (sp) { if (t >= sp.t) { doneAt[sp.x + ',' + sp.y] = sp; cur = sp; } });
    if (cur && t > cur.t + (cur.kind === 'main' ? tm : tb) && cur === steps[steps.length - 1]) cur = null;
    st.edges.forEach(function (e) {
     var lo = e.lo[0] + ',' + e.lo[1], dn = doneAt[lo], col = '#d4d4cc', w = 2;
     if (dn) { col = INK; w = 2.2; }
     if (cur && lo === cur.x + ',' + cur.y) { col = ACC; w = 3.6; }
     if (cur && cur.kind === 'main') { /* the four edges below cur */
      var X = cur.x, Y = cur.y, lx = e.lo[0], ly = e.lo[1], hx = e.hi[0], hy = e.hi[1];
      var below = (hx === X && hy === Y) || (lx === X - 1 && ly === Y - 1);
      if (below) { col = GRN; w = 3.6; }
     }
     e.el.setAttribute('stroke', col); e.el.setAttribute('stroke-width', w);
    });
    for (var kk in st.nodes) { var on = cur && kk === cur.x + ',' + cur.y; st.nodes[kk].setAttribute('fill', on ? ORA : doneAt[kk] ? INK : '#fff'); st.nodes[kk].setAttribute('r', on ? 8 : 6.5); }
    st.lab.textContent = cur ? (cur.kind === 'base' ? 'base case: move (0,0)' : cur.kind === 'edge' ? 'border: move (' + cur.x + ',' + cur.y + '), site ' + M(cur.x - cur.y) : 'row ' + cur.row + ': move (' + cur.x + ',' + cur.y + ')') : (t > 0.5 ? 'proved: ' + Object.keys(doneAt).length + ' of ' + m * m + ' moves' : '');
   } });
 }
 build();
};

/* =====================================================================
   diamondrun: random games, the diamond moves always have 2 chips
   ===================================================================== */
VIZ.diamondrun = function (el) {
 var m = 5, games = 0, dmoves = 0, two = 0, inOrder = 0, L = CF.labels(10, true);
 var holder = el2('div', ''); el.appendChild(holder);
 var board = CF.board(holder, { lo: -5, hi: 5, w: 340, h: 150, r: 9, colourOf: CF.rangeColour(L), label: 'A random game with 10 chips' });
 var svg = H.svgBox(el, 340, 170, 'The diamond of the last 25 moves, lit up as they happen');
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var play = H.playButton('Run a random game'); bar.appendChild(play);
 CF.btn(bar, 'Run 50 games', function () { H.token(); for (var i = 0; i < 50; i++) tally(game(m, nextSeed())); drawGrid({}, null); board.draw(CF.start(L, 0), {}); say(); });
 var foot = CF.cap(el, '');
 var Pt = gridPos(170, 150, 32, 16.5);
 function tally(r) {
  games++;
  var seen = {};
  r.log.forEach(function (mv) {
   var x = mv.xy[0], y = mv.xy[1]; if (x > m - 1 || y > m - 1) return;
   dmoves++; if (mv.present === 2) two++;
   var ok = (x + 1 > m - 1 || seen[(x + 1) + ',' + y]) && (y + 1 > m - 1 || seen[x + ',' + (y + 1)]);
   if (ok) inOrder++;
   seen[x + ',' + y] = 1;
  });
 }
 function drawGrid(done, cur) {
  H.clear(g);
  for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
   var p = Pt(x, y);
   if (x + 1 < m) { var q = Pt(x + 1, y); s('line', { x1: p[0], y1: p[1], x2: q[0], y2: q[1], stroke: done[x + ',' + y] && done[(x + 1) + ',' + y] ? INK : '#d4d4cc', 'stroke-width': 1.8 }, g); }
   if (y + 1 < m) { var q2 = Pt(x, y + 1); s('line', { x1: p[0], y1: p[1], x2: q2[0], y2: q2[1], stroke: done[x + ',' + y] && done[x + ',' + (y + 1)] ? INK : '#d4d4cc', 'stroke-width': 1.8 }, g); }
  }
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) {
   var p2 = Pt(x, y), d = done[x + ',' + y], on = cur && cur[0] === x && cur[1] === y;
   s('circle', { cx: p2[0], cy: p2[1], r: on ? 9.5 : 8, fill: on ? ORA : d ? (d === 2 ? INK : '#c2410c') : '#fff', stroke: on ? '#9a3412' : INK, 'stroke-width': 1.4 }, g);
   if (d) txt(g, p2[0], p2[1] + 3.6, String(d), 9.5, '#fff', 'middle', 700);
  }
  for (var k = -4; k <= 4; k++) txt(g, 170 + k * 32, 168, M(k), 9);
 }
 function say(extra) {
  if (!games) { CF.set(cap, 'Each dot is one of the last 25 moves of a game with 10 chips, at its grid position. Press <b>Run a random game</b>: the moves play on the board, and each time a diamond move happens its dot lights up and shows how many chips its site had when it fired.'); CF.set(foot, ''); return; }
  CF.set(cap, extra || 'The dots light up from the top of the diamond down, each move only after the two above it, and every one shows <b>2</b>.');
  CF.set(foot, 'Games so far: <b>' + games + '</b>. Diamond moves seen: ' + dmoves + '; fired with exactly 2 chips: <b>' + two + '</b>; came after the moves just above them: <b>' + inOrder + '</b>.');
 }
 play.onclick = async function () {
  var t = H.token(), r = game(m, nextSeed()), done = {};
  drawGrid(done, null); board.draw(r.start, {});
  var firstD = -1;
  for (var i = 0; i < r.log.length; i++) {
   var mv = r.log[i], x = mv.xy[0], y = mv.xy[1], inD = x <= m - 1 && y <= m - 1;
   if (inD && firstD < 0) { firstD = i; say('Move ' + (i + 1) + ' of ' + r.log.length + ' is the first diamond move, at the top of the diamond. A few moves near the corners of the diamond may still come later.'); }
   var ch = {}; mv.chosen.forEach(function (c) { ch[c] = 1; });
   board.draw(mv.before, { site: mv.site, chips: ch });
   if (inD) { done[x + ',' + y] = mv.present; drawGrid(done, [x, y]); }
   else if (i % 3 === 0) CF.set(cap, 'Move ' + (i + 1) + ' of ' + r.log.length + ': still above the diamond (site ' + M(mv.site) + ', ' + mv.present + ' chips there).');
   await H.sleep(inD ? 420 : 70); if (!H.alive(t, el)) return;
   board.draw(mv.after, {});
  }
  drawGrid(done, null); tally(r); say('<b>Game over, sorted.</b> All 25 diamond moves fired with exactly 2 chips, each after the two moves just above it. Run more games: it never fails.');
 };
 drawGrid({}, null); board.draw(CF.start(L, 0), {}); say();
};

/* =====================================================================
   corner: chips present at every move, over many games (heat map)
   ===================================================================== */
VIZ.corner = function (el) {
 var n = 10, P, view, idx, stats, games;
 H.seg(el, 'Number of chips', [[8, '8 chips'], [10, '10 chips'], [12, '12 chips']], n, function (v) { n = v; build(); });
 var holder = el2('div', ''); el.appendChild(holder);
 var leg = el2('div', ''); leg.className = 'cf-legend'; el.appendChild(leg);
 leg.innerHTML = '<span><i style="background:#111216;border-color:#111216"></i>always 2 chips</span><span><i style="background:#fdba74;border-color:#ea580c"></i>up to 3</span><span><i style="background:#fb923c;border-color:#c2410c"></i>up to 4</span><span><i style="background:#9a3412;border-color:#9a3412"></i>5 or more</span><span><i style="background:#fff"></i>not run yet</span>';
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 CF.btn(bar, 'Run 1 game', function () { H.token(); run(1); }, 'primary');
 CF.btn(bar, 'Run 50 games', function () { H.token(); run(50); });
 var picked = null;
 function build() {
  H.clear(holder); P = CF.poset('line' + n); idx = {}; games = 0; picked = null;
  P.moves.forEach(function (mv, i) { idx[mv[0] + ',' + mv[1]] = i; });
  stats = P.moves.map(function () { return {}; });
  view = CF.posetView(holder, P, { w: 340, m: n / 2, maxH: n > 10 ? 380 : 330, label: 'Firing-order poset for ' + n + ' chips coloured by how many chips were present at each move', onPick: function (a) { picked = a; paint(); say(); } });
  paint(); say();
 }
 function run(k) {
  for (var i = 0; i < k; i++) {
   var r = CF.run(CF.start(CF.labels(n, true), 0), CF.LINE, CF.rng(nextSeed())), nm = CF.namesFromEnd(r.log);
   r.log.forEach(function (mv, t) { var a = idx[nm[t][0] + ',' + nm[t][1]]; stats[a][mv.present] = (stats[a][mv.present] || 0) + 1; });
   games++;
  }
  paint(); say();
 }
 function maxOf(st) { var ks = Object.keys(st).map(Number); return ks.length ? Math.max.apply(null, ks) : 0; }
 function minOf(st) { var ks = Object.keys(st).map(Number); return ks.length ? Math.min.apply(null, ks) : 0; }
 function paint() {
  view.nodes.forEach(function (gN, a) {
   var c = gN.querySelector('circle'), mx = maxOf(stats[a]), fill = '#fff', stroke = MUT;
   if (mx === 2) { fill = INK; stroke = INK; } else if (mx === 3) { fill = '#fdba74'; stroke = ORA; } else if (mx === 4) { fill = '#fb923c'; stroke = '#c2410c'; } else if (mx >= 5) { fill = '#9a3412'; stroke = '#9a3412'; }
   c.style.fill = fill; c.style.stroke = a === picked ? ACC : stroke; c.style.strokeWidth = a === picked ? '3' : '1.3';
  });
 }
 function say() {
  if (picked !== null) {
   var mv = P.moves[picked], st = stats[picked], tot = 0; for (var q in st) tot += st[q];
   var inD = view.inDiamond(picked), xy = CF.xyOf(picked);
   var parts = Object.keys(st).map(Number).sort(function (a, b) { return a - b; }).map(function (v) { return '<b>' + v + '</b> chips in ' + st[v] + ' game' + (st[v] > 1 ? 's' : ''); });
   CF.set(cap, 'Move $' + nameTex(mv[0], mv[1]) + '$ (site ' + M(mv[0]) + (inD ? ', grid point $(' + xy[0] + ',' + xy[1] + ')$, inside the diamond' : ', outside the diamond') + '). ' + (tot ? 'Chips present at its site when it fired: ' + parts.join(', ') + '.' : 'Run some games first.') + ' The blue lines trace what must come before and after it.');
   return;
  }
  if (!games) { CF.set(cap, 'The whole firing-order poset for ' + n + ' chips, last moves at the bottom; the diamond is drawn in black lines. Run random games: each move is coloured by the <b>largest</b> number of chips its site had when it fired. Then tap a dot for the details.'); return; }
  var outside2 = 0, outside = 0, inside = 0, inside2 = 0;
  P.moves.forEach(function (_, a) { var mx = maxOf(stats[a]), mn = minOf(stats[a]); if (view.inDiamond(a)) { inside++; if (mx === 2 && mn === 2) inside2++; } else { outside++; if (mx === 2) outside2++; } });
  CF.set(cap, 'Games run: <b>' + games + '</b>. Inside the diamond, <b>' + inside2 + ' of ' + inside + '</b> moves always had exactly 2 chips. Outside it, ' + (outside - outside2) + ' of ' + outside + ' moves have already been seen with 3 or more chips: the grid argument breaks at the corners (Remark 2.7). Tap any dot.');
 }
 build();
};

/* =====================================================================
   reach: Lemma 2.8, how far each chip ever gets
   ===================================================================== */
VIZ.reach = function (el) {
 var m = 5, L = CF.labels(10, true), col = CF.rangeColour(L), games = 0, best = {}, touch = {};
 var svg = H.svgBox(el, 340, 270, 'For each chip, the furthest it has got towards the far side, against the bound of Lemma 2.8');
 var g = s('g', {}, svg), gDot = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var play = H.playButton('Run a random game'); bar.appendChild(play);
 CF.btn(bar, 'Run 100 games', function () { H.token(); for (var i = 0; i < 100; i++) { var r = game(m, nextSeed()); record(r); } draw(null, null); say(); });
 CF.btn(bar, 'Reset', function () { H.token(); games = 0; best = {}; touch = {}; draw(null, null); say(); });
 var X0 = 52, CW = 21, rowH = 23, top = 30;
 function X(k) { return X0 + (k + 5) * CW; }
 function bound(c) { return c < 0 ? c + m : c - m; }
 function far(c, a, b) { return c < 0 ? Math.max(a, b) : Math.min(a, b); }
 function record(r) {
  games++;
  var reach = {}; L.forEach(function (c) { reach[c] = 0; });
  r.log.forEach(function (mv) { var p = posOf(mv.after); L.forEach(function (c) { reach[c] = far(c, reach[c], p[c]); }); });
  L.forEach(function (c) { best[c] = best[c] == null ? reach[c] : far(c, best[c], reach[c]); if (reach[c] === bound(c)) touch[c] = (touch[c] || 0) + 1; });
 }
 function draw(pos, trail) {
  H.clear(g); H.clear(gDot);
  for (var k = -5; k <= 5; k++) { txt(g, X(k), 18, M(k), 9.5, k === 0 ? INK : '#5f6670'); s('line', { x1: X(k), y1: 24, x2: X(k), y2: top + 10 * rowH - 6, stroke: '#f0f0ea', 'stroke-width': 1 }, g); }
  txt(g, 4, 18, 'chip', 9.5, '#5f6670', 'start');
  txt(g, 336, 18, 'furthest', 9.5, '#5f6670', 'end');
  L.forEach(function (c, i) {
   var y = top + i * rowH + 6, b = bound(c), cc = col(c);
   txt(g, 22, y + 4, M(c), 11, INK, 'middle', 700);
   s('line', { x1: X(-5), y1: y, x2: X(5), y2: y, stroke: '#e4e4de', 'stroke-width': 2 }, g);
   /* forbidden side */
   var fx = c < 0 ? X(b) + CW / 2 : X(-5) - CW / 2, fw = c < 0 ? X(5) + CW / 2 - fx : X(b) - CW / 2 - fx;
   if (fw > 0) s('rect', { x: fx, y: y - 8, width: fw, height: 16, fill: '#fee2e2', opacity: 0.7 }, g);
   var wx = c < 0 ? X(b) + CW / 2 : X(b) - CW / 2;
   s('line', { x1: wx, y1: y - 10, x2: wx, y2: y + 10, stroke: '#dc2626', 'stroke-width': 2.2 }, g);
   if (trail) { var a = trail[c]; s('rect', { x: X(Math.min(a[0], a[1])) - 6, y: y - 4, width: X(Math.max(a[0], a[1])) - X(Math.min(a[0], a[1])) + 12, height: 8, rx: 4, fill: cc[1], opacity: 0.25 }, g); }
   if (best[c] != null) { var bx = X(best[c]); s('path', { d: 'M' + bx + ' ' + (y - 11) + 'l-5 -6h10z', fill: INK }, g); }
   txt(g, 336, y + 4, best[c] == null ? '' : M(best[c]) + ' / ' + M(b), 10.5, best[c] === b ? '#b91c1c' : INK, 'end', 600);
   if (pos) s('circle', { cx: X(pos[c]), cy: y, r: 7, fill: cc[0], stroke: cc[1], 'stroke-width': 1.6 }, gDot);
  });
  txt(g, 170, top + 10 * rowH + 8, 'red line: the bound; triangle: furthest point seen in any game', 9.5, '#5f6670');
 }
 function say(extra) {
  var base = 'Lemma 2.8: a negative chip $k$ never gets further right than $k+m$, a positive chip never further left than $k-m$ (here $m=5$). The red line marks that bound; the pink side is never entered.';
  if (!games) { CF.set(cap, base + ' Press <b>Run a random game</b>.'); return; }
  var crossed = L.filter(function (c) { return c < 0 ? best[c] > bound(c) : best[c] < bound(c); }).length;
  var t1 = L.filter(function (c) { return touch[c]; }).map(function (c) { return M(c) + ' (' + Math.round(100 * touch[c] / games) + '%)'; });
  CF.set(cap, (extra ? extra + ' ' : '') + 'Games: <b>' + games + '</b>. Chips that ever crossed their bound: <b>' + crossed + '</b>. Chips that touched it, with how often: ' + (t1.length ? t1.join(', ') : 'none') + '. The column on the right shows furthest / bound. (Chips ' + M(-5) + ' and 5 start on their bound, site 0.)');
 }
 play.onclick = async function () {
  var t = H.token(), r = game(m, nextSeed()), trail = {}, p0 = posOf(r.start);
  L.forEach(function (c) { trail[c] = [0, 0]; });
  draw(p0, trail);
  for (var i = 0; i < r.log.length; i++) {
   var p = posOf(r.log[i].after);
   L.forEach(function (c) { trail[c] = [Math.min(trail[c][0], p[c]), Math.max(trail[c][1], p[c])]; });
   draw(p, trail);
   CF.set(cap, 'Move ' + (i + 1) + ' of ' + r.log.length + '. The shaded bar shows where each chip has been so far in this game.');
   await H.sleep(90); if (!H.alive(t, el)) return;
  }
  record(r); draw(posOf(r.final), trail); say('<b>Finished:</b> every chip stayed on its own side of the red line.');
 };
 draw(null, null); say();
};

/* =====================================================================
   smallest: the induction idea of Lemma 2.8
   ===================================================================== */
VIZ.smallest = function (el) {
 var m = 4, L = CF.labels(8, true), follow = -m, st, hist, pickSite = null, pick = {}, rnd = CF.rng(41), highest;
 H.seg(el, 'Follow chip', L.filter(function (c) { return c < 0; }).map(function (c) { return [c, 'chip ' + M(c)]; }), follow, function (v) { follow = v; build(true); });
 var holder = el2('div', ''); el.appendChild(holder);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bR = CF.btn(bar, 'Random move', function () { H.token(); random(); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 var bU = CF.btn(bar, 'Undo', function () { H.token(); if (hist.length > 1) { hist.pop(); st = hist[hist.length - 1]; pickSite = null; pick = {}; show(); } });
 CF.btn(bar, 'Start again', function () { H.token(); build(false); });
 var foot = CF.cap(el, '');
 var board, wallG;
 function colourOf(c) { if (c === follow) return ['#fde68a', INK]; if (c < follow) return ['#ffedd5', ORA]; return c < 0 ? ['#f4f1ea', MUT] : ['#e0e7ff', ACC]; }
 function build(keep) {
  H.clear(holder);
  board = CF.board(holder, { lo: -m, hi: m, w: 340, h: 200, r: 11, colourOf: colourOf, onSite: tapSite, onChip: tapChip, label: 'Game with 8 chips; the followed chip and its bound are marked' });
  var w = follow + m, xw = board.X(w) + board.cw / 2;
  wallG = s('g', { 'pointer-events': 'none' }, board.svg);
  s('rect', { x: xw, y: 6, width: Math.max(0, board.X(m) + board.cw / 2 - xw), height: board.base - 2, fill: '#fee2e2', opacity: 0.55 }, wallG);
  s('line', { x1: xw, y1: 4, x2: xw, y2: board.base + 4, stroke: '#dc2626', 'stroke-width': 2.4, 'stroke-dasharray': '5 3' }, wallG);
  board.svg.insertBefore(wallG, board.svg.firstChild.nextSibling);
  if (!keep || !st) { st = CF.start(L, 0); hist = [st]; }
  pickSite = null; pick = {}; highest = null; show();
 }
 function moveNow(k, chosen) {
  var before = st, wasAtWall = posOf(st)[follow] === follow + m && k === follow + m && chosen.indexOf(follow) >= 0;
  st = CF.fire(st, k, chosen, CF.LINE); hist.push(st); pickSite = null; pick = {};
  show(wasAtWall ? '<b>Chip ' + M(follow) + ' was at its bound and was fired, so it went left</b>: every chip smaller than it was at or left of site ' + (follow + m - 1) + ', so it was the smallest chip there.' : null, before);
 }
 function tapSite(k) {
  H.token(); var here = st[k] || [];
  if (here.length < 2) { show('Site ' + M(k) + ' has ' + here.length + ' chip' + (here.length === 1 ? '' : 's') + '; it needs 2 to fire.'); return; }
  if (here.length === 2) { moveNow(k, here.slice()); return; }
  pickSite = k; pick = {}; show();
 }
 function tapChip(k, c) {
  H.token();
  if (pickSite !== k) { tapSite(k); if (pickSite !== k) return; }
  if (pick[c]) delete pick[c]; else pick[c] = 1;
  var ch = Object.keys(pick).map(Number);
  if (ch.length === 2) { moveNow(k, ch); return; }
  show();
 }
 function random() { var mv = CF.randomMove(st, CF.LINE, rnd); if (!mv) return false; moveNow(mv.site, mv.chosen); return true; }
 play.onclick = async function () { var t = H.token(); while (CF.firable(st, CF.LINE).length) { random(); await H.sleep(380); if (!H.alive(t, el)) return; } };
 function show(msg) {
  var f = CF.firable(st, CF.LINE), ok = {}; f.forEach(function (k) { ok[k] = 1; });
  board.draw(st, { site: pickSite, chips: pick, ok: ok });
  bU.disabled = hist.length < 2; bR.disabled = !f.length;
  var p = posOf(st), w = follow + m;
  highest = null;
  hist.forEach(function (h0) { var q = posOf(h0)[follow]; highest = highest == null ? q : Math.max(highest, q); });
  var smaller = L.filter(function (c) { return c < follow; });
  var smallOk = smaller.every(function (c) { return p[c] <= w - 1; });
  if (msg) CF.set(cap, msg);
  else if (pickSite != null) {
   var here = st[pickSite];
   CF.set(cap, 'Site ' + M(pickSite) + ' has ' + here.length + ' chips: tap two to fire. Whatever you choose, the smaller goes left, so the <b>smallest chip here, ' + M(here[0]) + ', can only ever go left</b>.');
  } else if (!f.length) CF.set(cap, '<b>Finished.</b> Chip ' + M(follow) + ' ended at site ' + M(p[follow]) + ', and never went past its bound, site ' + M(w) + '.');
  else if (p[follow] === w) CF.set(cap, (hist.length < 2 ? 'Tap a highlighted site, then two chips, to fire them yourself. ' : '') + 'Chip ' + M(follow) + ' (yellow) is <b>on its bound</b>, site ' + M(w) + '. ' + (smaller.length ? 'All smaller chips (orange) are at or left of site ' + M(w - 1) + (smallOk ? ' ✓' : '') + ', so chip ' + M(follow) + ' is the smallest chip here and cannot be fired right. Try it.' : 'It is the smallest chip of all, so it can never be fired right.'));
  else CF.set(cap, 'Fire chips yourself: tap a highlighted site, then two chips. The yellow chip ' + M(follow) + ' can never cross the red line at site ' + M(w) + ' $= ' + follow + '+' + m + '$. ' + (smaller.length ? 'The orange chips are the smaller ones; by the induction they stay at or left of site ' + M(w - 1) + '.' : 'It is the smallest chip, so it can never move right at all: it never leaves site 0 or the sites to its left.'));
  CF.set(foot, 'Furthest right chip ' + M(follow) + ' has been in this game: site ' + M(highest) + ' (bound ' + M(w) + '). The same holds in mirror image for the positive chips.');
 }
 build(false);
};

/* =====================================================================
   bounds10: Figure 5, the left and right chips of every diamond move
   ===================================================================== */
VIZ.bounds10 = function (el) {
 var m = 5, L = CF.labels(10, true), pick = [1, 3], last = null, games = 0, checks = 0, fails = 0;
 var holder = el2('div', ''); el.appendChild(holder);
 var board = CF.board(holder, { lo: -5, hi: 5, w: 340, h: 140, r: 9, colourOf: CF.rangeColour(L), label: 'The chips just before the chosen diamond move' });
 var svg = H.svgBox(el, 340, 210, 'Figure 5: each diamond move with its left chip and right chip');
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 CF.btn(bar, 'Test on a random game', function () { H.token(); test(1); }, 'primary');
 CF.btn(bar, 'Test 50 games', function () { H.token(); test(50); });
 var foot = CF.cap(el, '');
 var Pt = gridPos(170, 186, 33, 19);
 function test(k) {
  for (var i = 0; i < k; i++) {
   var r = game(m, nextSeed()), at = {};
   r.log.forEach(function (mv) { if (mv.xy[0] < m && mv.xy[1] < m) at[mv.xy.join(',')] = mv; });
   var res = {};
   for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
    var mv = at[x + ',' + y], p = posOf(mv.before), sx = x - y, okL = p[-(y + 1)] <= sx, okR = p[x + 1] >= sx;
    checks += 2; if (!okL) fails++; if (!okR) fails++;
    res[x + ',' + y] = { mv: mv, okL: okL, okR: okR, pl: p[-(y + 1)], pr: p[x + 1] };
   }
   games++; last = res;
  }
  draw();
 }
 function draw() {
  H.clear(g);
  var X = pick[0], Y = pick[1];
  for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
   var p = Pt(x, y);
   if (x + 1 < m) { var q = Pt(x + 1, y); s('line', { x1: p[0], y1: p[1], x2: q[0], y2: q[1], stroke: '#d4d4cc', 'stroke-width': 1.5 }, g); }
   if (y + 1 < m) { var q2 = Pt(x, y + 1); s('line', { x1: p[0], y1: p[1], x2: q2[0], y2: q2[1], stroke: '#d4d4cc', 'stroke-width': 1.5 }, g); }
  }
  /* the lines y = Y (same left chip) and x = X (same right chip) */
  var a = Pt(0, Y), b = Pt(m - 1, Y); s('line', { x1: a[0], y1: a[1], x2: b[0], y2: b[1], stroke: ORA, 'stroke-width': 5, opacity: 0.25, 'stroke-linecap': 'round' }, g);
  a = Pt(X, 0); b = Pt(X, m - 1); s('line', { x1: a[0], y1: a[1], x2: b[0], y2: b[1], stroke: ACC, 'stroke-width': 5, opacity: 0.25, 'stroke-linecap': 'round' }, g);
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) (function (x, y) {
   var p = Pt(x, y), on = x === X && y === Y, gg = s('g', {}, g), res = last && last[x + ',' + y];
   s('rect', { x: p[0] - 16, y: p[1] - 9, width: 32, height: 18, fill: 'transparent' }, gg);
   s('circle', { cx: p[0], cy: p[1], r: on ? 6.5 : 4.5, fill: on ? INK : res ? (res.okL && res.okR ? GRN : '#dc2626') : '#fff', stroke: INK, 'stroke-width': 1.2 }, gg);
   txt(gg, p[0] - 8, p[1] + 3.5, M(-(y + 1)), 9.5, y === Y ? ORA : '#9a3412', 'end', y === Y ? 700 : 500);
   txt(gg, p[0] + 8, p[1] + 3.5, String(x + 1), 9.5, x === X ? ACC : '#1b23b8', 'start', x === X ? 700 : 500);
   tapable(gg, 'Move (' + x + ', ' + y + ') at site ' + M(x - y), function () { H.token(); pick = [x, y]; draw(); });
  })(x, y);
  for (var k = -4; k <= 4; k++) txt(g, 170 + k * 33, 206, M(k), 9);
  var sx = X - Y, lc = -(Y + 1), rc = X + 1, res = last && last[X + ',' + Y];
  var txt0 = 'Move $(' + X + ',' + Y + ')$ at site ' + M(sx) + '. Written on its left is chip ' + M(lc) + ', which must be at or <b>left</b> of site ' + M(sx) + ' when the move happens; on its right chip ' + rc + ', which must be at or <b>right</b> of it (Lemma 2.9). Chip ' + M(lc) + ' is written along the whole orange line, chip ' + rc + ' along the blue line.';
  if (res) {
   var ch = {}; ch[lc] = 1; ch[rc] = 1;
   board.draw(res.mv.before, { site: sx, chips: ch });
   txt0 += ' <b>In the last game tested</b>, just before this move (board above): chip ' + M(lc) + ' was at ' + M(res.pl) + (res.okL ? ' ✓' : ' ✗') + ' and chip ' + rc + ' at ' + M(res.pr) + (res.okR ? ' ✓' : ' ✗') + '.';
  } else board.draw(CF.start(L, 0), {});
  CF.set(cap, 'Tap any move of the diamond. ' + txt0);
  CF.set(foot, games ? 'Games tested: <b>' + games + '</b>; bounds checked: ' + checks + '; broken: <b>' + fails + '</b>.' : 'Press <b>Test on a random game</b> to check all 50 bounds in a real game.');
 }
 draw();
};

/* =====================================================================
   slot: the last moves slot every chip into its final place
   ===================================================================== */
VIZ.slot = function (el) {
 var m = 5, L = CF.labels(10, true), r, lasts, i, homes;
 var holder = el2('div', ''); el.appendChild(holder);
 var board = CF.board(holder, { lo: -5, hi: 5, w: 340, h: 170, r: 10, colourOf: CF.rangeColour(L), label: 'Chips just before each last move' });
 var gHome = s('g', {}, board.svg);
 var svg = H.svgBox(el, 340, 70, 'The bottom row of the diamond: the last move at each site and the chip it puts in place');
 var mk = arrowDef(svg, GRN);
 var g = s('g', {}, svg);
 var cap = CF.cap(el, ''), bar = CF.bar(el);
 var bN = CF.btn(bar, 'Next last move', function () { H.token(); go(i + 1); }, 'primary');
 var play = H.playButton('Play'); bar.appendChild(play);
 CF.btn(bar, 'New game', function () { H.token(); newGame(); });
 function newGame() {
  r = game(m, nextSeed());
  lasts = []; r.log.forEach(function (mv, t) { if (mv.name[1] === 1) lasts.push(t); });
  i = -1; go(-1);
 }
 function homeOf(t) { /* chips this last move puts in place */
  var k = r.log[t].site; return k < 0 ? [k - 1] : k > 0 ? [k + 1] : [-1, 1];
 }
 function go(j) {
  i = Math.max(-1, Math.min(lasts.length, j));
  homes = {};
  for (var q = 0; q <= Math.min(i, lasts.length - 1); q++) homeOf(lasts[q]).forEach(function (c) { homes[c] = 1; });
  H.clear(gHome); H.clear(g);
  Object.keys(homes).forEach(function (c) { c = +c; s('circle', { cx: board.X(c), cy: board.base - 12, r: 14, fill: 'none', stroke: GRN, 'stroke-width': 2.4 }, gHome); });
  /* bottom row of Figure 5 */
  var done = {}; for (q = 0; q <= Math.min(i, lasts.length - 1); q++) done[r.log[lasts[q]].site] = 1;
  for (var k = -4; k <= 4; k++) {
   var x = board.X(k), y = 18, on = i >= 0 && i < lasts.length && r.log[lasts[i]].site === k;
   s('circle', { cx: x, cy: y, r: on ? 7 : 5.5, fill: on ? ORA : done[k] ? INK : '#fff', stroke: INK, 'stroke-width': 1.3 }, g);
   if (done[k]) {
    var tg = k < 0 ? [k - 1] : k > 0 ? [k + 1] : [-1, 1];
    tg.forEach(function (c) { var tx = board.X(c); s('path', { d: 'M' + x + ' ' + (y + 6) + 'Q' + ((x + tx) / 2) + ' ' + (y + 30) + ' ' + tx + ' ' + (y + 40), fill: 'none', stroke: GRN, 'stroke-width': 1.6, 'marker-end': mk }, g); });
   }
  }
  for (k = -5; k <= 5; k++) if (k) txt(g, board.X(k), 66, M(k), 9, done[k < 0 ? k + 1 : k - 1] || (Math.abs(k) === 1 && done[0]) ? GRN : '#5f6670', 'middle', 600);
  bN.disabled = i >= lasts.length;
  if (i < 0) { board.draw(r.start, {}); CF.set(cap, 'A random game with 10 chips. The dots below are the <b>last move at each site</b>, the bottom row of the diamond. Press <b>Next last move</b> to jump to each one in the order this game made them.'); return; }
  if (i >= lasts.length) { board.draw(r.final, {}); CF.set(cap, '<b>Every chip has been slotted into place</b>: chip $k$ sits at site $k$, sorted, with one chip per site as Theorem 2.4 promises. That is the proof of Theorem 2.10.'); return; }
  var t = lasts[i], mv = r.log[t], k0 = mv.site, ch = {}; mv.chosen.forEach(function (c) { ch[c] = 1; });
  board.draw(mv.before, { site: k0, chips: ch });
  var between = i === 0 ? t : t - lasts[i - 1] - 1, hm = homeOf(t);
  CF.set(cap, 'Move ' + (t + 1) + ' of ' + r.log.length + ' (' + between + ' other move' + (between === 1 ? '' : 's') + ' since the previous one) is the <b>last firing at site ' + M(k0) + '</b>, the move $' + nameTex(k0, 1) + '$. It fires chips ' + mv.chosen.map(M).join(' and ') + '. ' + (k0 === 0 ? 'Chip ' + M(-1) + ' goes to ' + M(-1) + ' and chip 1 to 1, their final places.' : 'Chip ' + M(hm[0]) + ' lands at site ' + M(hm[0]) + ' and stays there for good: nothing fires at or beyond that site any more.') + ' Green rings: chips already home.');
 }
 play.onclick = async function () { var t = H.token(); if (i >= lasts.length) go(-1); while (i < lasts.length) { await H.sleep(1200); if (!H.alive(t, el)) return; go(i + 1); } };
 newGame();
};
});
/* OPAC-007 reader pictures, part 3: Sections 3.2 to 5 (multiple edges, self-loops at the origin,
   exponential edges, one self-loop at every site, the non-sorting cases and the discussion).
   Every count is computed live by the simulator in core.js or read from opac-007-data.js. Drawn by this site. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, CF = H.CF;
function num(a, b) { return a - b; }
function range(a, b) { var o = []; for (var i = a; i <= b; i++) o.push(i); return o; }
function D() { return window.OPAC07 || CF.D || {}; }
function posOf(st) { var p = {}; CF.sites(st).forEach(function (k) { st[k].forEach(function (c) { p[c] = k; }); }); return p; }
function tx(k) { return k < 0 ? '(' + k + ')' : String(k); }
function M(k) { return CF.minus(k); }
function legend(el, items) { var p = h('p', { 'class': 'cf-legend' }, items.map(function (it) { return '<span><i style="background:' + it[0] + ';border-color:' + (it[2] || it[0]) + '"></i>' + it[1] + '</span>'; }).join('')); el.appendChild(p); return p; }
function plural(n, w) { return n + ' ' + w + (n === 1 ? '' : 's'); }
function most(g, word) { return g === 1 ? 'the ' + word + ' chip' : 'the ' + g + ' ' + word + ' chips'; }
/* the labels of Section 3.5 for 4m-1 chips: chip id i (1..4m-1) has label L[i-1] */
function loopLabels(m) { var L = [-m], k; for (k = 1 - m; k <= -1; k++) L.push(k, k); L.push(0); for (k = 1; k <= m - 1; k++) L.push(k, k); L.push(m); return L; }
/* weakly sorted by display labels lab[id]: returns null, or [a, b] with lab[a] < lab[b] but a right of b */
function weakBad(st, lab) {
 var p = posOf(st), ids = Object.keys(p).map(Number);
 for (var i = 0; i < ids.length; i++) for (var j = 0; j < ids.length; j++) { var a = ids[i], b = ids[j]; if (lab[a] < lab[b] && p[a] > p[b]) return [a, b]; }
 return null;
}
/* run with a shuffled random move, keeping the state before each move */
function runLog(st, deg, rnd) { return CF.run(st, deg, rnd, true); }
/* a strip with the nodes of the line graph and its edges drawn as parallel curves */
function edgeStrip(el, lo, hi, deg, opts) {
 opts = opts || {};
 var w = 340, hh = opts.h || 64, cw = (w - 20) / (hi - lo + 1), X = function (k) { return 10 + (k - lo + 0.5) * cw; }, y = hh - (opts.siteNames ? 22 : 12);
 var svg = H.svgBox(el, w, hh, opts.aria || 'The graph: sites joined by edges');
 for (var k = lo - 1; k <= hi; k++) {
  var e = deg(k)[2], x1 = X(k) + 9, x2 = X(k + 1) - 9, half = k < lo || k >= hi;
  if (k < lo) x1 = X(lo) - cw / 2; if (k >= hi) x2 = X(hi) + cw / 2;
  var nshow = Math.min(e, 8);
  if (e > 1 && x2 - x1 < 44 && !half) { s('line', { x1: x1, y1: y, x2: x2, y2: y, stroke: '#111216', 'stroke-width': Math.min(11, 1.3 * e), 'stroke-linecap': 'butt' }, svg); nshow = 0; }
  for (var i = 0; i < nshow; i++) {
   var o = nshow === 1 ? 0 : (i - (nshow - 1) / 2) * Math.min(5, 26 / nshow);
   var p = s('path', { d: 'M' + x1.toFixed(1) + ' ' + y + ' Q' + ((x1 + x2) / 2).toFixed(1) + ' ' + (y + o * 2.4).toFixed(1) + ' ' + x2.toFixed(1) + ' ' + y, fill: 'none', stroke: half ? '#c9c9c0' : '#111216', 'stroke-width': 1.3 }, svg);
   if (half) p.setAttribute('stroke-dasharray', '3 3');
  }
  if (!half && opts.counts !== false) { var t = H.text(svg, (x1 + x2) / 2, y - 18, String(e), 'lab small'); t.style.fontWeight = '700'; t.style.fill = '#111216'; }
 }
 for (k = lo; k <= hi; k++) {
  var nr = Math.min(9, cw * 0.3);
  s('circle', { cx: X(k), cy: y, r: nr, fill: '#fff', stroke: '#111216', 'stroke-width': 1.6 }, svg);
  if (opts.need) { var tn = H.text(svg, X(k), y + 3.3, String(CF.need(deg, k)), 'cf-num'); tn.style.fontSize = '9px'; }
  if (deg(k)[1]) { s('path', { d: 'M' + (X(k) - 5) + ' ' + (y - 6) + ' C' + (X(k) - 12) + ' ' + (y - 24) + ' ' + (X(k) + 12) + ' ' + (y - 24) + ' ' + (X(k) + 5) + ' ' + (y - 6), fill: 'none', stroke: 'var(--orange)', 'stroke-width': 1.6 }, svg); if (deg(k)[1] > 1) H.text(svg, X(k), y - 26, '×' + deg(k)[1], 'lab small'); }
  if (opts.siteNames) H.text(svg, X(k), hh - 4, M(k), 'lab small');
 }
 return { svg: svg, X: X };
}

/* ---------- redges: one move with r edges between neighbours ---------- */
VIZ.redges = function (el) {
 var r = 2, st, pick = {}, fired = false, board, labels;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.slider(top, 'Edges between neighbours: $r$ = <b class="v"></b>', 1, 4, 1, r, function (v) { r = v; build(); });
 var gHold = h('div'); el.appendChild(gHold);
 var holder = h('div'); el.appendChild(holder);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bFire = CF.btn(bar, 'Fire the chosen chips', function () { H.token(); fire(); }, 'primary');
 var bPick = CF.btn(bar, 'Choose for me', function () { H.token(); choose(); });
 CF.btn(bar, 'Start again', function () { H.token(); build(); });
 function build() {
  gHold.innerHTML = ''; holder.innerHTML = '';
  edgeStrip(gHold, -1, 1, CF.multi(r), { h: 52, aria: 'Three sites, each pair of neighbours joined by ' + r + ' edges' });
  var n0 = 2 * r + 2; labels = range(1, n0);
  board = CF.board(holder, { lo: -1, hi: 1, w: 340, h: Math.max(170, 56 + n0 * 21), r: 11, colourOf: CF.rangeColour(labels), onChip: tapChip, onSite: function (k) { if (k !== 0 && !fired) CF.set(cap, 'In this picture only site 0 fires. Tap chips there.'); }, label: 'Site 0 with ' + n0 + ' chips', aria: 'Site 0 with ' + n0 + ' chips' });
  st = CF.start(labels, 0); pick = {}; fired = false; show();
 }
 function chosen() { return Object.keys(pick).map(Number).sort(num); }
 function tapChip(k, c) {
  if (fired) { CF.set(cap, 'This move is done. Press <b>Start again</b> to choose another.'); return; }
  if (k !== 0) return;
  if (pick[c]) delete pick[c]; else if (chosen().length < 2 * r) pick[c] = 1;
  show();
 }
 function choose() { if (fired) build(); pick = {}; CF.sample(st[0], 2 * r, CF.rng((Math.random() * 1e9) | 0)).forEach(function (c) { pick[c] = 1; }); show(); }
 function fire() {
  var ch = chosen(); if (ch.length !== 2 * r || fired) return;
  st = CF.fire(st, 0, ch, CF.multi(r)); fired = true; show();
 }
 function show() {
  var ch = chosen(), need = 2 * r;
  board.draw(st, { site: fired ? null : 0, chips: pick, ok: fired ? {} : { 0: 1 } });
  bFire.disabled = fired || ch.length !== need;
  bPick.disabled = false;
  var L = ch.slice(0, r), R = ch.slice(r);
  if (fired) CF.set(cap, 'Done: the ' + (r === 1 ? 'smaller chip' : r + ' smallest chosen chips') + ' (' + L.join(', ') + ') went left, the ' + (r === 1 ? 'larger' : r + ' largest') + ' (' + R.join(', ') + ') went right, one chip along each edge. The 2 chips you did not choose stayed at site 0.');
  else if (ch.length === need) CF.set(cap, 'Ready. Of your ' + need + ' chips, the ' + r + ' smallest (' + L.join(', ') + ') will go left and the ' + r + ' largest (' + R.join(', ') + ') will go right. Press <b>Fire</b>.');
  else CF.set(cap, 'With $r=' + r + '$ edges on each side, a move takes $2r=' + need + '$ chips from one site. Tap ' + need + ' chips at site 0 (' + ch.length + ' chosen so far), or let the computer choose.');
 }
 build();
};

/* ---------- loops0: play with s self-loops at the origin ---------- */
VIZ.loops0 = function (el) {
 var sl = 1;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Self-loops at the origin', [[1, '1 loop'], [2, '2 loops'], [3, '3 loops']], sl, function (v) { sl = v; build(); });
 var gHold = h('div'); el.appendChild(gHold);
 var box = h('div'); el.appendChild(box);
 function build() {
  gHold.innerHTML = ''; box.innerHTML = '';
  var ns = sl === 2 ? [4, 6, 8] : [5, 7, 9];
  edgeStrip(gHold, -3, 3, CF.loops0(sl), { h: 50, counts: false, need: true, aria: 'The line with ' + sl + ' self-loops at the origin; the number in each circle is how many chips a move there takes' });
  CF.game(box, {
   deg: CF.loops0(sl), ns: ns, n: ns[0], sort: 'weak', w: 340, h: 210,
   range: function (n) { return [(sl - n) / 2, (n - sl) / 2]; },
   intro: 'The orange loop at site 0 means a move there takes $s+2=' + (sl + 2) + '$ chips (the number in each circle above says how many chips a move at that site takes). ',
   ruleText: 'at site 0 pick ' + (sl + 2) + ' chips: the smallest goes left, the largest goes right, ' + (sl === 1 ? 'the middle one stays' : 'the other ' + sl + ' stay') + '; elsewhere pick 2',
   extra: function (n) { return 'Theorem 3.3 says every run ends the same way: ' + plural(sl, 'chip') + ' at site 0 and one chip on each other site from ' + M((sl - n) / 2) + ' to ' + ((n - sl) / 2) + ', weakly sorted.'; }
  });
 }
 build();
};

/* ---------- subtract: self-loops at the origin versus the plain game, unlabeled ---------- */
VIZ.subtract = function (el) {
 var sl = 1, base = 6, lo = -3, hi = 3, top_, bot, moves, rnd = CF.rng(42);
 var topbar = h('div', { 'class': 'cf-top' }); el.appendChild(topbar);
 H.seg(topbar, 'Self-loops at the origin', [[1, 's = 1'], [2, 's = 2'], [3, 's = 3']], sl, function (v) { sl = v; reset(); });
 var w = 340, hh = 262, cw = (w - 20) / (hi - lo + 1), X = function (k) { return 10 + (k - lo + 0.5) * cw; };
 var svg = H.svgBox(el, w, hh, 'Two rows of chip piles: the self-loop game on top, the plain game below');
 var gCols = s('g', {}, svg), gPiles = s('g', {}, svg);
 var rows = [{ y0: 14, base: 118, name: '' }, { y0: 144, base: 236, name: '' }];
 var t1 = H.text(svg, 12, 14, '', 'lab', 'start'), t2 = H.text(svg, 12, 144, '', 'lab', 'start');
 t1.style.fontWeight = t2.style.fontWeight = '600';
 var cols = {};
 range(lo, hi).forEach(function (k) {
  var g = s('g', { 'class': 'cf-site', tabindex: '0', role: 'button', 'aria-label': 'Fire site ' + M(k) + ' in both games' }, gCols);
  s('rect', { x: X(k) - cw / 2 + 2, y: 20, width: cw - 4, height: 102, rx: 8, 'class': 'cf-col' }, g);
  s('rect', { x: X(k) - cw / 2 + 2, y: 150, width: cw - 4, height: 90, rx: 8, 'class': 'cf-col' }, g);
  H.line(g, X(k) - cw / 2 + 5, 121, X(k) + cw / 2 - 5, 121, 'cf-base');
  H.line(g, X(k) - cw / 2 + 5, 239, X(k) + cw / 2 - 5, 239, 'cf-base');
  H.text(g, X(k), hh - 6, M(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
  g.addEventListener('click', function () { H.token(); tap(k); });
  g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); H.token(); tap(k); } });
  cols[k] = g;
 });
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bR = CF.btn(bar, 'Random move', function () { H.token(); random(); });
 var play = H.playButton('Play to the end'); bar.appendChild(play);
 CF.btn(bar, 'Start again', function () { H.token(); reset(); });
 function needTop(k) { return k === 0 ? sl + 2 : 2; }
 function firable() { return range(lo, hi).filter(function (k) { return (top_[k] || 0) >= needTop(k); }); }
 function fireAt(arr, k) { arr[k] -= 2; arr[k - 1] = (arr[k - 1] || 0) + 1; arr[k + 1] = (arr[k + 1] || 0) + 1; }
 function reset() { top_ = {}; bot = {}; top_[0] = base + sl; bot[0] = base; moves = 0; draw(null); }
 function tap(k) {
  if ((top_[k] || 0) < needTop(k)) { CF.set(cap, 'Site ' + M(k) + ' cannot fire: on top it has ' + (top_[k] || 0) + ' chips and needs ' + needTop(k) + '; below it has ' + (bot[k] || 0) + ' and needs 2. Both games agree.'); return; }
  fireAt(top_, k); fireAt(bot, k); moves++; draw(k);
 }
 function random() { var f = firable(); if (!f.length) return false; tap(f[Math.floor(rnd() * f.length)]); return true; }
 play.onclick = async function () { var t = H.token(); while (firable().length) { if (!H.alive(t, el)) return; random(); await H.sleep(380); } };
 function pile(row, k, n, extra) {
  var sz = 9, gap = 1.5;
  for (var i = 0; i < n; i++) {
   var isX = i >= n - extra;
   var y = row.base - (i + 1) * (sz + gap);
   var rc = s('rect', { x: X(k) - sz / 2, y: y, width: sz, height: sz, rx: 2.5, fill: isX ? '#e5e7eb' : '#e0e7ff', stroke: isX ? '#6b7280' : '#2f3bff', 'stroke-width': 1.2 }, gPiles);
   if (isX) rc.setAttribute('stroke-dasharray', '2 1.5');
  }
  var t = H.text(gPiles, X(k) + 12, row.base - 2, n ? String(n) : '', 'lab small', 'start');
  t.style.fontWeight = '600';
 }
 function draw(last) {
  H.clear(gPiles);
  var f = firable(), ok = {}; f.forEach(function (k) { ok[k] = 1; });
  range(lo, hi).forEach(function (k) {
   cols[k].classList.toggle('ok', !!ok[k]); cols[k].classList.toggle('on', last === k);
   pile(rows[0], k, top_[k] || 0, k === 0 ? Math.min(sl, top_[0]) : 0);
   pile(rows[1], k, bot[k] || 0, 0);
  });
  t1.textContent = 'With ' + plural(sl, 'self-loop') + ': ' + (base + sl) + ' chips';
  t2.textContent = 'Plain line: ' + base + ' chips';
  bR.disabled = !f.length;
  if (!f.length) CF.set(cap, '<b>Both games stop together</b> after ' + moves + ' moves. Below: one chip on each site from −3 to 3 except 0. On top: the same, plus the ' + plural(sl, 'grey chip') + ' that never left site 0. That is the ending of Theorem 3.3.');
  else if (!moves) CF.set(cap, 'Tap a highlighted column to fire that site in <b>both</b> games at once. ' + (sl === 1 ? 'The grey chip at the top origin is the extra one' : 'The ' + sl + ' grey chips at the top origin are the extra ' + sl) + ' ($s=' + sl + '$): take ' + (sl === 1 ? 'it' : 'them') + ' away and the two rows are identical, so the same sites can fire.');
  else CF.set(cap, moves + ' move' + (moves === 1 ? '' : 's') + ' made in each game. Every pile matches, except that the top origin always has exactly $s=' + sl + '$ more chips (grey). A move at site 0 needs ' + (sl + 2) + ' on top and 2 below: the same condition.');
 }
 reset();
};

/* ---------- expgraph: the exponential-edge graph and a game on it ---------- */
VIZ.expgraph = function (el) {
 var t = 1;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Value of t', [[0, 't = 0'], [1, 't = 1'], [2, 't = 2'], [3, 't = 3']], t, function (v) { t = v; build(); });
 var gHold = h('div'); el.appendChild(gHold);
 var info = CF.cap(el, '');
 var box = h('div'); el.appendChild(box);
 function build() {
  gHold.innerHTML = ''; box.innerHTML = '';
  var deg = CF.expo(t), lo = -(t + 2), hi = t + 2, n = Math.pow(2, t + 2);
  edgeStrip(gHold, lo, hi, deg, { h: 56, need: true, aria: 'The exponential-edge graph for t = ' + t + ': bold numbers are edge counts, the number in each circle is the chips needed to fire there' });
  var counts = []; for (var k = 0; k <= t; k++) counts.push(Math.pow(2, t - k));
  CF.set(info, 'Bold numbers: edges between neighbours, ' + counts.join(', ') + ' going out from site 0, then 1 beyond site ' + (t + 1) + ' (thicker line, more edges). In each circle: how many chips a move at that site takes. The game starts with $2^{t+2}=' + n + '$ chips.');
  CF.game(box, {
   deg: deg, ns: [n], n: n, sort: 'weak', lo: lo, hi: hi, w: 340, h: t === 3 ? 300 : t === 2 ? 250 : 200,
   ruleText: 'a site with $a$ edges on its left and $b$ on its right takes $a+b$ chips: the $a$ smallest go left, the $b$ largest go right',
   extra: function () { return 'Theorem 3.7: every run ends weakly sorted, in exactly this way.'; }
  });
 }
 build();
};

/* ---------- expcount: f(k) = 2(t-|k|)+3 and the final chip counts ---------- */
VIZ.expcount = function (el) {
 var t = 2, step = 99, sim = null;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.slider(top, '$t$ = <b class="v"></b>', 0, 4, 1, t, function (v) { t = v; step = 99; sim = null; draw(); });
 var w = 340, hh = 230;
 var svg = H.svgBox(el, w, hh, 'Bars: how many times each site fires; numbers below: chips at each site at the end');
 var g = s('g', {}, svg);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bNext = CF.btn(bar, 'Step through the proof', function () { H.token(); sim = null; if (step >= 99) step = 0; else if (step >= t + 2) step = 99; else step++; draw(); }, 'primary');
 var play = H.playButton('Play'); bar.appendChild(play);
 CF.btn(bar, 'Check with a real game', function () { H.token(); check(); });
 function f(k) { var a = Math.abs(k); return a <= t + 1 ? 2 * (t - a) + 3 : 0; }
 function chipsAt(k, deg, n) { var d = deg(k); return (k === 0 ? n : 0) + f(k - 1) * deg(k - 1)[2] + f(k + 1) * deg(k + 1)[0] - f(k) * (d[0] + d[2]); }
 function shown(k) { var a = Math.abs(k); return step >= 99 || a >= t + 2 - step; }
 function check() {
  var deg = CF.expo(t), n = Math.pow(2, t + 2), res = CF.run(CF.start(CF.labels(n)), deg, CF.rng((Math.random() * 1e9) | 0));
  var c = {}; res.log.forEach(function (m) { c[m.site] = (c[m.site] || 0) + 1; });
  sim = { c: c, fin: res.final, moves: res.log.length, sorted: CF.sorted(res.final) }; step = 99; draw();
 }
 play.onclick = async function () { var tk = H.token(); sim = null; step = 0; draw(); while (step < 99) { await H.sleep(1400); if (!H.alive(tk, el)) return; step = step >= t + 2 ? 99 : step + 1; draw(); } };
 function draw() {
  H.clear(g);
  var lo = -(t + 2), hi = t + 2, nS = hi - lo + 1, cw = (w - 40) / nS, X = function (k) { return 36 + (k - lo + 0.5) * cw; };
  var deg = CF.expo(t), n = Math.pow(2, t + 2), fmax = 2 * t + 3, top0 = 24, bot0 = 156, sc = (bot0 - top0) / fmax;
  H.text(g, 4, 14, 'times each site fires', 'lab small', 'start');
  H.line(g, 30, bot0, w - 4, bot0, 'axis');
  var total = 0;
  range(lo, hi).forEach(function (k) {
   var v = f(k); total += v;
   if (shown(k)) {
    var bh = v * sc;
    s('rect', { x: X(k) - cw * 0.34, y: bot0 - bh, width: cw * 0.68, height: Math.max(0, bh), rx: 2, 'class': 'bar' + (step < 99 && Math.abs(k) === t + 2 - step ? ' alt' : '') }, g);
    H.text(g, X(k), bot0 - bh - 4, String(v), 'lab small');
    if (sim) { var sv = sim.c[k] || 0, y = bot0 - sv * sc; s('line', { x1: X(k) - cw * 0.45, y1: y, x2: X(k) + cw * 0.45, y2: y, stroke: '#111216', 'stroke-width': 2.4 }, g); }
   }
   H.text(g, X(k), bot0 + 14, M(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
   var ch = chipsAt(k, deg, n);
   if (step >= 99) { var tt = H.text(g, X(k), bot0 + 44, String(ch), 'lab'); tt.style.fontWeight = '700'; tt.style.fill = ch ? '#111216' : '#9ca3af'; }
  });
  H.text(g, 4, bot0 + 14, 'site', 'lab small', 'start');
  H.text(g, 4, bot0 + 30, 'chips at the end', 'lab small', 'start');
  if (step >= 99) H.text(g, w - 4, bot0 + 62, 'total moves ' + total + (sim ? '; the real game made ' + sim.moves : ''), 'lab small', 'end');
  var a = t + 2 - step;
  if (sim) CF.set(cap, 'A real game with ' + n + ' chips (random choices): the black ticks are its counts. They sit exactly on top of the bars, ' + sim.moves + ' moves in all' + (sim.moves === total ? ', as predicted' : '') + ', and the ending is ' + (sim.sorted ? 'weakly sorted' : 'NOT sorted') + '.');
  else if (step >= 99) CF.set(cap, 'For $t=' + t + '$ with $2^{t+2}=' + n + '$ chips: site $k$ fires $2(t-|k|)+3$ times for $|k|\\le t+1$ (bars). The numbers underneath are the chips left at each site, from chips in minus chips out. Press <b>Step through the proof</b>.');
  else if (step === 0) CF.set(cap, 'Start at the outside. Sites $\\pm' + (t + 2) + '$ end with one chip each and never fire (one chip is not enough): $f=0$.');
  else if (step === 1) CF.set(cap, 'So sites $\\pm' + (t + 1) + '$ fire exactly once, to send those two chips out: $f=1$.');
  else if (a >= 1) CF.set(cap, 'Lemma 3.4: going one site inwards, a site fires exactly 2 more times than its outer neighbour. Sites $\\pm' + a + '$: $f=' + f(a) + '$.');
  else CF.set(cap, 'And site 0 fires $2t+3=' + f(0) + '$ times. Every site from $-' + (t + 1) + '$ to $' + (t + 1) + '$ follows $f(k)=2(t-|k|)+3$. Press again to see the chip counts.');
  bNext.textContent = step >= 99 ? 'Step through the proof' : 'Next step';
 }
 draw();
};

/* ---------- expposet: the whole firing order for exponential edges ---------- */
VIZ.expposet = function (el) {
 var t = 2;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Value of t', [[1, 't = 1 (8 chips)'], [2, 't = 2 (16)'], [3, 't = 3 (32)']], t, function (v) { t = v; build(); });
 var box = h('div'); el.appendChild(box);
 var cap = CF.cap(el, '');
 legend(el, [['#ea580c', 'the move you tapped'], ['#16a34a', 'must come before'], ['#2f3bff', 'must come after']]);
 function build() {
  box.innerHTML = '';
  var P = CF.poset(['', 'exp1_8', 'exp2_16', 'exp3_32'][t]);
  if (!P) { CF.set(cap, 'The poset data did not load.'); return; }
  var f = {}; P.moves.forEach(function (mv) { f[mv[0]] = Math.max(f[mv[0]] || 0, mv[1]); });
  var idx = {}; P.moves.forEach(function (mv, i) { idx[mv[0] + '_' + mv[1]] = i; });
  var view;
  view = CF.posetView(box, P, { w: 340, maxH: 380, labels: 'kj', label: 'Firing order poset for exponential edges, t = ' + t, onPick: function (a, nb, na) {
   var k = P.moves[a][0], j = P.moves[a][1], J = f[k] - j + 1, txt = CF.moveText(P, a, nb, na) + ' Counting from the start it is firing number ' + J + ' of ' + f[k] + ' at site ' + M(k) + '.';
   if (k !== 0 && Math.abs(k) <= t + 1) {
    var kk = k > 0 ? k - 1 : k + 1, b = idx[kk + '_' + (f[kk] - (J + 1) + 1)], c = idx[kk + '_' + (f[kk] - (J + 2) + 1)];
    var Lo = view.layout, before = CF.closure(a, Lo.pred), after = CF.closure(a, Lo.succ);
    var ok = b != null && c != null && before[b] && after[c];
    txt += ' Lemma 3.5: it comes after firing ' + (J + 1) + ' and before firing ' + (J + 2) + ' at site ' + M(kk) + (ok ? '; the diagram agrees.' : '; check the diagram.');
   }
   CF.set(cap, txt);
  } });
  CF.set(cap, 'All ' + P.moves.length + ' moves for $t=' + t + '$ ($' + P.n + '$ chips), drawn with earlier moves higher and the very last moves at the bottom. The whole diagram is one tilted grid, not just a diamond at the end (Figure 7, right). Tap any move.');
 }
 build();
};

/* ---------- exptrack: the largest and smallest chips stay near their final sites ---------- */
VIZ.exptrack = function (el) {
 var t = 2, K = 0, seed = 3, at = 0;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Value of t', [[1, 't = 1 (8 chips)'], [2, 't = 2 (16 chips)']], t, function (v) { t = v; K = 0; at = 0; buildK(); build(); });
 var kHold = h('div', { 'class': 'cf-top' }); el.appendChild(kHold);
 var box = h('div'); el.appendChild(box);
 var status = CF.cap(el, '');
 var bar2 = CF.bar(el);
 CF.btn(bar2, 'New random game', function () { H.token(); seed++; at = 0; build(); });
 var data, rep;
 function buildK() {
  kHold.innerHTML = '';
  H.seg(kHold, 'Which chips to follow', range(0, t).map(function (k) { return [k, 'Site ' + (k ? '±' + k : '0')]; }), K, function (v) { K = v; build(); });
 }
 function makeRun() {
  var deg = CF.expo(t), n = Math.pow(2, t + 2), st = CF.start(CF.labels(n)), rnd = CF.rng(seed * 101 + t), log = [];
  for (;;) { var mv = CF.randomMove(st, deg, rnd); if (!mv) break; mv.before = st; st = CF.fire(st, mv.site, mv.chosen, deg); log.push(mv); }
  return { deg: deg, n: n, log: log, final: st };
 }
 function build() {
  box.innerHTML = '';
  data = makeRun();
  var n = data.n, g = Math.pow(2, t - K);
  var big = {}, small = {}; for (var c = 1; c <= g; c++) { small[c] = 1; big[n + 1 - c] = 1; }
  /* checks: after each move at site K or -K from the 2nd on, the followed chips are on the right side */
  var cnt = {}, checks = [], st = CF.start(CF.labels(n)), okAll = true, nChecks = 0;
  var frames = [{ state: st, cap: '' , chk: [0, true] }];
  data.log.forEach(function (m, i) {
   var ch = {}; m.chosen.forEach(function (c) { ch[c] = 1; });
   frames.push({ state: st, hl: { site: m.site, chips: ch }, chk: [nChecks, okAll], i: i, before: true });
   st = CF.fire(st, m.site, m.chosen, data.deg);
   cnt[m.site] = (cnt[m.site] || 0) + 1;
   var note = '';
   if ((m.site === K || m.site === -K) && cnt[m.site] >= 2) {
    var p = posOf(st), good = true;
    if (m.site === K) for (var c in big) if (!(p[c] > K)) good = false;
    if (m.site === -K) for (c in small) if (!(p[c] < -K)) good = false;
    nChecks++; okAll = okAll && good;
    note = 'This was firing number ' + cnt[m.site] + ' at site ' + M(m.site) + ': ' + (good ? 'all the followed chips on that side are beyond site ' + M(m.site) + ', as Lemma 3.6 says.' : 'a followed chip is NOT beyond the site.');
   }
   frames.push({ state: st, chk: [nChecks, okAll], i: i, note: note });
  });
  var col = function (c) { return big[c] ? ['#e0e7ff', '#2f3bff'] : small[c] ? ['#ffedd5', '#ea580c'] : ['#f4f1ea', '#c9c9c0']; };
  frames.forEach(function (fr, j) {
   var moveTxt = fr.i == null ? 'Start: ' + n + ' chips at site 0. ' : (fr.before ? 'Move ' + (fr.i + 1) + ' of ' + data.log.length + ': site ' + M(data.log[fr.i].site) + ' fires the outlined chips. ' : 'After move ' + (fr.i + 1) + '. ');
   var follow = 'Following ' + most(g, 'largest') + ' (blue) and ' + most(g, 'smallest') + ' (orange). ';
   fr.cap = moveTxt + (fr.note || follow) + (j === frames.length - 1 ? ' <b>Finished</b>, ' + (CF.sorted(fr.state) ? 'weakly sorted' : 'not sorted') + ': the followed chips sit at their final sites. Checked ' + plural(fr.chk[0], 'time') + (fr.chk[1] ? ', never broken.' : ', broken at least once.') : '');
  });
  rep = CF.replay(box, frames, { lo: -(t + 2), hi: t + 2, w: 340, h: t === 2 ? 236 : 200, r: t === 2 ? 10 : 11, colourOf: col, speed: t === 2 ? 380 : 520, playLabel: 'Play', label: 'Exponential-edge game with ' + n + ' chips', aria: 'Exponential-edge game with ' + n + ' chips',
   onFrame: function (i) { at = i; var fr = frames[i]; CF.set(status, 'Lemma 3.6 for site ' + (K ? '±' + K : '0') + ': after every move there from the second on, ' + most(g, 'largest') + ' must be right of site ' + K + ' and ' + most(g, 'smallest') + ' left of site ' + M(-K) + '. Checked so far: ' + fr.chk[0] + (fr.chk[0] ? (fr.chk[1] ? ', all true.' : ', one failed.') : '.')); } });
  /* dashed lines marking the sides */
  var b = rep.board, gl = s('g', {}, b.svg); b.svg.insertBefore(gl, b.svg.firstChild);
  [K + 0.5, -K - 0.5].forEach(function (x) { if (K === 0 && x < 0) return; var xx = b.X(Math.floor(x)) + b.cw / 2; var ln = s('line', { x1: xx, y1: 6, x2: xx, y2: b.base, stroke: '#9ca3af', 'stroke-width': 1.2, 'stroke-dasharray': '4 4' }, gl); });
  if (K === 0) { var xa = b.X(-1) + b.cw / 2, xb = b.X(0) + b.cw / 2; [xa, xb].forEach(function (xx) { s('line', { x1: xx, y1: 6, x2: xx, y2: b.base, stroke: '#9ca3af', 'stroke-width': 1.2, 'stroke-dasharray': '4 4' }, gl); }); }
  rep.go(Math.min(at, frames.length - 1));
 }
 buildK(); build();
};

/* ---------- loopgame: one self-loop at every site ---------- */
VIZ.loopgame = function (el) {
 var gHold = h('div'); el.appendChild(gHold);
 edgeStrip(gHold, -3, 3, CF.loopAll(1), { h: 50, counts: false, need: true, aria: 'The line with a self-loop at every site; the 3 in each circle: every move takes 3 chips' });
 var endL = {}; (D().endingsLoop || []).forEach(function (p) { endL[p[0]] = p[1]; });
 CF.game(el, {
  deg: CF.loopAll(1), ns: [3, 7, 11, 5, 9], n: 7, sort: 'weak', w: 340,
  range: function (n) { var m = n % 4 === 3 ? (n + 1) / 4 : (n - 1) / 4; return [-m, m]; },
  intro: 'Every site has a self-loop (orange), so every move takes 3 chips. ',
  ruleText: 'pick 3 chips: the smallest goes left, the middle one stays, the largest goes right',
  extra: function (n) {
   if (n % 4 === 3) return 'With ' + n + ' chips (3 more than a multiple of 4) Theorem 3.13 says every run ends weakly sorted.';
   return 'With ' + n + ' chips (1 more than a multiple of 4) the computer, trying every order, finds ' + (endL[n] || '?') + ' different endings, only one of them weakly sorted. Section 4.2 shows how to steer to a bad one.';
  }
 });
};

/* ---------- pattern: the spreading pattern in the proof of Lemma 3.8 ---------- */
VIZ.pattern = function (el) {
 var A = [['', '', '', '4m−1', '', '', ''], ['', '', '1', '4m−3', '1', '', ''], ['', '', '2', '4m−5', '2', '', ''], ['', '1', '2', '4m−7', '2', '1', ''], ['', '2', '2', '4m−9', '2', '2', ''], ['1', '2', '2', '4m−11', '2', '2', '1'], ['2', '2', '2', '4m−13', '2', '2', '2'], ['', '', '', '⋮', '', '', '']];
 var B = [[0, 2, 2, 2, 2, 3, 2, 2, 2, 2, 0], [0, 2, 2, 2, 3, 1, 3, 2, 2, 2, 0], [0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0], [0, 2, 3, 1, 3, 1, 3, 1, 3, 2, 0], [0, 3, 1, 3, 1, 3, 1, 3, 1, 3, 0], [1, 1, 3, 1, 3, 1, 3, 1, 3, 1, 1], [1, 2, 1, 3, 1, 3, 1, 3, 1, 2, 1], [1, 2, 2, 1, 3, 1, 3, 1, 2, 2, 1], [1, 2, 2, 2, 1, 3, 1, 2, 2, 2, 1], [1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1]];
 var C = [[1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1], [1, 2, 2, 2, 3, 1, 3, 2, 2, 2, 1], [1, 2, 2, 3, 1, 3, 1, 3, 2, 2, 1], [1, 2, 3, 1, 3, 1, 3, 1, 3, 2, 1], [1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 1], [2, 1, 3, 1, 3, 1, 3, 1, 3, 1, 2], [2, 2, 1, 3, 1, 3, 1, 3, 1, 2, 2], [2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2], [2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2], [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2]];
 var parts = [
  { t0: 0, rows: A, title: 'Building up from 4m−1 chips at the origin', step: 1.9 },
  { t0: 17, rows: B, title: 'Case 1: the far ends hold 2 chips', step: 2 },
  { t0: 39, rows: C, title: 'Case 2: the far ends hold 1 chip', step: 2 }
 ];
 var w = 340, hh = 246;
 function cellStyle(v) {
  if (v === 3 || v === '3') return ['#ffedd5', '#ea580c'];
  if (v === 2 || v === '2') return ['#e0e7ff', '#2f3bff'];
  if (v === 1 || v === '1') return ['#ffffff', '#8a8378'];
  if (typeof v === 'string' && /m/.test(v)) return ['#fef3c7', '#b45309'];
  return null;
 }
 H.film(el, {
  w: w, h: hh, dur: 62, label: 'Animation: the tables in the proof of Lemma 3.8, built row by row',
  intro: 'Press play to watch the tables in the proof of Lemma 3.8 build up, one row at a time. Each row is one stage; the numbers are chips per site.',
  caps: [
   [0, 'Press play to watch the tables in the proof of Lemma 3.8 build up, one row at a time. Each row is one stage; the numbers are chips per site.'],
   [0.5, 'Lemma 3.8 only needs <b>one</b> run that ends in the claimed shape, because unlabeled chip-firing always ends the same way.'],
   [2.5, 'Each step takes 2 chips out of the origin and puts 1 on each of the two sites nearest the origin that still hold fewer than 2.'],
   [9, 'The sites fill up 1, then 2, working outwards, while the origin goes down by 2 each time.'],
   [17, 'Case 1. The orange 3 in the middle stands for the origin: act as if it held only 3 chips. Fire every site that has 3 chips, all at once (each keeps 1, sends 1 left and 1 right).'],
   [25, 'A line of alternating 3s and 1s grows outwards...'],
   [28.5, '...reaches the far ends and drops one chip just beyond each end...'],
   [31, '...and then shrinks back to the middle. The row is all 2s again, one site wider on each side.'],
   [39, 'Case 2 starts with 1 chip at the far ends. The same wave runs out and back...'],
   [50, '...and turns those end 1s into 2s. Alternating the two cases until no site has 3 chips gives 1, 2, ..., 2, 1, 2, ..., 2, 1: the shape in Lemma 3.8.']
  ],
  setup: function (svg) { return { g: s('g', {}, svg) }; },
  draw: function (S, t) {
   H.clear(S.g);
   var part = parts[0]; parts.forEach(function (p) { if (t >= p.t0) part = p; });
   var rows = part.rows, nc = rows[0].length, nr = rows.length;
   var cw = (w - 20) / nc, rh = Math.min(21, (hh - 50) / nr), y0 = 40;
   var tt = H.text(S.g, w / 2, 16, part.title, 'lab'); tt.style.fontWeight = '600'; tt.style.fill = '#111216';
   var half = (nc - 1) / 2;
   for (var c = 0; c < nc; c++) H.text(S.g, 10 + (c + 0.5) * cw, 32, M(c - half), 'lab small' + (c === half ? ' cf-zero' : ''));
   var shown = Math.min(nr, Math.floor((t - part.t0) / part.step) + 1);
   for (var r = 0; r < shown; r++) {
    var age = (t - part.t0) - r * part.step, op = Math.min(1, age / 0.6), y = y0 + r * rh;
    var gRow = s('g', { opacity: op.toFixed(2) }, S.g);
    if (r === shown - 1) s('rect', { x: 6, y: y, width: w - 12, height: rh - 1, rx: 5, fill: '#f5f6ff', stroke: '#c7cdfa' }, gRow);
    for (c = 0; c < nc; c++) {
     var v = rows[r][c], st = cellStyle(v), x = 10 + (c + 0.5) * cw;
     if (v === 0 || v === '') continue;
     if (st) {
      var changed = r > 0 && rows[r - 1][c] !== v;
      s('rect', { x: x - cw / 2 + 2, y: y + 1.5, width: cw - 4, height: rh - 4, rx: 4, fill: st[0], stroke: st[1], 'stroke-width': changed ? 2.2 : 1 }, gRow);
     }
     var te = H.text(gRow, x, y + rh / 2 + 3.5, String(v), 'cf-num'); te.style.fontSize = (String(v).length > 3 ? 10 : 12) + 'px';
    }
   }
  }
 });
};

/* ---------- squares: firing counts (m-|k|)^2 on the self-loop graph ---------- */
VIZ.squares = function (el) {
 var m = 3, sim = null, grown = 99;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.slider(top, '$m$ = <b class="v"></b> (so $4m-1$ = <b class="n"></b> chips)', 1, 6, 1, m, function (v) { m = v; sim = null; grown = 99; draw(); });
 var nOut = top.querySelector('.n');
 var w = 340, hh = 230, svg = H.svgBox(el, w, hh, 'Bars: firing counts at each site for the self-loop graph'), g = s('g', {}, svg);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var play = H.playButton('Build from the outside'); bar.appendChild(play);
 CF.btn(bar, 'Check with a real game', function () { H.token(); check(); });
 function f(k) { var a = Math.abs(k); return a <= m ? (m - a) * (m - a) : 0; }
 function check() {
  var n = 4 * m - 1, res = CF.run(CF.start(CF.labels(n)), CF.loopAll(1), CF.rng((Math.random() * 1e9) | 0)), c = {};
  res.log.forEach(function (mv) { c[mv.site] = (c[mv.site] || 0) + 1; });
  var ok = range(-m, m).every(function (k) { return (c[k] || 0) === f(k); });
  sim = { c: c, ok: ok, moves: res.log.length, sorted: CF.sorted(res.final) }; grown = 99; draw();
 }
 play.onclick = async function () { var tk = H.token(); sim = null; grown = 0; draw(); while (grown < m) { await H.sleep(1000); if (!H.alive(tk, el)) return; grown++; draw(); } grown = 99; };
 function draw() {
  if (nOut) nOut.textContent = String(4 * m - 1);
  H.clear(g);
  var lo = -m, hi = m, nS = hi - lo + 1, cw = (w - 20) / nS, X = function (k) { return 10 + (k - lo + 0.5) * cw; };
  var top0 = 36, bot0 = 196, fmax = m * m || 1, sc = (bot0 - top0) / fmax, total = 0;
  H.line(g, 6, bot0, w - 6, bot0, 'axis');
  range(lo, hi).forEach(function (k) {
   var v = f(k), a = Math.abs(k); total += v;
   var vis = grown >= 99 || a >= m - grown;
   if (vis) {
    var bh = v * sc;
    s('rect', { x: X(k) - cw * 0.34, y: bot0 - bh, width: cw * 0.68, height: bh, rx: 2, 'class': 'bar' + (grown < 99 && a === m - grown ? ' alt' : '') }, g);
    H.text(g, X(k), bot0 - bh - 4, String(v), 'lab small');
    if (k >= 0 && k < m && (grown >= 99 || a >= m - grown)) {
     var d = f(k) - f(k + 1), tt = H.text(g, (X(k) + X(k + 1)) / 2, bot0 - (f(k) + f(k + 1)) / 2 * sc - 16, '+' + d, 'lab small');
     tt.style.fill = 'var(--orange)'; tt.style.fontWeight = '700';
    }
    if (sim) { var y = bot0 - (sim.c[k] || 0) * sc; s('line', { x1: X(k) - cw * 0.45, y1: y, x2: X(k) + cw * 0.45, y2: y, stroke: '#111216', 'stroke-width': 2.4 }, g); }
   }
   H.text(g, X(k), bot0 + 16, M(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
  });
  H.text(g, 6, 14, 'times each site fires', 'lab small', 'start');
  if (sim) CF.set(cap, 'A real game with ' + (4 * m - 1) + ' chips, random choices: its counts (black ticks) ' + (sim.ok ? 'match every bar' : 'do not match') + ', ' + sim.moves + ' moves in all, and it ended ' + (sim.sorted ? 'weakly sorted' : 'unsorted') + '.');
  else if (grown < 99) CF.set(cap, grown === 0 ? 'Site ' + m + ' never fires: nothing ends beyond it. $f(' + m + ')=0$.' : 'Lemma 3.9\'s recurrence: $f(k)=f(k+1)+2(m-k)-1$. Moving in to site ' + (m - grown) + ' adds ' + (2 * grown - 1) + ', so $f(' + (m - grown) + ')=' + f(m - grown) + '=' + grown + '^2$.');
  else CF.set(cap, 'With $4m-1=' + (4 * m - 1) + '$ chips, site $k$ fires $(m-|k|)^2$ times: ' + range(0, m).map(function (k) { return f(k); }).join(', ') + ' going out from site 0, ' + total + ' moves in all. The steps between neighbours are the odd numbers 1, 3, 5, ..., which add up to squares.');
 }
 draw();
};

/* ---------- labels38: the labels of Section 3.5 and the windows of Lemma 3.10 ---------- */
VIZ.labels38 = function (el) {
 var m = 3, run = null, at = 0;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.slider(top, '$m$ = <b class="v"></b>', 1, 4, 1, m, function (v) { m = v; run = null; picked = null; draw(); });
 var w = 340, hh0 = 250, svg = H.svgBox(el, w, hh0, 'For each label, the window of sites its chips may visit, and where they end'), g = s('g', {}, svg);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var play = H.playButton('Play a random game'); bar.appendChild(play);
 CF.btn(bar, 'Show a whole game at once', function () { H.token(); picked = null; newRun(); at = run.states.length - 1; draw(); });
 legend(el, [['#e0e7ff', 'allowed window', '#2f3bff'], ['#111216', 'final site = label'], ['#ea580c', 'where the chips are now']]);
 function lo(k) { return k > 0 ? Math.floor((k - m) / 2) : k < 0 ? Math.ceil((k - m) / 2) : Math.ceil(-m / 2); }
 function hi(k) { return k > 0 ? Math.floor((k + m) / 2) : k < 0 ? Math.ceil((k + m) / 2) : Math.floor(m / 2); }
 function newRun() {
  var n = 4 * m - 1, L = loopLabels(m), st = CF.start(CF.labels(n)), rnd = CF.rng((Math.random() * 1e9) | 0), states = [st];
  for (;;) { var mv = CF.randomMove(st, CF.loopAll(1), rnd); if (!mv) break; st = CF.fire(st, mv.site, mv.chosen, CF.loopAll(1)); states.push(st); }
  run = { L: L, states: states, m: m };
 }
 var picked = null;
 play.onclick = async function () { var tk = H.token(); picked = null; newRun(); at = 0; draw(); while (at < run.states.length - 1) { await H.sleep(260); if (!H.alive(tk, el)) return; at++; draw(); } };
 function draw() {
  H.clear(g);
  var labs = range(-m, m).reverse(), nr = labs.length, lm = 64, cw = (w - lm - 8) / (2 * m + 1), X = function (k) { return lm + (k + m + 0.5) * cw; };
  var rh = Math.min(26, (hh0 - 40) / nr), y0 = 24;
  var L = loopLabels(m);
  for (var k = -m; k <= m; k++) H.text(g, X(k), 14, M(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
  H.text(g, 4, 14, 'site →', 'lab small', 'start');
  var minp = {}, maxp = {}, cur = {}, outside = 0;
  if (run && run.m === m) {
   for (var i = 0; i <= at; i++) { var st = run.states[i]; CF.sites(st).forEach(function (q) { st[q].forEach(function (c) { var l = L[c - 1]; minp[l] = Math.min(minp[l] == null ? 99 : minp[l], q); maxp[l] = Math.max(maxp[l] == null ? -99 : maxp[l], q); if (q < lo(l) || q > hi(l)) outside++; }); }); }
   var sNow = run.states[at]; CF.sites(sNow).forEach(function (q) { sNow[q].forEach(function (c) { var l = L[c - 1]; (cur[l] = cur[l] || []).push(q); }); });
  }
  labs.forEach(function (lab, r) {
   var y = y0 + r * rh, cnt = lab === -m || lab === 0 || lab === m ? 1 : 2;
   var row = s('g', { tabindex: '0', role: 'button', 'aria-label': 'Label ' + M(lab) }, g); row.style.cursor = 'pointer';
   s('rect', { x: 0, y: y, width: w, height: rh, fill: picked === lab ? '#f5f6ff' : 'transparent' }, row);
   H.text(row, 4, y + rh / 2 + 4, 'label ' + M(lab) + (cnt === 2 ? ' ×2' : ''), 'lab small', 'start');
   var a = lo(lab), b = hi(lab);
   s('rect', { x: X(a) - cw / 2 + 2, y: y + 4, width: (b - a + 1) * cw - 4, height: rh - 8, rx: (rh - 8) / 2, fill: '#e0e7ff', stroke: '#2f3bff', 'stroke-width': 1 }, row);
   if (minp[lab] != null) s('line', { x1: X(minp[lab]), y1: y + rh / 2, x2: X(maxp[lab]) + 0.01, y2: y + rh / 2, stroke: '#9a3412', 'stroke-width': 3, 'stroke-linecap': 'round', opacity: 0.45 }, row);
   s('circle', { cx: X(lab), cy: y + rh / 2, r: 3.2, fill: '#111216' }, row);
   (cur[lab] || []).forEach(function (q, i) { s('circle', { cx: X(q) + (cur[lab].length > 1 ? (i ? 5 : -5) : 0), cy: y + rh / 2, r: 5.5, fill: '#ffedd5', stroke: '#ea580c', 'stroke-width': 1.6 }, row); });
   var fn = function () { picked = lab; draw(); CF.set(cap, 'Label ' + M(lab) + ' (' + (cnt === 2 ? 'two chips' : 'one chip') + '): Lemma 3.10 keeps ' + (cnt === 2 ? 'them' : 'it') + ' between sites ' + M(a) + ' and ' + M(b) + ' for the whole game, and the theorem says ' + (cnt === 2 ? 'both end' : 'it ends') + ' at site ' + M(lab) + '.' + (minp[lab] != null ? ' In this game so far: sites ' + M(minp[lab]) + ' to ' + M(maxp[lab]) + '.' : '')); };
   row.addEventListener('click', fn);
   row.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
  });
  if (picked == null || picked < -m || picked > m) {
   var seq = L.map(M).join(', ');
   if (run && run.m === m) CF.set(cap, (at === run.states.length - 1 ? '<b>Game over</b> after ' + (run.states.length - 1) + ' moves. ' : 'Move ' + at + ' of ' + (run.states.length - 1) + '. ') + 'The dark streaks show every site each label has visited so far. ' + (outside ? 'A chip left its window!' : 'Every chip has stayed inside its window.') + (at === run.states.length - 1 ? ' Each label now sits at its own site: weakly sorted.' : ''));
   else CF.set(cap, 'With $4m-1=' + (4 * m - 1) + '$ chips, sorted from smallest to largest, the labels are ' + seq + ': one chip each for $-m$, 0 and $m$, two chips for every other label. Blue: the window of sites Lemma 3.10 allows for each label. Tap a row, or play a game.');
  }
 }
 draw();
};

/* ---------- diamondconf: a run p and the reordered run p' reach the same diamond configuration ---------- */
VIZ.diamondconf = function (el) {
 var m = 3, n = 4 * m - 1, deg = CF.loopAll(1), seed = 5, which = 'p', i = 0, data;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Which run', [['p', 'Run p'], ['q', 'Run p′ (reordered)']], which, function (v) { which = v; i = 0; show(); });
 var tl = H.svgBox(el, 340, 46, 'The moves of the run in order; dark squares are diamond moves'); var gT = s('g', {}, tl);
 var hold1 = h('div'); el.appendChild(hold1);
 var lab2 = h('p', { 'class': 'vcap', style: 'margin:6px 0 0;font-weight:600' }, 'Diamond configuration'); el.appendChild(lab2);
 var hold2 = h('div'); el.appendChild(hold2);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var bNext = CF.btn(bar, 'Next move', function () { H.token(); step(); }, 'primary');
 var play = H.playButton('Play'); bar.appendChild(play);
 CF.btn(bar, 'New random run', function () { H.token(); seed++; i = 0; make(); show(); });
 var ids = CF.labels(n), col = CF.rangeColour(ids);
 var b1 = CF.board(hold1, { lo: -m, hi: m, w: 340, h: 170, r: 10, colourOf: col, label: 'The run, move by move', aria: 'The run, move by move' });
 var b2 = CF.board(hold2, { lo: -m, hi: m, w: 340, h: 110, r: 10, colourOf: col, label: 'The diamond configuration collected so far', aria: 'The diamond configuration collected so far' });
 function make() {
  var rnd = CF.rng(seed * 977), st = CF.start(ids), log = [];
  for (;;) { var mv = CF.randomMove(st, deg, rnd); if (!mv) break; mv.before = st; st = CF.fire(st, mv.site, mv.chosen, deg); log.push(mv); }
  var names = CF.namesFromEnd(log);
  log.forEach(function (mv, t) { mv.d = names[t][1] <= m - Math.abs(names[t][0]); mv.t = t; });
  var nd = log.filter(function (mv) { return !mv.d; }), dd = log.filter(function (mv) { return mv.d; });
  /* p': replay non-diamond moves then diamond moves with the same chips */
  var q = nd.concat(dd), s2 = CF.start(ids), qStates = [s2], legal = true, same = true;
  q.forEach(function (mv) { var here = s2[mv.site] || []; if (mv.chosen.some(function (c) { return here.indexOf(c) < 0; })) legal = false; if (mv.d && here.join() !== mv.before[mv.site].join()) same = false; s2 = CF.fire(s2, mv.site, mv.chosen, deg); qStates.push(s2); });
  var pStates = [CF.start(ids)]; log.forEach(function (mv) { pStates.push(CF.fire(pStates[pStates.length - 1], mv.site, mv.chosen, deg)); });
  /* s_p collected along p */
  var sp = {}, spAt = [{}];
  log.forEach(function (mv) { if (mv.d) mv.before[mv.site].forEach(function (c) { if (sp[c] == null) sp[c] = mv.site; }); var cp = {}; for (var c in sp) cp[c] = sp[c]; spAt.push(cp); });
  var sPrime = qStates[nd.length], match = true; CF.sites(sPrime).forEach(function (k) { sPrime[k].forEach(function (c) { if (sp[c] !== k) match = false; }); });
  data = { log: log, q: q, nd: nd.length, pStates: pStates, qStates: qStates, spAt: spAt, sPrime: sPrime, match: match && legal, same: same && legal, final: st };
 }
 function toState(map) { var o = {}; for (var c in map) (o[map[c]] = o[map[c]] || []).push(+c); for (var k in o) o[k].sort(num); return o; }
 function step() { var L = data.log.length; if (i < L) { i++; show(); } }
 play.onclick = async function () { var tk = H.token(); if (i >= data.log.length) i = 0; show(); while (i < data.log.length) { await H.sleep(560); if (!H.alive(tk, el)) return; i++; show(); } };
 function show() {
  var order = which === 'p' ? data.log : data.q, states = which === 'p' ? data.pStates : data.qStates, L = order.length;
  H.clear(gT);
  var cw = 320 / L;
  order.forEach(function (mv, j) {
   var x = 10 + j * cw, done = j < i;
   s('rect', { x: x + 1, y: 16, width: cw - 2, height: 18, rx: 3, fill: mv.d ? '#111216' : '#f3f3ef', stroke: j === i - 1 ? 'var(--orange)' : mv.d ? '#111216' : '#8a8378', 'stroke-width': j === i - 1 ? 2.4 : 1, opacity: done || j === i - 1 ? 1 : 0.45 }, gT);
   var te = H.text(gT, x + cw / 2, 29, M(mv.site), 'cf-num'); te.style.fontSize = '9px'; te.style.fill = mv.d ? '#fff' : '#111216';
   if (which === 'q') { var t2 = H.text(gT, x + cw / 2, 11, String(mv.t + 1), 'lab small'); t2.style.fontSize = '8px'; }
  });
  H.text(gT, 10, 44, which === 'p' ? 'run p: squares show the site of each move' : 'run p′: small numbers are each move\'s place in p', 'lab small', 'start').style.fontSize = '9px';
  var cur = states[i], last = i ? order[i - 1] : null, ch = {};
  if (last) last.chosen.forEach(function (c) { ch[c] = 1; });
  b1.draw(cur, { chips: ch, site: last ? last.site : null });
  var coll = which === 'p' ? toState(data.spAt[i]) : (i >= data.nd ? data.sPrime : {});
  b2.draw(coll, {});
  bNext.disabled = i >= L;
  var txt;
  if (which === 'p') {
   if (i === 0) txt = 'Run p is a random game with ' + n + ' chips (one self-loop at every site). Its ' + (m * m) + ' diamond moves (the ' + m + ' by ' + m + ' diamond at the end of the firing order) are dark. Each time a diamond move fires, any chip there that has not been in a diamond move yet is copied below, at that site.';
   else if (i >= L) txt = 'Run p is finished. Below is its diamond configuration $s_p$: every chip at the site of its first diamond move. ' + (data.match ? 'Switch to run p′: after its ' + data.nd + ' non-diamond moves it stands in exactly this configuration.' : 'It differs from p′.');
   else txt = 'Move ' + i + ' of ' + L + ' at site ' + M(last.site) + (last.d ? ', a diamond move with ' + last.before[last.site].length + ' chips present.' : ', not a diamond move.');
  } else {
   if (i === 0) txt = 'Run p′ makes the same moves with the same chips, but all ' + data.nd + ' non-diamond moves first, keeping their order, then the ' + (m * m) + ' diamond moves.';
   else if (i < data.nd) txt = 'Move ' + i + ' of p′ (it was move ' + (last.t + 1) + ' in p). The diamond configuration appears once the non-diamond moves are done.';
   else if (i === data.nd) txt = 'All non-diamond moves are done: 3 chips at the origin and 2 at every other site from ' + M(1 - m) + ' to ' + (m - 1) + '. This reachable configuration $s\'$ is copied below. ' + (data.match ? 'It is exactly the diamond configuration of p, chip for chip.' : 'It differs from p.');
   else txt = 'Diamond move ' + (i - data.nd) + ' of ' + (m * m) + (data.same ? ', with exactly the same 3 chips present as in p.' : ', with different chips present than in p.') + (i >= L ? ' Finished, in the same place as p: weakly sorted.' : '');
  }
  CF.set(cap, txt);
 }
 make(); show();
};

/* ---------- loopbounds: Figure 6, the lower bounds beside each diamond move ---------- */
VIZ.loopbounds = function (el) {
 var m = 3, test = null, picked = null;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.slider(top, '$m$ = <b class="v"></b>', 2, 5, 1, m, function (v) { m = v; test = null; picked = null; draw(); });
 var w = 340, hh = 260, svg = H.svgBox(el, w, hh, 'The diamond of the self-loop graph with a lower bound beside each move'), g = s('g', {}, svg);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 CF.btn(bar, 'Test on a random game', function () { H.token(); runTest(); }, 'primary');
 legend(el, [['#ea580c', 'bound for chips below the site, on its left'], ['#2f3bff', 'mirror bound on the right']]);
 function bound(x, y) { var k = x - y, a = Math.abs(k); return 2 * (m - a) - Math.min(x, y) - 1; }
 function jOf(x, y) { var a = Math.abs(x - y); return m - a - Math.min(x, y); }
 function runTest() {
  var n = 4 * m - 1, L = loopLabels(m), st = CF.start(CF.labels(n)), rnd = CF.rng((Math.random() * 1e9) | 0), log = [], deg = CF.loopAll(1);
  for (;;) { var mv = CF.randomMove(st, deg, rnd); if (!mv) break; st = CF.fire(st, mv.site, mv.chosen, deg); mv.after = st; log.push(mv); }
  var names = CF.namesFromEnd(log), act = {}, pass = 0, tot = 0;
  log.forEach(function (mv, t) {
   var k = names[t][0], i = names[t][1]; if (i > m - Math.abs(k)) return;
   var x = k >= 0 ? k + i - 1 : i - 1, y = k >= 0 ? i - 1 : -k + i - 1, c = 0, a = mv.after;
   CF.sites(a).forEach(function (q) { a[q].forEach(function (id) { var l = L[id - 1]; if (k <= 0 ? (q < k && l < k) : (q > k && l > k)) c++; }); });
   act[x + ',' + y] = c; tot++; if (c >= bound(x, y)) pass++;
  });
  picked = null;
  test = { act: act, pass: pass, tot: tot, sorted: !weakBad(st, (function () { var o = {}; L.forEach(function (l, j) { o[j + 1] = l; }); return o; })()) };
  draw();
 }
 function draw() {
  H.clear(g);
  var nS = 2 * m - 1, cw = (w - 40) / nS, X = function (k) { return 20 + (k + m - 1 + 0.5) * cw; };
  var rh = Math.min(30, (hh - 50) / (2 * m - 1)), Y = function (x, y) { return hh - 30 - (x + y) * rh; };
  var x, y;
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) {
   if (x + 1 < m) H.line(g, X(x - y), Y(x, y), X(x + 1 - y), Y(x + 1, y), 'cf-edge dia');
   if (y + 1 < m) H.line(g, X(x - y), Y(x, y), X(x - y - 1), Y(x, y + 1), 'cf-edge dia');
  }
  for (var k = -(m - 1); k <= m - 1; k++) H.text(g, X(k), hh - 6, M(k), 'lab small' + (k === 0 ? ' cf-zero' : ''));
  var rr = Math.min(9, cw * 0.3);
  for (x = 0; x < m; x++) for (y = 0; y < m; y++) (function (x, y) {
   var k = x - y, cx = X(k), cy = Y(x, y), b = bound(x, y), left = k <= 0;
   var node = s('g', { 'class': 'cf-node dia' + (picked === x + ',' + y ? ' on' : ''), tabindex: '0', role: 'button', 'aria-label': 'Diamond move at site ' + M(k) }, g); node.style.cursor = 'pointer';
   s('circle', { cx: cx, cy: cy, r: rr }, node);
   if (test) { var a = test.act[x + ',' + y]; var te = H.text(node, cx, cy + 3.5, String(a), 'cf-tiny'); te.style.fontSize = '10px'; }
   var bt = H.text(g, cx + (left ? -rr - 3 : rr + 3), cy + 4, String(b), 'lab', left ? 'end' : 'start'); bt.style.fontWeight = '700'; bt.style.fill = left ? 'var(--orange)' : '#2f3bff';
   var fn = function () {
    picked = x + ',' + y; draw();
    var j = jOf(x, y), a2 = test ? test.act[x + ',' + y] : null;
    CF.set(cap, 'Diamond move $(' + x + ',' + y + ')$ at site ' + M(k) + ': the ' + CF.ord(j) + ' of the ' + (m - Math.abs(k)) + ' diamond moves there. ' + (left ? 'Lemma 3.12: after it, at least <b>' + b + '</b> chips with labels less than ' + M(k) + ' are left of site ' + M(k) + '.' : 'By symmetry: after it, at least <b>' + b + '</b> chips with labels greater than ' + k + ' are right of site ' + k + '.') + (a2 != null ? ' In the test game: ' + a2 + (a2 >= b ? ', enough.' : ', too few!') : ''));
   };
   node.addEventListener('click', fn);
   node.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
  })(x, y);
  if (!picked) {
   if (test) CF.set(cap, 'A random game with ' + (4 * m - 1) + ' chips: the number inside each move is the real count right after it. ' + test.pass + ' of ' + test.tot + ' moves meet their bound' + (test.pass === test.tot ? ', so every bound held' : '') + ', and the game ended ' + (test.sorted ? 'weakly sorted' : 'unsorted') + '. Tap a move for details.');
   else CF.set(cap, 'The ' + (m * m) + ' diamond moves for $4m-1=' + (4 * m - 1) + '$ chips, earliest at the top (Figure 6). The top move at site $k$ carries $m-|k|$, and each later move there adds 1, ending at $2(m-|k|)-1$ after the last one: exactly the number of chips that must end left of $k$ (Theorem 3.13). Tap a move.');
  }
 }
 draw();
};

/* ---------- loopposets: Figures 7 (left) and 9 ---------- */
VIZ.loopposets = function (el) {
 var n = 15;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Number of chips', [[15, '15'], [16, '16'], [17, '17'], [18, '18']].map(function (p) { return [p[0], p[1] + ' chips']; }), n, function (v) { n = v; build(); });
 var box = h('div'); el.appendChild(box);
 var cap = CF.cap(el, '');
 legend(el, [['#111216', 'diamond'], ['#ea580c', 'tapped move'], ['#16a34a', 'before it'], ['#2f3bff', 'after it']]);
 function build() {
  box.innerHTML = '';
  var P = CF.poset('loop' + n); if (!P) { CF.set(cap, 'The poset data did not load.'); return; }
  var dia = n % 2 === 1 ? 4 : 0;
  CF.posetView(box, P, { w: 340, maxH: 380, m: dia, labels: 'kj', label: 'Firing order poset for the self-loop graph with ' + n + ' chips', onPick: function (a, nb, na) { CF.set(cap, CF.moveText(P, a, nb, na)); } });
  var P15 = CF.poset('loop15'), extra = P15 ? P.moves.length - P15.moves.length : 0;
  var txt = n + ' chips: ' + P.moves.length + ' moves, earlier moves higher. ';
  if (n === 15) txt += '$15=4\\cdot4-1$: the black 4 by 4 diamond at the bottom holds the last 16 moves, and the shape above it is small.';
  else if (n === 17) txt += '$17=4\\cdot4+1$: the same black diamond at the bottom, but ' + extra + ' more moves on top: an extra triangle above the diamond that can push chips past their sorted places.';
  else txt += 'With an even number of chips the bottom is not a diamond grid: the last moves can happen with 4 chips present, so they need not sort.';
  CF.set(cap, txt + ' Tap a move to see what must come before and after it.');
 }
 build();
};

/* ---------- oddfail: odd numbers of chips in the two-chip game ---------- */
VIZ.oddfail = function (el) {
 var data = (D().endings2 || []).map(function (p) { return { x: p[0], v: p[1], hot: p[0] % 2 === 1 }; });
 var t1 = h('p', { 'class': 'vcap', style: 'margin:0;font-weight:600' }, 'Different endings, every order tried (computer, log scale)'); el.appendChild(t1);
 CF.bars(el, data, { w: 340, h: 150, ylog: true, label: 'Number of different endings of the two-chip game for 2 to 8 chips' });
 var n = 5, seed = 1, run, at, alt = null;
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Number of chips', [[3, '3 chips'], [5, '5 chips'], [7, '7 chips']], n, function (v) { n = v; reset(); });
 var hold = h('div'); el.appendChild(hold);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var play = H.playButton('Play a random game'); bar.appendChild(play);
 var altBar = CF.bar(el);
 var board;
 function reset() {
  hold.innerHTML = ''; altBar.innerHTML = ''; alt = null;
  var m = (n - 1) / 2;
  board = CF.board(hold, { lo: -m, hi: m, w: 340, h: 180, r: 11, colourOf: CF.rangeColour(CF.labels(n)), label: 'Two-chip game with ' + n + ' chips', aria: 'Two-chip game with ' + n + ' chips' });
  run = null; board.draw(CF.start(CF.labels(n)), {});
  CF.set(cap, 'Odd numbers of chips do not sort for sure: the bars show 3, 12 and 54 different endings for 3, 5 and 7 chips. Press play to see why: the very last move always has 3 chips to choose from.');
 }
 function finish() {
  var last = run.log[run.log.length - 1], k = last.site, three = last.before[k].slice(), pre = last.before;
  var sorted = CF.sorted(run.final);
  CF.set(cap, 'Finished, ' + (sorted ? 'sorted this time' : '<b>not sorted</b>') + '. The last move was at site ' + M(k) + ' with <b>3 chips present</b>: ' + three.join(', ') + '. It had to fire 2 of them, which can be done in 3 ways. Try each one:');
  altBar.innerHTML = '';
  [[0, 1], [0, 2], [1, 2]].forEach(function (pr) {
   var pair = [three[pr[0]], three[pr[1]]];
   CF.btn(altBar, 'Fire ' + pair[0] + ' and ' + pair[1], function () {
    H.token(); var fin = CF.fire(pre, k, pair, CF.LINE), ch = {}; pair.forEach(function (c) { ch[c] = 1; });
    board.draw(fin, { chips: ch });
    var bad = CF.disorder(fin), p = posOf(fin), inOrder = p[three[0]] <= p[three[1]] && p[three[1]] <= p[three[2]];
    CF.set(cap, 'Firing ' + pair[0] + ' and ' + pair[1] + ' at site ' + M(k) + ': the three chips ' + three.join(', ') + ' end ' + (inOrder ? '<b>in order</b>' : '<b>out of order</b>') + '. ' + (bad ? 'The whole row is not sorted: chip ' + bad[0] + ' ends right of chip ' + bad[1] + (inOrder ? ' (that happened earlier in the game).' : '.') : 'The whole row is <b>sorted</b>.') + ' Only firing the smallest and the largest of the three keeps them in order.');
   });
  });
 }
 play.onclick = async function () {
  var tk = H.token(); altBar.innerHTML = '';
  run = runLog(CF.start(CF.labels(n)), CF.LINE, CF.rng(seed++ * 7919 + n));
  var st = CF.start(CF.labels(n)); board.draw(st, {});
  for (var i = 0; i < run.log.length; i++) {
   var mv = run.log[i], ch = {}; mv.chosen.forEach(function (c) { ch[c] = 1; });
   board.draw(mv.before, { site: mv.site, chips: ch });
   CF.set(cap, 'Move ' + (i + 1) + ' of ' + run.log.length + ': site ' + M(mv.site) + ' has ' + mv.present + ' chips and fires ' + mv.chosen.join(' and ') + '.');
   await H.sleep(i === run.log.length - 1 ? 900 : 420); if (!H.alive(tk, el)) return;
   if (i < run.log.length - 1) { board.draw(CF.fire(mv.before, mv.site, mv.chosen, CF.LINE), {}); await H.sleep(300); if (!H.alive(tk, el)) return; }
  }
  board.draw(run.final, {});
  finish();
 };
 reset();
};

/* ---------- loopfail: the Section 4.2 construction with 9 chips ---------- */
VIZ.loopfail = function (el) {
 var LAB = { 1: -2, 2: -2, 3: -1, 4: -1, 5: 0, 6: 1, 7: 1, 8: 2, 9: 2 }, deg = CF.loopAll(1), seed = 1;
 var hold = h('div'); el.appendChild(hold);
 var bar2 = CF.bar(el);
 CF.btn(bar2, 'Another run of the recipe', function () { H.token(); seed++; build(); });
 legend(el, [['#fee2e2', 'the two chips labelled −2 (held back)', '#be123c'], ['#ffedd5', 'small labels', '#ea580c'], ['#e0e7ff', 'large labels', '#2f3bff']]);
 var rc = CF.rangeColour([-2, 2]);
 function colourOf(c) { return LAB[c] === -2 ? ['#fee2e2', '#be123c'] : rc(LAB[c]); }
 function build() {
  hold.innerHTML = '';
  var rnd = CF.rng(seed * 4241 + 17), st = CF.start(range(1, 9)), log = [], p1 = 0;
  for (;;) {
   var opts = CF.sites(st).filter(function (k) { return st[k].filter(function (c) { return LAB[c] !== -2; }).length >= 3; });
   if (!opts.length) break;
   var k = opts[Math.floor(rnd() * opts.length)], free = st[k].filter(function (c) { return LAB[c] !== -2; });
   var ch = CF.sample(free, 3, rnd).sort(num);
   log.push({ site: k, chosen: ch, present: st[k].length, phase: 1 }); st = CF.fire(st, k, ch, deg);
  }
  p1 = log.length; var mid = st;
  for (;;) { var mv = CF.randomMove(st, deg, rnd); if (!mv) break; mv.phase = 2; log.push(mv); st = CF.fire(st, mv.site, mv.chosen, deg); }
  var fin = st, bad = weakBad(fin, LAB), stuck = (fin[-2] || []).filter(function (c) { return LAB[c] === -1; });
  var midStuck = (mid[-2] || []).filter(function (c) { return LAB[c] === -1; });
  var lbl = function (c) { return M(LAB[c]); };
  var frames = CF.framesFrom(CF.start(range(1, 9)), log, deg, function (t, mv, state, before) {
   if (t < 0) return 'Nine chips at the origin, $n=4m+1$ with $m=2$. Labels: −2, −2, −1, −1, 0, 1, 1, 2, 2. The recipe of Section 4.2: hold back both chips labelled −2 (red) as long as possible.';
   var who = mv.chosen.map(lbl).join(', ');
   if (mv.phase === 1) {
    if (before) return 'Stage 1, move ' + (t + 1) + ': site ' + M(mv.site) + ' fires chips labelled ' + who + ' (never a red one).';
    if (t === p1 - 1) return 'Stage 1 is over: no site has 3 chips apart from the red ones. The other 7 chips have played their own 7-chip game and ended weakly sorted, so a chip labelled −1 now sits at site −2.';
    return 'After move ' + (t + 1) + '. The red chips are still at the origin.';
   }
   if (before) return 'Stage 2, move ' + (t + 1) + ': now the red chips may fire too. Site ' + M(mv.site) + ' fires chips labelled ' + who + '.';
   if (t === log.length - 1) return '<b>Finished, not weakly sorted.</b> Site −2 never fires (it never holds 3 chips), so the chip labelled −1 is stuck at site −2 while a chip labelled −2 ends to its right, at site ' + M(posOf(fin)[bad ? bad[0] : 1]) + '.';
   return 'After move ' + (t + 1) + '. Site −2 still holds the chip labelled −1.';
  });
  var hiEnd = {}; stuck.forEach(function (c) { hiEnd[c] = 1; }); if (bad) hiEnd[bad[0]] = 1;
  frames[frames.length - 1].hl = { chips: hiEnd };
  frames[2 * p1].hl = { chips: (function () { var o = {}; midStuck.forEach(function (c) { o[c] = 1; }); return o; })() };
  CF.replay(hold, frames, { lo: -2, hi: 2, w: 340, h: 200, r: 11, colourOf: colourOf, chipText: lbl, speed: 650, playLabel: 'Play', label: 'The Section 4.2 recipe with 9 chips', aria: 'The Section 4.2 recipe with 9 chips' });
 }
 build();
};

/* ---------- loopendings: computer counts of endings on the self-loop graph ---------- */
VIZ.loopendings = function (el) {
 var raw = D().endingsLoop || [], full = {};
 raw.forEach(function (p) { full[p[0]] = p[1]; });
 var t1 = h('p', { 'class': 'vcap', style: 'margin:0;font-weight:600' }, 'Different endings, every order tried (computer, log scale)'); el.appendChild(t1);
 var bars = CF.bars(el, raw.map(function (p) { return { x: p[0], v: p[1], hot: p[1] === 1 }; }), { w: 340, h: 160, ylog: true, label: 'Number of different endings on the self-loop graph for 3 to 9 chips' });
 var cap = CF.cap(el, 'Dark blue bars: exactly one ending. That happens for 3 and 7 chips (3 more than a multiple of 4); 4, 5, 6, 8 and 9 chips have several. Pick a size below and let the computer play random games.');
 var n = 11, found = {};
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Number of chips', range(4, 11).map(function (v) { return [v, String(v)]; }), n, function (v) { n = v; found = {}; out.innerHTML = ''; });
 var bar = CF.bar(el);
 var play = H.playButton('Play 200 random games'); bar.appendChild(play);
 CF.btn(bar, 'Grow the bars', function () { bars.grow(); });
 var out = CF.cap(el, '');
 play.onclick = async function () {
  var tk = H.token(), deg = CF.loopAll(1), rnd = CF.rng((Math.random() * 1e9) | 0), games = 0;
  for (var b = 0; b < 4; b++) {
   for (var i = 0; i < 50; i++) { var r = CF.run(CF.start(CF.labels(n)), deg, rnd); var k = CF.key(r.final); found[k] = found[k] || (CF.sorted(r.final) ? 'sorted' : 'unsorted'); games++; }
   var keys = Object.keys(found), ns = keys.filter(function (k) { return found[k] === 'sorted'; }).length;
   CF.set(out, games + ' random games with ' + n + ' chips (plus any earlier presses): <b>' + keys.length + '</b> different ending' + (keys.length === 1 ? '' : 's') + ' found, ' + ns + ' of them weakly sorted. ' + (full[n] ? 'Trying every order gives ' + full[n] + ' in all.' : n === 11 ? 'Theorem 3.13 says 11 chips (3 more than a multiple of 4) always give the same, weakly sorted ending.' : 'Random games only find some endings: the true number can be larger.'));
   await H.sleep(30); if (!H.alive(tk, el)) return;
  }
 };
};

/* ---------- r2loops: two edges and two self-loops at every site ---------- */
VIZ.r2loops = function (el) {
 var raw = D().endingsR2loops || [];
 var t1 = h('p', { 'class': 'vcap', style: 'margin:0;font-weight:600' }, 'Different endings, every order tried (computer, log scale)'); el.appendChild(t1);
 CF.bars(el, raw.map(function (p) { return { x: p[0], v: p[1], hot: p[1] === 1 }; }), { w: 340, h: 160, ylog: true, label: 'Number of different endings with two edges and two self-loops, 6 to 14 chips' });
 CF.cap(el, 'Each move takes 6 chips: the 2 smallest go left, 2 stay, the 2 largest go right. Only 6 and 14 chips (2 times 3 and 2 times 7) give one ending. 8 and 12 chips are divisible by $2r=4$ and still have many endings, and so does 10.');
 var n = 14, endings = {};
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Number of chips', raw.map(function (p) { return [p[0], String(p[0])]; }), n, function (v) { n = v; endings = {}; build(); });
 var hold = h('div'); el.appendChild(hold);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var play = H.playButton('Play a random game'); bar.appendChild(play);
 var board, deg = CF.loopAll(2);
 function build() {
  hold.innerHTML = '';
  var rg = CF.siteRange(n, deg);
  board = CF.board(hold, { lo: rg[0], hi: rg[1], w: 340, h: n > 10 ? 236 : 200, r: n > 10 ? 10 : 11, colourOf: CF.pairColour(CF.labels(n), 2), label: 'Game with two edges and two loops, ' + n + ' chips', aria: 'Game with two edges and two loops, ' + n + ' chips' });
  board.draw(CF.start(CF.labels(n)), {});
  CF.set(cap, n + ' chips, coloured in pairs {1,2}, {3,4}, .... Weakly sorted here means no chip ends right of a bigger one. Press play.');
 }
 play.onclick = async function () {
  var tk = H.token(), r = runLog(CF.start(CF.labels(n)), deg, CF.rng((Math.random() * 1e9) | 0));
  for (var i = 0; i < r.log.length; i++) {
   var mv = r.log[i], ch = {}; mv.chosen.forEach(function (c) { ch[c] = 1; });
   board.draw(mv.before, { site: mv.site, chips: ch }); await H.sleep(300); if (!H.alive(tk, el)) return;
  }
  board.draw(r.final, {});
  var k = CF.key(r.final), isNew = !endings[k]; endings[k] = 1;
  var bad = CF.disorder(r.final), nE = Object.keys(endings).length;
  CF.set(cap, 'Finished after ' + r.log.length + ' moves: ' + (bad ? '<b>not sorted</b>, chip ' + bad[0] + ' ends right of chip ' + bad[1] + '.' : '<b>weakly sorted</b>.') + ' Different endings seen with ' + n + ' chips so far: ' + nE + (isNew && nE > 1 ? ' (a new one)' : '') + '.');
 };
 build();
};

/* ---------- twoconds: the two conditions of Section 5 ---------- */
VIZ.twoconds = function (el) {
 var mode = 'ok', runs = 0, ends = { F: 0, G: 0 };
 var top = h('div', { 'class': 'cf-top' }); el.appendChild(top);
 H.seg(top, 'Which system', [['ok', 'Both conditions hold'], ['bad', 'Condition (2) fails']], mode, function (v) { mode = v; runs = 0; ends = { F: 0, G: 0 }; draw(); });
 var w = 340, hh = 322, svg = H.svgBox(el, w, hh, 'Many paths from the start funnel into a locally confluent region, which then leads to the end'), g = s('g', {}, svg), gDot = s('g', {}, svg);
 var cap = CF.cap(el, '');
 var bar = CF.bar(el);
 var play = H.playButton('Send one run'); bar.appendChild(play);
 var play10 = H.playButton('Send 10 runs'); bar.appendChild(play10);
 /* a fixed layered graph: start, three layers, three entry states, a 2x2 diamond under each entry, the end */
 var N = {}, E = [];
 function node(id, x, y) { N[id] = { x: x, y: y, id: id }; }
 node('S', 170, 22);
 [[60, 120, 200, 280], [40, 100, 160, 220, 290], [70, 150, 230, 300]].forEach(function (xs, L) { xs.forEach(function (x, i) { node('L' + L + i, x, 62 + L * 38); }); });
 var ex = [60, 150, 240];
 ex.forEach(function (x, i) { node('E' + i, x, 182); node('A' + i, x - 22, 212); node('B' + i, x + 22, 212); node('C' + i, x, 242); });
 node('F', 150, 294); node('G', 286, 294);
 function edge(a, b) { E.push([a, b]); }
 ['L00', 'L01', 'L02', 'L03'].forEach(function (b) { edge('S', b); });
 [['L00', ['L10', 'L11']], ['L01', ['L10', 'L11', 'L12']], ['L02', ['L12', 'L13']], ['L03', ['L13', 'L14']]].forEach(function (p) { p[1].forEach(function (b) { edge(p[0], b); }); });
 [['L10', ['L20']], ['L11', ['L20', 'L21']], ['L12', ['L21', 'L22']], ['L13', ['L22', 'L23']], ['L14', ['L23']]].forEach(function (p) { p[1].forEach(function (b) { edge(p[0], b); }); });
 [['L20', ['E0']], ['L21', ['E0', 'E1']], ['L22', ['E1', 'E2']], ['L23', ['E2']]].forEach(function (p) { p[1].forEach(function (b) { edge(p[0], b); }); });
 [0, 1, 2].forEach(function (i) { edge('E' + i, 'A' + i); edge('E' + i, 'B' + i); edge('A' + i, 'C' + i); edge('B' + i, 'C' + i); });
 function target(i) { return mode === 'bad' && i === 2 ? 'G' : 'F'; }
 function out(id) { var o = E.filter(function (e) { return e[0] === id; }).map(function (e) { return e[1]; }); if (/^C/.test(id)) o = [target(+id[1])]; return o; }
 var trail = {};
 function draw() {
  H.clear(g);
  s('path', { d: 'M18 168 L322 168 L322 256 L18 256 Z', fill: '#f5f6ff', stroke: '#c7cdfa', 'stroke-dasharray': '5 4', rx: 10 }, g);
  var tr = H.text(g, 22, 264, 'locally confluent region (the diamond)', 'lab small', 'start'); tr.style.fill = '#2f3bff';
  var all = E.slice(); [0, 1, 2].forEach(function (i) { all.push(['C' + i, target(i)]); });
  all.forEach(function (e) { var a = N[e[0]], b = N[e[1]]; var ln = H.line(g, a.x, a.y, b.x, b.y, 'cf-edge' + (/^[EABC]/.test(e[0]) ? ' dia' : '')); if (trail[e[0] + '>' + e[1]]) { ln.setAttribute('stroke', 'var(--orange)'); ln.setAttribute('stroke-width', Math.min(4, 1 + trail[e[0] + '>' + e[1]] * 0.5)); } });
  Object.keys(N).forEach(function (id) {
   if (id === 'G' && mode !== 'bad') return;
   var q = N[id], big = id === 'S' || id === 'F' || id === 'G';
   s('circle', { cx: q.x, cy: q.y, r: big ? 9 : 5, fill: id === 'G' ? '#fee2e2' : big ? '#111216' : /^[EABC]/.test(id) ? '#111216' : '#fff', stroke: id === 'G' ? '#be123c' : '#111216', 'stroke-width': 1.4 }, g);
  });
  H.text(g, 186, 26, 'start', 'lab small', 'start');
  H.text(g, N.F.x - 14, N.F.y + 4, 'end' + (runs ? ' (' + ends.F + ')' : ''), 'lab small', 'end');
  if (mode === 'bad') { var tg = H.text(g, N.G.x, N.G.y + 22, 'another end' + (runs ? ' (' + ends.G + ')' : ''), 'lab small'); tg.style.fill = '#be123c'; }
  H.text(g, 326, 188, 'entry states', 'lab small', 'end');
  if (!runs) CF.set(cap, mode === 'ok' ? 'Top: many different paths through the early moves (no local confluence there). They all enter the shaded region. Condition (1): inside it every little square closes up, so each entry state has one end. Condition (2): every entry state leads to the <b>same</b> end. Send some runs.' : 'Now the right-hand entry state leads somewhere else. The region is still locally confluent (condition 1), but condition (2) fails, so the ending depends on the early choices, as with odd numbers of chips in Section 4.1.');
  else CF.set(cap, runs + ' run' + (runs === 1 ? '' : 's') + ' sent. ' + (mode === 'ok' ? 'Every one finished at the same end, whichever path it took: conditions (1) and (2) together give one ending. In the paper, (1) is the diamond of Lemma 2.6 and (2) comes from the bounds on where chips can be when they enter it.' : ends.F + ' finished at the black end, ' + ends.G + ' at the red one: entering the region is not enough without condition (2).'));
 }
 async function send(fast) {
  var tk = H.token(), id = 'S', dot = s('circle', { cx: N.S.x, cy: N.S.y, r: 6, fill: 'var(--orange)', stroke: '#fff', 'stroke-width': 1.5 }, gDot);
  while (true) {
   var o = out(id); if (!o.length) break;
   var nx = o[Math.floor(Math.random() * o.length)], a = N[id], b = N[nx], steps = H.reduce ? 1 : fast ? 4 : 10;
   for (var i = 1; i <= steps; i++) { var u = H.ease(i / steps); dot.setAttribute('cx', a.x + (b.x - a.x) * u); dot.setAttribute('cy', a.y + (b.y - a.y) * u); await H.sleep(fast ? 14 : 30); if (!H.alive(tk, el)) { dot.remove(); return false; } }
   trail[id + '>' + nx] = (trail[id + '>' + nx] || 0) + 1; id = nx;
  }
  dot.remove(); runs++; ends[id]++; draw(); return true;
 }
 play.onclick = function () { trail = {}; send(false); };
 play10.onclick = async function () { trail = {}; for (var i = 0; i < 10; i++) { var ok = await send(true); if (!ok) return; } };
 draw();
};

});
/* OPAC-007 reader: the paper's nine figures, redrawn by this site from computed data,
   and the pass that draws them into the reading copy. Loaded last. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, CF = H.CF, FIG = H.FIG;
function panels(el, cls, items) {
 var box = h('div', { 'class': cls }); el.appendChild(box);
 items.forEach(function (it) {
  var d = h('div'); box.appendChild(d);
  var P = CF.poset(it[0]);
  if (!P) { d.appendChild(h('p', { 'class': 'figlab' }, it[1] + ' (not available)')); return; }
  CF.posetView(d, P, { w: 340, maxH: it[3] || 300, m: it[2] || 0, trace: false, label: 'Hasse diagram of the firing order poset, ' + it[1] });
  d.appendChild(h('p', { 'class': 'figlab' }, it[1]));
 });
}
FIG['poset10-11'] = function (el) { panels(el, 'twofig', [['line10', '$n=10$', 5], ['line11', '$n=11$']]); };
FIG['poset10-11full'] = FIG['poset10-11'];
FIG['poset20-21'] = function (el) { panels(el, 'twofig', [['line20', '$n=20$', 10, 420], ['line21', '$n=21$', 0, 420]]); };
FIG['loop15-exp3'] = function (el) { panels(el, 'twofig', [['loop15', 'self-loops, $n=15$', 4], ['exp3_32', 'exponential edges, $t=3$, $n=32$']]); };
FIG['loop15-18'] = function (el) { panels(el, 'fourfig', [['loop15', '$n=15$', 4], ['loop16', '$n=16$'], ['loop17', '$n=17$', 4], ['loop18', '$n=18$']]); };
FIG.bottom10 = function (el) { CF.drawBottom(el, { names: 'kj' }); };

/* a diamond of side m drawn as a grid; returns helpers */
function diamond(el, m, w, label, dy) {
 var dx = (w - 40) / (2 * m), hh = 30 + (2 * m - 2) * (dy || 20) + 40;
 dy = dy || 20;
 var svg = H.svgBox(el, w, hh, label);
 var X = function (x, y) { return w / 2 + (x - y) * dx; }, Y = function (x, y) { return hh - 34 - (x + y) * dy; };
 return { svg: svg, X: X, Y: Y, dx: dx, dy: dy, hh: hh };
}
function node(svg, x, y, cls) { var g = s('g', { 'class': 'cf-node ' + (cls || '') }, svg); s('circle', { cx: x, cy: y, r: 4.5 }, g); return g; }

/* Figure 4: the three steps of Lemma 2.6, and the edges known after the second */
FIG.induction = function (el) {
 var box = h('div', { 'class': 'twofig' }); el.appendChild(box);
 /* top left: base case */
 var a = h('div'); box.appendChild(a);
 var A = diamond(a, 2, 160, 'Base case: the last move at site 0 comes after the last moves at sites 1 and -1', 30);
 [[1, 0], [0, 1]].forEach(function (p) { H.line(A.svg, A.X(0, 0), A.Y(0, 0), A.X(p[0], p[1]), A.Y(p[0], p[1]), 'cf-edge dia'); });
 [[0, 0, '$0_1$'], [1, 0, '$1_1$'], [0, 1, '$(-1)_1$']].forEach(function (p) { node(A.svg, A.X(p[0], p[1]), A.Y(p[0], p[1]), 'dia'); });
 H.text(A.svg, A.X(0, 0), A.Y(0, 0) + 18, '0₁ = (0,0)', 'lab small'); H.text(A.svg, A.X(1, 0) + 4, A.Y(1, 0) - 8, '1₁', 'lab small'); H.text(A.svg, A.X(0, 1) - 4, A.Y(0, 1) - 8, '(−1)₁', 'lab small');
 a.appendChild(h('p', { 'class': 'figlab' }, 'base case'));
 /* top middle: inductive step on the border */
 var b = h('div'); box.appendChild(b);
 var B = diamond(b, 3, 160, 'Inductive step for the last move at each site', 26);
 H.line(B.svg, B.X(0, 1), B.Y(0, 1), B.X(0, 2), B.Y(0, 2), 'cf-edge dia');
 H.line(B.svg, B.X(0, 1), B.Y(0, 1), B.X(1, 1), B.Y(1, 1), 'cf-edge red');
 H.line(B.svg, B.X(0, 0), B.Y(0, 0), B.X(0, 1), B.Y(0, 1), 'cf-edge dia');
 [[0, 0], [0, 1], [0, 2], [1, 1]].forEach(function (p) { node(B.svg, B.X(p[0], p[1]), B.Y(p[0], p[1]), 'dia'); });
 H.text(B.svg, B.X(0, 1) - 6, B.Y(0, 1) + 4, '(0,x)', 'lab small', 'end'); H.text(B.svg, B.X(0, 0) - 6, B.Y(0, 0) + 4, '(0,x−1)', 'lab small', 'end');
 H.text(B.svg, B.X(0, 2) - 6, B.Y(0, 2) + 4, '(0,x+1)', 'lab small', 'end'); H.text(B.svg, B.X(1, 1) + 6, B.Y(1, 1) + 4, '(1,x)', 'lab small', 'start');
 b.appendChild(h('p', { 'class': 'figlab' }, 'last move at each site'));
 /* top right: main step */
 var c = h('div'); box.appendChild(c);
 var C = diamond(c, 3, 160, 'Main inductive step: four edges below (x,y) give the two edges above it', 26);
 var ctr = [1, 1];
 [[[1, 1], [0, 1]], [[1, 1], [1, 0]], [[0, 1], [0, 0]], [[1, 0], [0, 0]]].forEach(function (e) { H.line(C.svg, C.X(e[0][0], e[0][1]), C.Y(e[0][0], e[0][1]), C.X(e[1][0], e[1][1]), C.Y(e[1][0], e[1][1]), 'cf-edge dia'); });
 [[[2, 1], [1, 1]], [[1, 2], [1, 1]]].forEach(function (e) { var l = H.line(C.svg, C.X(e[0][0], e[0][1]), C.Y(e[0][0], e[0][1]), C.X(e[1][0], e[1][1]), C.Y(e[1][0], e[1][1]), 'cf-edge red'); l.setAttribute('stroke-dasharray', '4 3'); });
 [[0, 0], [1, 0], [0, 1], [1, 1], [2, 1], [1, 2]].forEach(function (p) { node(C.svg, C.X(p[0], p[1]), C.Y(p[0], p[1]), p[0] + p[1] === 3 ? '' : 'dia'); });
 H.text(C.svg, C.X(1, 1) + 8, C.Y(1, 1) + 4, '(x,y)', 'lab small', 'start'); H.text(C.svg, C.X(0, 0) + 8, C.Y(0, 0) + 4, '(x−1,y−1)', 'lab small', 'start');
 c.appendChild(h('p', { 'class': 'figlab' }, 'main step'));
 /* bottom: n = 10 after the border step */
 var d = h('div'); box.appendChild(d);
 var m = 5, D = diamond(d, m, 160, 'Edges known after the border step, for n = 10', 12);
 for (var k = 0; k < m - 1; k++) {
  H.line(D.svg, D.X(k, 0), D.Y(k, 0), D.X(k + 1, 0), D.Y(k + 1, 0), 'cf-edge dia');
  H.line(D.svg, D.X(0, k), D.Y(0, k), D.X(0, k + 1), D.Y(0, k + 1), 'cf-edge dia');
  if (k >= 1) { H.line(D.svg, D.X(k, 1), D.Y(k, 1), D.X(k, 0), D.Y(k, 0), 'cf-edge dia'); H.line(D.svg, D.X(1, k), D.Y(1, k), D.X(0, k), D.Y(0, k), 'cf-edge dia'); }
 }
 H.line(D.svg, D.X(m - 1, 1), D.Y(m - 1, 1), D.X(m - 1, 0), D.Y(m - 1, 0), 'cf-edge dia');
 H.line(D.svg, D.X(1, m - 1), D.Y(1, m - 1), D.X(0, m - 1), D.Y(0, m - 1), 'cf-edge dia');
 for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) if (x === 0 || y === 0 || x === 1 || y === 1) node(D.svg, D.X(x, y), D.Y(x, y), 'dia');
 d.appendChild(h('p', { 'class': 'figlab' }, '$n=10$ after that step'));
 H.math(el);
};

/* Figure 5: the chips written beside each move of the diamond (n = 10) */
FIG.bounds10 = function (el) {
 var m = 5, w = 340, D = diamond(el, m, w, 'Diagram for Lemma 2.9: beside each move, the chip that must be at or left of its site, and the chip that must be at or right of it', 24);
 var hh = D.hh;
 for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
  if (x + 1 < m) H.line(D.svg, D.X(x, y), D.Y(x, y), D.X(x + 1, y), D.Y(x + 1, y), 'cf-edge dia');
  if (y + 1 < m) H.line(D.svg, D.X(x, y), D.Y(x, y), D.X(x, y + 1), D.Y(x, y + 1), 'cf-edge dia');
 }
 for (x = 0; x < m; x++) for (y = 0; y < m; y++) {
  node(D.svg, D.X(x, y), D.Y(x, y), 'dia');
  var L = H.text(D.svg, D.X(x, y) - 7, D.Y(x, y) + 4, CF.minus(-(y + 1)), 'lab small', 'end');
  var R = H.text(D.svg, D.X(x, y) + 7, D.Y(x, y) + 4, String(x + 1), 'lab small', 'start');
  if (y === 3) L.style.fill = '#ea580c', L.style.fontWeight = '700';
  if (x === 2) R.style.fill = '#ea580c', R.style.fontWeight = '700';
 }
 /* arrows at the bottom: last moves send chips to their sorted sites */
 var yb = hh - 12;
 for (var k = -m; k <= m; k++) if (k) H.text(D.svg, w / 2 + k * D.dx, yb, CF.minus(k), 'lab small');
 for (x = 0; x < m; x++) { var a = [D.X(x, 0), D.Y(x, 0)]; var l = H.line(D.svg, a[0], a[1] + 5, w / 2 + (x + 1) * D.dx, yb - 10, 'cf-edge'); l.setAttribute('stroke-dasharray', '2 2'); }
 for (y = 0; y < m; y++) { var b = [D.X(0, y), D.Y(0, y)]; var l2 = H.line(D.svg, b[0], b[1] + 5, w / 2 - (y + 1) * D.dx, yb - 10, 'cf-edge'); l2.setAttribute('stroke-dasharray', '2 2'); }
};

/* Figure 6: lower bounds beside each diamond move for the self-loop graph (m = 5) */
FIG.loopbounds = function (el) {
 var m = 5, w = 340, D = diamond(el, m, w, 'Diagram for Lemma 3.12: beside each diamond move, a lower bound on how many smaller chips are already to the left of its site', 24);
 for (var x = 0; x < m; x++) for (var y = 0; y < m; y++) {
  if (x + 1 < m) H.line(D.svg, D.X(x, y), D.Y(x, y), D.X(x + 1, y), D.Y(x + 1, y), 'cf-edge dia');
  if (y + 1 < m) H.line(D.svg, D.X(x, y), D.Y(x, y), D.X(x, y + 1), D.Y(x, y + 1), 'cf-edge dia');
 }
 for (x = 0; x < m; x++) for (y = 0; y < m; y++) {
  node(D.svg, D.X(x, y), D.Y(x, y), 'dia');
  var k = x - y, v = 2 * (m - Math.abs(k)) - 1 - Math.min(x, y);
  if (k <= 0) H.text(D.svg, D.X(x, y) - 7, D.Y(x, y) + 4, String(v), 'lab small', 'end');
  if (k >= 0) H.text(D.svg, D.X(x, y) + 7, D.Y(x, y) + 4, String(v), 'lab small', 'start');
 }
 for (var kk = -m; kk <= m; kk++) H.text(D.svg, w / 2 + kk * D.dx, D.hh - 12, CF.minus(kk), 'lab small');
};

/* draw every figure in the reading copy */
Array.prototype.forEach.call(document.querySelectorAll('.pfig-art[data-fig]'), function (el) {
 var f = FIG[el.getAttribute('data-fig')];
 if (!f || el.children.length) return;
 try { f(el); H.math(el); } catch (e) { if (window.console) console.error('figure ' + el.getAttribute('data-fig'), e); }
});
});
