/* Pictures and animations for read/opac-038.html. Drawn by this site; numbers computed live or from opac-038-data.js. */
/* Shared helpers for the OPAC-038 reader's pictures. Loaded before the other
   opac-038-viz files; adds film, axes, seg, slider and data access to H. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s;
H.D = window.OPAC38 || {};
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
/* partitions of n, largest part first, in the order used by OPAC38.tables */
H.partitions = function (n) {
 var out = [];
 (function rec(rest, max, acc) { if (!rest) { out.push(acc.slice()); return; } for (var k = Math.min(rest, max); k >= 1; k--) { acc.push(k); rec(rest - k, k, acc); acc.pop(); } })(n, n, []);
 return out;
};
H.ptex = function (p) { /* partition as compact TeX, e.g. 3,1^2 */
 var out = [], i = 0;
 while (i < p.length) { var j = i; while (j < p.length && p[j] === p[i]) j++; out.push(p[i] + (j - i > 1 ? '^{' + (j - i) + '}' : '')); i = j; }
 return '(' + out.join(',') + ')';
};
/* Young diagram in an svg group: rows of boxes, top-left origin */
H.young = function (g, p, x0, y0, cell, cls) {
 p.forEach(function (len, r) { for (var c = 0; c < len; c++) s('rect', { x: x0 + c * cell, y: y0 + r * cell, width: cell - 1, height: cell - 1, rx: 2, 'class': (typeof cls === 'function' ? cls(r, c) : (cls || 'ybox')) }, g); });
};
});

/* OPAC-038 reader pictures, part 1: groups, tables, characters, identities, Lean. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s;
var COLS = ['#2f3bff', '#ea580c', '#0f766e', '#a21caf', '#b45309', '#be123c', '#2563eb', '#111216'];
var GREY = '#9ca3af', INK = '#111216', ORANGE = '#ea580c', ACCENT = '#2f3bff';
var uid = 0;

/* ---------- small shared tools ---------- */
function mulberry(seed) { return function () { seed = (seed + 0x6D2B79F5) | 0; var t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
function cyclesOf(p) { var seen = [], out = []; for (var i = 0; i < p.length; i++) if (!seen[i]) { var c = [], j = i; while (!seen[j]) { seen[j] = 1; c.push(j); j = p[j]; } out.push(c); } return out; }
function typeOf(p) { return cyclesOf(p).map(function (c) { return c.length; }).sort(function (a, b) { return b - a; }); }
function mult(p) { var m = {}; p.forEach(function (k) { m[k] = (m[k] || 0) + 1; }); return m; }
function supd(k) { return String(k).split('').map(function (d) { return '⁰¹²³⁴⁵⁶⁷⁸⁹'[+d]; }).join(''); }
function subd(k) { return String(k).split('').map(function (d) { return '₀₁₂₃₄₅₆₇₈₉'[+d]; }).join(''); }
function pplain(p) { var out = [], i = 0; while (i < p.length) { var j = i; while (j < p.length && p[j] === p[i]) j++; out.push(p[i] + (j - i > 1 ? supd(j - i) : '')); i = j; } return '(' + out.join(',') + ')'; }
function tn(v) { return String(v); } /* KaTeX turns - into a real minus */
function un(v) { return v < 0 ? '−' + (-v) : String(v); } /* plain text with a real minus */
function perms(n) { var out = []; (function rec(a, used) { if (a.length === n) { out.push(a.slice()); return; } for (var v = 0; v < n; v++) if (!used[v]) { used[v] = 1; a.push(v); rec(a, used); a.pop(); used[v] = 0; } })([], []); return out; }
function pct(x, d) { return (100 * x).toFixed(d == null ? 1 : d) + '%'; }
/* segmented buttons that do not stop a running film */
function seg2(el, label, options, value, onpick) {
 var box = h('div', { 'class': 'seg', role: 'group', 'aria-label': label });
 options.forEach(function (o) {
  var b = h('button', { type: 'button', 'aria-pressed': String(o[0] === value) }, o[1]);
  b.onclick = function () { Array.prototype.forEach.call(box.children, function (c) { c.setAttribute('aria-pressed', 'false'); }); b.setAttribute('aria-pressed', 'true'); onpick(o[0]); };
  box.appendChild(b);
 });
 el.appendChild(box); return box;
}
function btn(bar, label, onclick, pressed) {
 var b = h('button', { type: 'button', 'class': 'btn' }, label);
 if (pressed != null) b.setAttribute('aria-pressed', String(pressed));
 b.onclick = onclick; bar.appendChild(b); return b;
}
function arrowDefs(svg, colours) {
 var defs = s('defs', {}, svg), ids = {};
 colours.forEach(function (c) { var id = 'v1arr' + (++uid); var m = s('marker', { id: id, viewBox: '0 0 10 10', refX: '8.5', refY: '5', markerWidth: '6', markerHeight: '6', orient: 'auto' }, defs); s('path', { d: 'M0 0L10 5L0 10z', fill: c }, m); ids[c] = id; });
 return ids;
}
function tapable(g, label, fn) {
 g.setAttribute('tabindex', '0'); g.setAttribute('role', 'button'); g.setAttribute('aria-label', label); g.style.cursor = 'pointer';
 g.addEventListener('click', fn);
 g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); fn(); } });
}
function para(el, html) { var p = h('p', { 'class': 'vcap' }, html); el.appendChild(p); return p; }
function setHtml(node, html) { node.innerHTML = html; H.math(node); }

/* ---------- film-intro: the author's own silent film ---------- */
var TRANSCRIPT = /*@TRANSCRIPT@*/"OPAC-038 in motion\nCounting negative entries\nA visual introduction to Theorem A\nSimon Watts  ·  15 December 2026\nSilent film. Text and descriptions of the mathematical diagrams.\n\n00:00  In motion\nCan any row beat sign? Counting negative entries. Simon Watts.\n\n00:05  Shuffles\nThree objects, six shuffles. Stay put (1 way), swap two (3 ways), or cycle all three (2 ways). Each kind of shuffle gets one column in a table.\n\n00:14  Counting\nThe character table for three objects. Read the columns in order, stay put, swap two, cycle all three. The trivial row reads 1, 1, 1. The standard row reads 2, 0, −1. The sign row reads 1, −1, 1. Count each entry below zero once. The sign row ties for first with one negative.\n\n00:23  The question\nSamuel F. Hopkins asked whether the sign row always wins or ties after some size. The size is the number of objects.\n\n00:30  The benchmark\nThe sign row has a ceiling. An odd number of swaps gives −1. An even number gives +1. Odd shuffle types never outnumber even ones. At most 50% of the sign row is negative.\n\n00:38  The construction\nA rival row, built in blocks. Each way to split the total into parts labels a row. Picture three rows of 7 squares, two rows of 4 and one last square. This is an example shape only. The proof uses much larger sizes.\n\n00:47  Inside the proof\nWhat makes an entry negative? Start by counting fixed points, the objects that stay put. Swapping two objects out of five leaves three in place. For almost all columns, the test is whether the fixed point count is less than B divided by A. A and B come from the row and the shuffle type. This inequality forces the entry below zero.\n\n00:59  The comparison\nFor every sufficiently large size, the sign row is less than 50% negative, and the block row is at least 55.9% negative. A lead of more than 5.9 percentage points.\n\n01:07  The disproof\nThe sign row loses. Once the number of objects is large enough, a block row beats sign at every size. Its share of negative entries approaches 55.993458…%. Theorem A, Lean 4, Simon Watts.\n\nMathematical note\nA column corresponds to a conjugacy class of permutations. Each class counts once. In the proof, Dχ = f₁A − B, where D and A are positive for the selected columns and f₁ is the fixed point count. See Theorem A on page 1 and equation (2) on page 3 of A disproof of OPAC-038 by blocks of equal parts. For almost all columns, B/A divided by √n approaches 16/25. The limiting fraction of negatives is θ = 1 − exp(−16π/(25√6)) = 0.559934584… . That limit exceeds 0.559, so 55.9% is an eventual lower bound. For n ≥ 3, the sign row is strictly below half. Every odd n is itself a partition into distinct odd parts, and each even n ≥ 4 admits the parts n − 1 and 1. This makes q(n) positive in the sign count (p(n) − q(n))/2. The displayed bars mark the two bounds. Theorem A holds independently of Proposition 2. The proposed improvement to 1 − 1/e for the lower limits of the maxima depends on the full range of Proposition 2.\n\nProvenance\nSimon Watts directed and verified the research. He used OpenAI’s ChatGPT to generate the construction, arguments, Lean source, manuscript and this visual explanation.\nFilm, poster and transcript © 2026 Simon Watts. Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). https://creativecommons.org/licenses/by/4.0/";
VIZ['film-intro'] = function (el) {
 var base = '../research/opac/opac-038/project/explainer/';
 var v = h('video', { controls: '', preload: 'none', playsinline: '', poster: base + 'poster.jpg', src: base + 'explainer.mp4', 'aria-label': 'OPAC-038 in motion, a silent film by Simon Watts' });
 el.appendChild(v);
 H.cap(el, 'Silent film by Simon Watts (CC BY 4.0), 76 seconds. There is no sound: the film speaks in words and pictures. Jump to a chapter below, or read the transcript.');
 var lines = TRANSCRIPT.split('\n'), chapters = [], re = /^(\d\d):(\d\d)\s+(.+)$/;
 lines.forEach(function (l) { var m = l.match(re); if (m) chapters.push([+m[1] * 60 + +m[2], m[3], m[1].replace(/^0/, '') + ':' + m[2]]); });
 var bar = h('div', { 'class': 'vbar', role: 'group', 'aria-label': 'Chapters of the film' }); el.appendChild(bar);
 var cbtn = chapters.map(function (c) {
  return btn(bar, '<span style="opacity:.65;font-variant-numeric:tabular-nums">' + c[2] + '</span> ' + c[1], function () { seek(c[0]); }, false);
 });
 cbtn.forEach(function (b) { b.style.padding = '0 10px'; b.style.fontSize = '13px'; });
 function mark(t) { var k = -1; chapters.forEach(function (c, i) { if (c[0] <= t + 0.3) k = i; }); cbtn.forEach(function (b, i) { b.setAttribute('aria-pressed', String(i === k)); }); }
 function seek(t) {
  H.token();
  var go = function () { try { v.currentTime = t; } catch (e) { /* not ready */ } };
  if (v.readyState >= 1) go(); else { v.preload = 'metadata'; v.addEventListener('loadedmetadata', go, { once: true }); }
  var p; try { p = v.play(); } catch (e) { p = null; }
  if (p && p.catch) p.catch(function () {});
  mark(t);
 }
 v.addEventListener('timeupdate', function () { mark(v.currentTime); });
 var det = h('details', {}, '<summary style="cursor:pointer;min-height:44px;display:flex;align-items:center;font-weight:600">Transcript: the film’s text and what its diagrams show</summary>');
 var body = h('div', { style: 'font-size:14px;line-height:1.5;display:flex;flex-direction:column;gap:6px' });
 lines.forEach(function (l, i) {
  if (!l.trim()) return;
  var m = l.match(re);
  if (m) {
   var row = h('p', { style: 'margin:8px 0 0;font-weight:600;display:flex;align-items:center;gap:8px' });
   var t = +m[1] * 60 + +m[2];
   var b = h('button', { type: 'button', 'class': 'btn', style: 'padding:0 10px;font-size:13px', 'aria-label': 'Play from ' + m[1] + ':' + m[2] }, m[1] + ':' + m[2]);
   b.onclick = function () { seek(t); v.scrollIntoView && v.scrollIntoView({ block: 'nearest' }); };
   row.appendChild(b); row.appendChild(h('span', {}, m[3])); body.appendChild(row);
  } else if (i < 3 || l === 'Mathematical note' || l === 'Provenance') body.appendChild(h('p', { style: 'margin:6px 0 0;font-weight:700' }, l));
  else body.appendChild(h('p', { style: 'margin:0' }, l));
 });
 det.appendChild(body); el.appendChild(det);
};

/* ---------- shuffles: every shuffle of 3 or 4 cards, sorted into kinds ---------- */
VIZ.shuffles = function (el) {
 var holder = h('div'), info;
 H.seg(el, 'How many cards', [[3, '3 cards'], [4, '4 cards']], 3, function (v) { build(v); });
 el.appendChild(holder);
 info = H.cap(el, 'Tap any little row of cards to see that shuffle written as cycles.');
 var NAMES = { '1,1,1': 'stay put', '2,1': 'swap two', '3': 'cycle all 3', '1,1,1,1': 'stay put', '2,1,1': 'swap two', '2,2': 'two swaps', '3,1': 'cycle three', '4': 'cycle all 4' };
 function describe(a, n) {
  var sig = []; a.forEach(function (card, place) { sig[card] = place; }); /* card goes to place */
  var cyc = cyclesOf(sig).filter(function (c) { return c.length > 1; });
  var cn = cyc.length ? cyc.map(function (c) { return '(' + c.map(function (x) { return x + 1; }).join('\\,') + ')'; }).join('') : '\\text{nothing moves}';
  var t = typeOf(sig);
  setHtml(info, 'Cards in the order <b>' + a.map(function (x) { return x + 1; }).join(' ') + '</b>. Follow each card to its new place: $' + cn + '$. Its kind (cycle type) is $' + H.ptex(t) + '$: ' + NAMES[t.join(',')] + '.');
 }
 function build(n) {
  H.clear(holder);
  var P = perms(n), kinds = [], byKey = {};
  P.forEach(function (a, i) { var t = typeOf(a), k = t.join(','); if (!(k in byKey)) { byKey[k] = kinds.length; kinds.push({ type: t, key: k, items: [] }); } kinds[byKey[k]].items.push(i); });
  kinds.sort(function (x, y) { return y.type.length - x.type.length || x.type[0] - y.type[0]; });
  var kindOf = [], rank = [];
  kinds.forEach(function (kd, k) { kd.items.forEach(function (i, j) { kindOf[i] = k; rank[i] = j; }); });
  var K = kinds.length, colW = 340 / K, tw = n * 13 - 1, per = 6, gridH = Math.ceil(P.length / per) * 22;
  var hy = gridH + 24, cy0 = hy + 42, maxc = Math.max.apply(null, kinds.map(function (k) { return k.items.length; }));
  var HH = cy0 + maxc * 22 + 6, t0 = 5, dur = t0 + 3 * K + 6;
  var caps = [[0, 'Here are all <b>' + P.length + '</b> shuffles of ' + n + ' cards. Each little row shows the order the cards end up in.'],
   [2.5, 'Now sort them by <b>kind</b>: what the shuffle does, ignoring which particular cards it moves.']];
  kinds.forEach(function (kd, k) { caps.push([t0 + 3 * k, 'Kind $' + H.ptex(kd.type) + '$, ' + NAMES[kd.key] + ': <b>' + kd.items.length + '</b> shuffle' + (kd.items.length > 1 ? 's' : '') + '. The numbers in $' + H.ptex(kd.type) + '$ are the lengths of the cycles.']); });
  caps.push([t0 + 3 * K, '<b>' + P.length + ' shuffles, ' + K + ' kinds.</b> The kinds are exactly the ways to split ' + n + ' into parts: ' + kinds.map(function (k) { return '$' + H.ptex(k.type) + '$'; }).join(', ') + '. Each kind becomes one column of the character table.']);
  H.film(holder, { w: 340, h: HH, dur: dur, label: 'All ' + P.length + ' shuffles of ' + n + ' cards sorting themselves into ' + K + ' kinds', caps: caps,
   intro: 'Press play to sort all ' + P.length + ' shuffles of ' + n + ' cards into kinds.',
   setup: function (svg) {
    var st = { tiles: [], heads: [], cls: [] };
    kinds.forEach(function (kd, k) {
     var g = s('g', { opacity: 0 }, svg), cx = colW * (k + 0.5);
     H.text(g, cx, hy, pplain(kd.type), 'lab').style.fill = INK;
     H.text(g, cx, hy + 14, NAMES[kd.key], 'lab small');
     H.text(g, cx, hy + 28, kd.items.length + (kd.items.length > 1 ? ' shuffles' : ' shuffle'), 'lab small acc');
     st.heads.push(g);
    });
    P.forEach(function (a, i) {
     var g = s('g', {}, svg), rects = [];
     a.forEach(function (card, j) { rects.push(s('rect', { x: j * 13, y: 0, width: 12, height: 18, rx: 2, 'class': 'ybox' }, g)); var tt = H.text(g, j * 13 + 6, 13, String(card + 1), 'lab small'); tt.style.fill = INK; });
     tapable(g, 'Shuffle giving order ' + a.map(function (x) { return x + 1; }).join(' '), function () { describe(a, n); });
     st.tiles.push({ g: g, rects: rects, gx: 8 + (i % per) * 54, gy: 6 + Math.floor(i / per) * 22, tx: colW * (kindOf[i] + 0.5) - tw / 2, ty: cy0 + rank[i] * 22, k: kindOf[i] });
    });
    return st;
   },
   draw: function (st, t) {
    st.heads.forEach(function (g, k) { g.setAttribute('opacity', H.phase(t, t0 + 3 * k, t0 + 3 * k + 0.6).toFixed(2)); });
    st.tiles.forEach(function (tl, i) {
     var a = H.phase(t, t0 + 3 * tl.k, t0 + 3 * tl.k + 1.6), x = tl.gx + (tl.tx - tl.gx) * a, y = tl.gy + (tl.ty - tl.gy) * a;
     tl.g.setAttribute('transform', 'translate(' + x.toFixed(1) + ',' + y.toFixed(1) + ')');
     var c = (t >= t0 + 3 * tl.k && t < t0 + 3 * tl.k + 3) ? 'ybox hot' : 'ybox';
     if (st.cls[i] !== c) { st.cls[i] = c; tl.rects.forEach(function (r) { r.setAttribute('class', c); }); }
    });
   } });
  setHtml(info, 'Tap any little row of cards to see that shuffle written as cycles.');
 }
 build(3);
};

/* ---------- cycletype: build a shuffle with arrows and read off its cycle type ---------- */
VIZ.cycletype = function (el) {
 var n = 6, p, pick = null, seed = 0;
 function ident() { p = []; for (var i = 0; i < n; i++) p.push(i); }
 ident();
 H.seg(el, 'Number of objects', [3, 4, 5, 6, 7, 8], n, function (v) { n = v; ident(); pick = null; draw(); });
 var svg = H.svgBox(el, 340, 250, 'A shuffle drawn as arrows between numbered objects');
 var mk = arrowDefs(svg, COLS.concat([GREY]));
 var gE = s('g', {}, svg), gN = s('g', {}, svg);
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 btn(bar, 'Random shuffle', function () {
  var r = mulberry(1234 + seed++), a = p.map(function (x, i) { return i; });
  for (var i = n - 1; i > 0; i--) { var j = Math.floor(r() * (i + 1)), t = a[i]; a[i] = a[j]; a[j] = t; }
  p = a; pick = null; draw(true);
 });
 btn(bar, 'Everyone stays put', function () { ident(); pick = null; draw(); });
 var out = para(el, ''), c = H.cap(el, '');
 function P(i) { var a = -Math.PI / 2 + 2 * Math.PI * i / n; return { x: 170 + 92 * Math.cos(a), y: 124 + 92 * Math.sin(a), ux: Math.cos(a), uy: Math.sin(a) }; }
 function tapNode(i) {
  if (pick === null) pick = i;
  else { var k = p.indexOf(i); p[k] = p[pick]; p[pick] = i; pick = null; }
  draw();
 }
 function draw(random) {
  H.clear(gE); H.clear(gN);
  var cyc = cyclesOf(p), colOf = [], ci = 0;
  cyc.forEach(function (cy) { var col = cy.length === 1 ? GREY : COLS[ci++ % COLS.length]; cy.forEach(function (i) { colOf[i] = col; }); });
  for (var i = 0; i < n; i++) {
   var a = P(i), j = p[i], col = colOf[i];
   if (j === i) { s('circle', { cx: a.x + a.ux * 27, cy: a.y + a.uy * 27, r: 10, fill: 'none', stroke: col, 'stroke-width': 2 }, gE); continue; }
   var b = P(j), dx = b.x - a.x, dy = b.y - a.y, L = Math.hypot(dx, dy), nx = -dy / L, ny = dx / L;
   var bend = L * 0.2, hx = (a.x + b.x) / 2, hy = (a.y + b.y) / 2;
   if (p[j] !== i && nx * (170 - hx) + ny * (124 - hy) < 0) { nx = -nx; ny = -ny; } /* bow towards the middle unless it is a swap */
   var mx = hx + nx * bend, my = hy + ny * bend;
   var sa = Math.hypot(mx - a.x, my - a.y), sb = Math.hypot(mx - b.x, my - b.y);
   var x1 = a.x + (mx - a.x) / sa * 18, y1 = a.y + (my - a.y) / sa * 18, x2 = b.x + (mx - b.x) / sb * 19, y2 = b.y + (my - b.y) / sb * 19;
   s('path', { d: 'M' + x1.toFixed(1) + ' ' + y1.toFixed(1) + 'Q' + mx.toFixed(1) + ' ' + my.toFixed(1) + ' ' + x2.toFixed(1) + ' ' + y2.toFixed(1), fill: 'none', stroke: col, 'stroke-width': 2.2, 'marker-end': 'url(#' + mk[col] + ')' }, gE);
  }
  for (var k = 0; k < n; k++) (function (k) {
   var a = P(k), g = s('g', { 'class': 'node' + (pick === k ? ' on' : '') }, gN);
   s('circle', { cx: a.x, cy: a.y, r: 23, style: 'fill:transparent;stroke:none' }, g);
   s('circle', { cx: a.x, cy: a.y, r: 16, style: pick === k ? '' : 'stroke:' + colOf[k] }, g);
   H.text(g, a.x, a.y + 5, String(k + 1));
   tapable(g, 'Object ' + (k + 1) + (pick === null ? '' : ': send object ' + (pick + 1) + ' here'), function () { tapNode(k); });
  })(k);
  var type = typeOf(p), m = mult(type), nc = cyc.length, odd = (n - nc) % 2 === 1;
  var cn = cyc.map(function (cy) { return '(' + cy.map(function (x) { return x + 1; }).join('\\,') + ')'; }).join('');
  var fk = Object.keys(m).map(Number).sort(function (x, y) { return x - y; }).map(function (k) { return 'f_{' + k + '}=' + m[k]; }).join(',\\ ');
  setHtml(out, 'Cycles: $' + cn + '$<br>Cycle type: $\\mu=' + H.ptex(type) + '\\vdash ' + n + '$, with $\\ell(\\mu)=' + nc + '$ cycles<br>' +
   'Fixed points (objects that stay put): $f_1=' + (m[1] || 0) + '$<br>Multiplicities: $' + fk + '$ (other $f_k$ are $0$)<br>' +
   'Sign: $(-1)^{n-\\#\\text{cycles}}=(-1)^{' + n + '-' + nc + '}=' + (odd ? '-1' : '+1') + '$, so this shuffle is <b>' + (odd ? 'odd' : 'even') + '</b>.');
  setHtml(c, pick !== null ? 'Now tap the place where object <b>' + (pick + 1) + '</b> should go (tap it again to keep it in place).' :
   (random ? 'A random sample shuffle (seeded, so the same sequence every time). ' : '') + 'Tap an object, then tap where it moves to. Each arrow shows where an object goes; each colour is one cycle; grey loops are objects that stay put.');
 }
 draw();
};

/* ---------- ctable: the real character table as coloured squares ---------- */
VIZ.ctable = function (el) {
 var n = 5, sel = null, sorted = false, order = [];
 H.seg(el, 'Number of objects n', [3, 4, 5, 6, 7, 8, 9, 10], n, function (v) { n = v; sel = null; draw(); });
 var holder = h('div'); el.appendChild(holder);
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var sortB = btn(bar, 'Sort rows by negatives', function () { sorted = !sorted; sortB.setAttribute('aria-pressed', String(sorted)); draw(); }, false);
 btn(bar, '↑ Row', function () { step(-1); });
 btn(bar, 'Row ↓', function () { step(1); });
 btn(bar, 'Sign row', function () { sel = H.D.tables[n].parts.length - 1; draw(); });
 var info = para(el, '');
 function step(d) { var m = order.length, k = sel === null ? (d > 0 ? -1 : m) : order.indexOf(sel); k = Math.max(0, Math.min(m - 1, k + d)); sel = order[k]; draw(); }
 function draw() {
  H.clear(holder);
  var T = H.D.tables[n], Pp = T.parts, m = Pp.length, signR = m - 1;
  var neg = T.signs.map(function (r) { return (r.match(/-/g) || []).length; }), zer = T.signs.map(function (r) { return (r.match(/0/g) || []).length; });
  order = Pp.map(function (x, i) { return i; });
  if (sorted) order.sort(function (a, b) { return neg[b] - neg[a] || a - b; });
  var labels = n <= 7, nums = n <= 6, labW = labels ? 64 : 40, topH = labels ? 54 : 18;
  var cell = Math.min(26, (340 - labW - 4) / m), HH = topH + cell * m + 6;
  var svg = H.svgBox(holder, 340, HH, 'Character table of S' + n + ' as coloured squares: orange negative, grey zero, blue positive');
  if (labels) Pp.forEach(function (mu, c) { var x = labW + c * cell + cell / 2 + 3, y = topH - 5; var t = H.text(svg, x, y, pplain(mu), 'lab small', 'start'); t.setAttribute('transform', 'rotate(-60 ' + x + ' ' + y + ')'); });
  else H.text(svg, labW, 12, 'columns: the ' + m + ' kinds of shuffle', 'lab small', 'start');
  order.forEach(function (r, k) {
   var y = topH + k * cell, isS = r === signR;
   var g = s('g', {}, svg);
   if (labels) { var lt = H.text(g, labW - 4, y + cell / 2 + 4, isS ? 'sign ' + pplain(Pp[r]) : pplain(Pp[r]), isS ? 'lab small alt' : 'lab small', 'end'); }
   else if (isS) H.text(g, labW - 4, y + cell / 2 + 4, 'sign ▸', 'lab small alt', 'end');
   for (var c = 0; c < m; c++) {
    var ch = T.signs[r][c], cls = ch === '-' ? 'neg' : ch === '+' ? 'pos' : 'nil';
    s('rect', { x: labW + c * cell + 0.5, y: y + 0.5, width: cell - 1, height: cell - 1, rx: cell > 10 ? 2 : 1, 'class': cls }, g);
    if (nums && T.vals) { var tt = H.text(g, labW + c * cell + cell / 2, y + cell / 2 + 4, un(T.vals[r][c]), 'lab small'); tt.style.fill = ch === '-' ? '#fff' : INK; }
   }
   s('rect', { x: 0, y: y, width: 340, height: cell, style: 'fill:transparent;cursor:pointer' }, g);
   g.addEventListener('click', function () { sel = r; draw(); });
  });
  if (sel !== null && sel < m) { var k = order.indexOf(sel); s('rect', { x: labW - 1, y: topH + k * cell - 1, width: cell * m + 2, height: cell + 2, fill: 'none', stroke: INK, 'stroke-width': 2, rx: 2 }, svg); }
  var best = 0; neg.forEach(function (v, i) { if (i !== signR && v > best) best = v; });
  if (sel === null || sel >= m) {
   setHtml(info, 'The full character table of $S_{' + n + '}$: ' + m + ' rows (characters $\\chi^\\lambda$) and ' + m + ' columns (kinds of shuffle $\\mu$). <span style="color:' + ORANGE + '">Orange</span> = negative, grey = zero, blue = positive. The sign row has <b>' + neg[signR] + '</b> negatives; the best other row has ' + best + '. Tap a row.');
  } else {
   var r = sel, rk = order.indexOf(r) + 1, pos = m - neg[r] - zer[r];
   var rankAll = 1 + neg.filter(function (v) { return v > neg[r]; }).length;
   setHtml(info, 'Row $\\chi^{' + H.ptex(Pp[r]) + '}$' + (r === signR ? ' (<b>the sign row</b>)' : r === 0 ? ' (the trivial row)' : '') + ': <b>' + neg[r] + '</b> negative, ' + zer[r] + ' zero, ' + pos + ' positive, out of ' + m + ' columns (' + pct(neg[r] / m) + ' negative). ' +
    (rankAll === 1 ? 'No row has more negatives.' : rankAll + (rankAll === 2 ? 'nd' : rankAll === 3 ? 'rd' : 'th') + ' place for negatives.') + (r !== signR ? ' The sign row has ' + neg[signR] + '.' : '') +
    (T.vals ? '<br>Values: ' + T.vals[r].map(un).join(', ') : ''));
  }
 }
 draw();
};

/* ---------- race: sign row versus the best other row, n = 1..29 ---------- */
VIZ.race = function (el) {
 var R = H.D.race, n = 28, w = 340, hh = 220, xr = [0.5, 29.5], yr = [0, 0.6];
 var svg = H.svgBox(el, w, hh, 'Share of negative entries: sign row versus best other row, n from 1 to 29'), F = H.frame(svg, w, hh - 14, xr, yr, 30);
 H.axes(svg, F, xr, yr, [[1, '1'], [5, '5'], [10, '10'], [15, '15'], [20, '20'], [25, '25'], [29, '29']], [[0, '0%'], [0.2, '20%'], [0.4, '40%'], [0.5, '50%']], 'n objects', 'share negative');
 H.line(svg, F.X(xr[0]), F.Y(0.5), F.X(xr[1]), F.Y(0.5), 'band');
 var dS = '', dO = '';
 R.forEach(function (r) { dS += (dS ? 'L' : 'M') + F.X(r[0]).toFixed(1) + ' ' + F.Y(r[2] / r[1]).toFixed(1); if (r[3] != null) dO += (dO ? 'L' : 'M') + F.X(r[0]).toFixed(1) + ' ' + F.Y(r[3] / r[1]).toFixed(1); });
 s('path', { d: dO, 'class': 'curve low' }, svg); s('path', { d: dS, 'class': 'curve' }, svg);
 R.forEach(function (r) { s('circle', { cx: F.X(r[0]), cy: F.Y(r[2] / r[1]), r: 2.6, 'class': 'dot' }, svg); if (r[3] != null) s('circle', { cx: F.X(r[0]), cy: F.Y(r[3] / r[1]), r: 2.6, 'class': 'dot alt' }, svg); });
 var guide = H.line(svg, 0, F.Y(0), 0, F.Y(0.6), 'axis faint');
 var hs = s('circle', { r: 5.5, 'class': 'dot' }, svg), ho = s('circle', { r: 5.5, 'class': 'dot alt' }, svg);
 s('rect', { x: F.X(xr[0]), y: F.Y(yr[1]), width: F.X(xr[1]) - F.X(xr[0]), height: F.Y(yr[0]) - F.Y(yr[1]), style: 'fill:transparent;cursor:crosshair' }, svg);
 function fromEvent(e) { var b = svg.getBoundingClientRect(); if (!b.width) return; var x = (e.clientX - b.left) / b.width * w; var v = Math.round(xr[0] + (x - F.X(xr[0])) / (F.X(xr[1]) - F.X(xr[0])) * (xr[1] - xr[0])); v = Math.max(1, Math.min(29, v)); if (v !== n) { n = v; sl.value = n; sl.show(); draw(); } }
 svg.addEventListener('mousemove', fromEvent); svg.addEventListener('click', fromEvent);
 var lg = h('p', { 'class': 'legend' }, '<span class="sw"></span>sign row <span class="sw" style="border-color:' + ORANGE + '"></span>best other row <span class="sw ghost"></span>half'); el.appendChild(lg);
 var sl = H.slider(el, 'Number of objects $n=$ <b class="v"></b>', 1, 29, 1, n, function (v) { n = Math.round(v); draw(); });
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = H.playButton('Race through n = 1 to 29'); bar.appendChild(play);
 play.onclick = async function () { var t = H.token(); for (var v = 1; v <= 29; v++) { if (!H.alive(t, el)) return; n = v; sl.value = v; sl.show(); draw(); await H.sleep(v < 9 ? 650 : 320); } };
 var info = para(el, '');
 H.math(H.cap(el, 'Computed for this page from the full character tables. The sign row wins or ties at every size up to 29 (ties at $n=3,4,5,7$, alone in first place from $n=8$). Theorem A is about $n$ far beyond any computer: the paper’s rival row only wins once $n$ is astronomically large.'));
 function draw() {
  var r = R[n - 1], x = F.X(n);
  guide.setAttribute('x1', x); guide.setAttribute('x2', x);
  hs.setAttribute('cx', x); hs.setAttribute('cy', F.Y(r[2] / r[1]));
  if (r[3] != null) { ho.setAttribute('cx', x); ho.setAttribute('cy', F.Y(r[3] / r[1])); ho.style.display = ''; } else ho.style.display = 'none';
  var txt = '$n=' + n + '$: the table has $p(' + n + ')=' + r[1] + '$ columns. Sign row: <b>' + r[2] + '</b> negatives (' + pct(r[2] / r[1]) + ').';
  if (r[3] == null) txt += ' With one object there is only one row, which is both trivial and sign.';
  else {
   txt += ' Best other row $\\chi^{' + H.ptex(r[4]) + '}$: <b>' + r[3] + '</b> (' + pct(r[3] / r[1]) + '). ';
   txt += r[2] > r[3] ? 'Sign leads by ' + (r[2] - r[3]) + '.' : 'A tie.';
  }
  setHtml(info, txt);
 }
 draw();
};

/* ---------- signrow: the sign row is negative exactly on odd kinds ---------- */
VIZ.signrow = function (el) {
 var n = 7, pq = H.D.pq, reveal = Infinity;
 var holder = h('div'); el.appendChild(holder);
 var sl = H.slider(el, 'Number of objects $n=$ <b class="v"></b>', 1, 60, 1, n, function (v) { n = Math.round(v); reveal = Infinity; draw(); });
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = H.playButton('Colour the kinds one by one'); bar.appendChild(play);
 var info = para(el, ''), stats = para(el, '');
 var svg2 = H.svgBox(el, 340, 130, 'Share of negative entries in the sign row for n from 1 to 60'), xr = [1, 60], yr = [0, 0.55], F = H.frame(svg2, 340, 116, xr, yr, 26);
 H.axes(svg2, F, xr, yr, [[1, '1'], [20, '20'], [40, '40'], [60, '60']], [[0, '0'], [0.5, '½']], 'n', 'sign row share negative');
 H.line(svg2, F.X(1), F.Y(0.5), F.X(60), F.Y(0.5), 'band');
 s('path', { d: pq.map(function (r, i) { return (i ? 'L' : 'M') + F.X(r[0]).toFixed(1) + ' ' + F.Y(r[3] / r[1]).toFixed(1); }).join(''), 'class': 'curve' }, svg2);
 var cur = s('circle', { r: 5, 'class': 'dot alt' }, svg2);
 play.onclick = async function () {
  var t = H.token(); if (n > 12) { n = 8; sl.value = 8; sl.show(); }
  var m = H.partitions(n).length;
  for (var k = 0; k <= m; k++) { if (!H.alive(t, el)) return; reveal = k; draw(); await H.sleep(m > 40 ? 120 : 380); }
  reveal = Infinity;
 };
 function draw() {
  H.clear(holder);
  var r = pq[n - 1], p = r[1], q = r[2], sc = r[3];
  if (n <= 12) {
   var parts = H.partitions(n), per = 12, cs = 27, rows = Math.ceil(parts.length / per);
   var svg = H.svgBox(holder, 340, rows * cs + 24, 'The ' + parts.length + ' kinds of shuffle of ' + n + ' objects, coloured by the sign row'), oddN = 0, shown = 0;
   H.text(svg, 6, 13, 'each square is one kind (column); orange = odd, sign gives −1', 'lab small', 'start');
   parts.forEach(function (mu, i) {
    var odd = (n - mu.length) % 2 === 1, x = 6 + (i % per) * cs, y = 20 + Math.floor(i / per) * cs, on = i < reveal;
    if (on) { shown++; if (odd) oddN++; }
    var g = s('g', {}, svg);
    s('rect', { x: x, y: y, width: cs - 3, height: cs - 3, rx: 4, 'class': on ? (odd ? 'neg' : 'pos') : 'nil' }, g);
    var tt = H.text(g, x + (cs - 3) / 2, y + cs / 2 + 2, String(mu.length), 'lab small'); tt.style.fill = on && odd ? '#fff' : INK;
    tapable(g, 'Kind ' + pplain(mu), function () {
     setHtml(info, 'Kind $\\mu=' + H.ptex(mu) + '$ has $\\ell(\\mu)=' + mu.length + '$ cycles. $n-\\ell(\\mu)=' + n + '-' + mu.length + '=' + (n - mu.length) + '$ is ' + (odd ? '<b>odd</b>, so the sign row gives $-1$.' : '<b>even</b>, so the sign row gives $+1$.'));
    });
   });
   setHtml(info, reveal < Infinity ? 'Coloured so far: ' + shown + ' kinds, <b>' + oddN + '</b> odd.' : 'The number in each square is $\\ell(\\mu)$, the number of cycles. A kind is odd when $n-\\ell(\\mu)$ is odd. Tap a square.');
   var check = parts.filter(function (mu) { return (n - mu.length) % 2 === 1; }).length;
   stats.dataset.check = check === sc ? 'ok' : 'bad';
  } else { H.cap(holder, 'For $n=' + n + '$ there are too many kinds to draw, so here are just the counts.'); H.math(holder); setHtml(info, ''); }
  var bs = H.svgBox(holder, 340, 40, 'Bar: share of odd kinds'), share = sc / p, bw = 320;
  s('rect', { x: 10, y: 8, width: bw, height: 18, rx: 4, 'class': 'pos' }, bs);
  s('rect', { x: 10, y: 8, width: bw * share, height: 18, rx: 4, 'class': 'neg' }, bs);
  H.line(bs, 10 + bw / 2, 3, 10 + bw / 2, 31, 'band'); H.text(bs, 10 + bw / 2, 39, 'half', 'lab small');
  setHtml(stats, '$p(' + n + ')=' + p + '$ kinds in all; $q(' + n + ')=' + q + '$ is the number of ways to split $' + n + '$ into distinct odd parts. Sign negatives: $\\tfrac{p(n)-q(n)}{2}=\\tfrac{' + p + '-' + q + '}{2}=' + sc + '$, a share of <b>' + pct(share, 3) + '</b>' +
   (n <= 12 ? ' (counted directly above: ' + parts.filter(function (mu) { return (n - mu.length) % 2 === 1; }).length + ')' : '') + '. ' + (n >= 3 ? 'Just under half, because $q(n)\\gt 0$.' : n === 2 ? 'Exactly half.' : 'With one object nothing is odd.'));
  cur.setAttribute('cx', F.X(n)); cur.setAttribute('cy', F.Y(share));
 }
 draw();
};

/* ---------- genfun: the product identity, expanded live ---------- */
VIZ.genfun = function (el) {
 var N = 16, K = 16;
 H.math(para(el, '$$\\prod_{k\\ \\mathrm{odd}}\\frac{1}{1-x^k}\\;\\prod_{k\\ \\mathrm{even}}\\frac{1}{1+x^k}\\;=\\;\\prod_{k\\ \\mathrm{odd}}(1+x^k)$$'));
 var svg = H.svgBox(el, 340, 190, 'Coefficients of both sides of the product identity'), plot = s('g', {}, svg);
 var lg = h('p', { 'class': 'legend' }, '<span class="sw"></span>left side <span class="sw" style="border-color:' + ORANGE + '"></span>right side <span class="sw ghost"></span>not final yet'); el.appendChild(lg);
 var slN = H.slider(el, 'Expand up to $x^N$, $N=$ <b class="v"></b>', 4, 30, 1, N, function (v) { v = Math.round(v); N = v; K = v; slK.max = String(v); slK.value = K; slK.show(); draw(); });
 var slK = H.slider(el, 'Factors multiplied so far, $k\\le$ <b class="v"></b>', 0, N, 1, K, function (v) { K = Math.round(v); draw(); });
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = H.playButton('Multiply in one factor at a time'); bar.appendChild(play);
 play.onclick = async function () { var t = H.token(); for (var k = 0; k <= N; k++) { if (!H.alive(t, el)) return; K = k; slK.value = k; slK.show(); draw(); await H.sleep(700); } };
 var info = para(el, ''), box = h('div', { 'class': 'vscroll' }); el.appendChild(box);
 function series() {
  var L = [], R = [], i, k; for (i = 0; i <= N; i++) { L.push(i ? 0 : 1); R.push(i ? 0 : 1); }
  for (k = 1; k <= K; k++) {
   if (k % 2) { for (i = k; i <= N; i++) L[i] += L[i - k]; for (i = N; i >= k; i--) R[i] += R[i - k]; } /* 1/(1-x^k) and (1+x^k) */
   else for (i = k; i <= N; i++) L[i] -= L[i - k]; /* 1/(1+x^k) */
  }
  return [L, R];
 }
 function draw() {
  var LR = series(), L = LR[0], R = LR[1], q = H.D.pq;
  var top = Math.max(4, Math.max.apply(null, L.concat(R)));
  H.clear(plot);
  var F = H.frame(svg, 340, 176, [-0.7, N + 0.7], [0, top * 1.08], 26);
  H.axes(plot, F, [-0.7, N + 0.7], [0, top * 1.08], [[0, '0'], [Math.round(N / 2), String(Math.round(N / 2))], [N, String(N)]], [[0, '0'], [top, String(top)]], 'power of x', 'coefficient');
  var bw = Math.max(1.5, (F.X(1) - F.X(0)) * 0.38);
  for (var i = 0; i <= N; i++) {
   var fin = i <= K;
   s('rect', { x: F.X(i) - bw, y: F.Y(Math.max(0, L[i])), width: bw, height: Math.max(0, F.Y(0) - F.Y(Math.max(0, L[i]))), 'class': fin ? 'bar' : 'bar faint' }, plot);
   s('rect', { x: F.X(i), y: F.Y(Math.max(0, R[i])), width: bw, height: Math.max(0, F.Y(0) - F.Y(Math.max(0, R[i]))), 'class': fin ? 'bar alt' : 'bar faint' }, plot);
  }
  if (K < N) s('rect', { x: F.X(K + 0.5), y: F.Y(top * 1.08), width: F.X(N + 0.7) - F.X(K + 0.5), height: F.Y(0) - F.Y(top * 1.08), 'class': 'area', style: 'opacity:.07' }, plot);
  var agree = 0; for (i = 0; i <= K; i++) if (L[i] === R[i] && (i === 0 || R[i] === q[i - 1][2])) agree++;
  setHtml(info, K === 0 ? 'No factors yet: both sides are just $1$.' : 'Multiplying in every factor with $k\\le ' + K + '$ fixes the coefficients of $x^0,\\dots,x^{' + K + '}$ for good, because later factors only touch higher powers. Final coefficients that agree on both sides and equal $q(n)$: <b>' + agree + ' of ' + (K + 1) + '</b>. The computer check for this page went to $x^{60}$.');
  var rows = '<table class="tbl"><tr><th>$n$</th><th>left</th><th>right</th><th>$q(n)$</th><th></th></tr>';
  for (i = 0; i <= N; i++) { var qq = i === 0 ? 1 : q[i - 1][2], fin2 = i <= K; rows += '<tr' + (fin2 ? '' : ' style="color:#9ca3af"') + '><td>' + i + '</td><td>' + un(L[i]) + '</td><td>' + un(R[i]) + '</td><td>' + qq + '</td><td>' + (fin2 ? (L[i] === R[i] && R[i] === qq ? '✓' : '✗') : 'not final') + '</td></tr>'; }
  setHtml(box, rows + '</table>');
 }
 draw();
};

/* ---------- young: Young diagram explorer ---------- */
VIZ.young = function (el) {
 var lam = [7, 7, 7, 4, 4, 1];
 var row = h('label', { 'class': 'slider' }, '<span>Type a partition (parts separated by commas)</span>');
 var inp = h('input', { type: 'text', value: lam.join(','), inputmode: 'numeric', 'aria-label': 'Partition parts separated by commas', style: 'min-height:44px;font:16px var(--sans,sans-serif);padding:0 10px;border:1px solid #c9c9c2;border-radius:10px' });
 row.appendChild(inp); el.appendChild(row);
 var pre = h('div', { 'class': 'vbar', role: 'group', 'aria-label': 'Example partitions' }); el.appendChild(pre);
 [[[7, 7, 7, 4, 4, 1], 'Film’s block shape'], [[3, 3, 1], '3,3,1'], [[4, 4, 2, 1], '4,4,2,1'], [[12, 12, 12, 12, 8, 8, 8, 4, 4, 1], 'Bigger blocks'], [[5, 1, 1, 1], 'Hook 5,1,1,1'], [[1, 1, 1, 1, 1, 1], 'Sign row 1⁶']].forEach(function (o) {
  var b = btn(pre, o[1], function () { lam = o[0].slice(); inp.value = lam.join(','); draw(); }); b.style.padding = '0 10px'; b.style.fontSize = '13px';
 });
 var holder = h('div'); el.appendChild(holder);
 var info = para(el, ''), c = H.cap(el, '');
 function parse() {
  var v = inp.value.split(/[^0-9]+/).filter(Boolean).map(Number).filter(function (x) { return x > 0; });
  var sortedV = v.slice().sort(function (a, b) { return b - a; });
  return { lam: sortedV, reordered: sortedV.join(',') !== v.join(',') };
 }
 inp.addEventListener('input', function () { var r = parse(); lam = r.lam; draw(r.reordered); });
 function draw(reordered) {
  H.clear(holder);
  var n = lam.reduce(function (a, b) { return a + b; }, 0), L = lam.length;
  if (!L) { setHtml(info, 'Type some positive whole numbers, for example <b>5,3,1</b>.'); c.innerHTML = ''; return; }
  if (lam[0] > 60 || L > 60) { setHtml(info, 'That is too big to draw here: keep the parts and the number of parts to 60 or less.'); c.innerHTML = ''; return; }
  var blocks = []; lam.forEach(function (x) { if (blocks.length && blocks[blocks.length - 1][0] === x) blocks[blocks.length - 1][1]++; else blocks.push([x, 1]); });
  var paperForm = lam[L - 1] === 1 && (L === 1 || lam[L - 2] > 1) && L >= 2;
  var labelW = paperForm || blocks.length <= 8 ? 92 : 0;
  var cell = Math.max(5, Math.min(26, (340 - 16 - labelW) / (lam[0] + 1), 196 / (L + 1)));
  var HH = Math.ceil((L + 1) * cell + 16);
  var svg = H.svgBox(holder, 340, HH, 'Young diagram of the partition ' + lam.join(', ')), x0 = 8, y0 = 8;
  var bi = [], k = 0; blocks.forEach(function (b, j) { for (var i = 0; i < b[1]; i++) bi[k++] = j; });
  lam.forEach(function (len, r) {
   for (var cc = 0; cc < len; cc++) (function (r, cc) {
    var cls = len === 1 ? 'ybox one' : (bi[r] % 2 ? 'ybox hot' : 'ybox');
    var rect = s('rect', { x: x0 + cc * cell, y: y0 + r * cell, width: cell - 1, height: cell - 1, rx: cell > 8 ? 2 : 1, 'class': cls }, svg);
    var removable = cc === len - 1 && (r === L - 1 || lam[r + 1] < len);
    if (removable) { rect.style.cursor = 'pointer'; rect.addEventListener('click', function () { lam[r]--; if (!lam[r]) lam.pop(); inp.value = lam.join(','); draw(); }); }
   })(r, cc);
  });
  var adds = []; for (var r = 0; r <= L; r++) { var len = r < L ? lam[r] : 0; if (r === 0 || lam[r - 1] > len) adds.push([r, len]); }
  adds.forEach(function (a) {
   var g = s('rect', { x: x0 + a[1] * cell, y: y0 + a[0] * cell, width: cell - 1, height: cell - 1, rx: 2, style: 'fill:transparent;stroke:#9ca3af;stroke-dasharray:3 3;cursor:pointer' }, svg);
   g.addEventListener('click', function () { if (a[0] === L) lam.push(1); else lam[a[0]]++; inp.value = lam.join(','); draw(); });
  });
  if (labelW) {
   var lx = 340 - labelW + 4, rr = 0;
   blocks.forEach(function (b, j) {
    var yTop = y0 + rr * cell, yb = yTop + b[1] * cell; rr += b[1];
    var last = paperForm && j === blocks.length - 1;
    if (b[1] * cell < 11 && blocks.length > 1 && !last && j > 0) return;
    H.line(svg, lx - 4, yTop + 1, lx - 4, yb - 2, 'axis faint');
    H.text(svg, lx, (yTop + yb) / 2 + 4, last ? 'final box' : paperForm ? 'H' + subd(j) + '=' + b[0] + ', N' + subd(j) + '=' + b[1] : b[0] + ' × ' + b[1], 'lab small', 'start');
   });
  }
  var m = mult(lam), fk = Object.keys(m).map(Number).sort(function (a, b) { return b - a; }).map(function (kk) { return 'f_{' + kk + '}=' + m[kk]; }).join(',\\ ');
  var txt = '$\\lambda=' + H.ptex(lam) + '\\vdash ' + n + '$: the boxes add up to $n=' + n + '$.<br>Length (number of rows): $\\ell(\\lambda)=' + L + '$.<br>Multiplicities: $' + fk + '$. Number of 1s: $f_1=' + (m[1] || 0) + '$ (amber boxes).<br>';
  if (paperForm) {
   var bl = blocks.slice(0, -1), D = 1, fact = function (x) { var f = 1; for (var i = 2; i <= x; i++) f *= i; return f; };
   bl.forEach(function (b) { D *= fact(b[1]); });
   txt += 'In the paper’s notation $\\lambda=(H_0^{N_0},\\dots,H_L^{N_L},1)$ with $L=' + (bl.length - 1) + '$: ' + bl.map(function (b, j) { return '$H_{' + j + '}=' + b[0] + ',\\ N_{' + j + '}=' + b[1] + '$'; }).join('; ') + '; then one final box. ' +
    'So $r=\\ell(\\lambda)-1=' + (L - 1) + '$ parts come before the final box, and $\\mathcal D=\\prod_l N_l!=' + bl.map(function (b) { return b[1] + '!'; }).join('\\cdot ') + '=' + D + '$.';
  } else txt += 'This shape does not end in exactly one single box, so it is not of the paper’s block form $(H_0^{N_0},\\dots,H_L^{N_L},1)$.';
  setHtml(info, txt);
  setHtml(c, (reordered ? 'Parts are always listed largest first, so your numbers were sorted. ' : '') + 'Blocks of equal rows alternate blue and orange. Tap a dashed square to add a box there, or the last box of a row to remove it.');
 }
 draw();
};

/* ---------- onedim: one-dimensional characters are trivial or sign ---------- */
VIZ.onedim = function (el) {
 var targets = [[2, 1, 3, 4, 5], [2, 1, 4, 3, 5], [3, 1, 2, 5, 4], [5, 1, 2, 3, 4]], ti = 2, eps = -1, f = null, st0 = null;
 H.cap(el, 'Pick a target order for five cards, and the value $\\varepsilon$ that every swap gets. Then press play.'); H.math(el.lastChild);
 var top = h('div', { 'class': 'vbar' }); el.appendChild(top);
 H.seg(top, 'Target shuffle', targets.map(function (t, i) { return [i, t.join('')]; }), ti, function (v) { ti = v; build(); });
 seg2(top, 'Value given to every swap', [[1, 'ε = +1'], [-1, 'ε = −1']], eps, function (v) { eps = v; if (st0) { st0.eps = v; f.seek(st0.t || 0); } });
 var holder = h('div'); el.appendChild(holder);
 function swapsFor(tg) { var arr = [1, 2, 3, 4, 5], out = [], snaps = [arr.slice()]; for (var i = 0; i < 5; i++) if (arr[i] !== tg[i]) { var j = arr.indexOf(tg[i]); out.push([i, j]); var t = arr[i]; arr[i] = arr[j]; arr[j] = t; snaps.push(arr.slice()); } return { sw: out, snaps: snaps }; }
 function build() {
  H.clear(holder);
  var tg = targets[ti], S = swapsFor(tg), k = S.sw.length, t0 = 5, dur = t0 + 3 * k + 7;
  var X = function (i) { return 26 + i * 62; };
  var caps = [[0, 'A <b>one-dimensional character</b> gives every shuffle a single number $\\chi(g)$, and it multiplies: $\\chi(gh)=\\chi(g)\\,\\chi(h)$.'],
   [2.5, 'All swaps are the same kind of shuffle, so they all get the <b>same</b> value $\\varepsilon$. Swapping twice changes nothing, so $\\varepsilon^2=1$: $\\varepsilon$ is $+1$ or $-1$.'],
   [t0, 'Build the target order <b>' + tg.join(' ') + '</b> out of swaps, one at a time. Each swap multiplies in one more $\\varepsilon$.'],
   [t0 + 3 * k, 'It took ' + k + ' swap' + (k > 1 ? 's' : '') + ', so $\\chi(g)=\\varepsilon^{' + k + '}$. Another way of building it from swaps would use a different number, but always an ' + (k % 2 ? 'odd' : 'even') + ' one, so the answer is the same.'],
   [t0 + 3 * k + 3.5, 'With $\\varepsilon=+1$ every shuffle gets $1$: the <b>trivial</b> character. With $\\varepsilon=-1$ a shuffle gets $(-1)^{\\text{number of swaps}}$: the <b>sign</b> character. There are no other one-dimensional characters.']];
  f = H.film(holder, { w: 340, h: 230, dur: dur, label: 'Building a shuffle of five cards from swaps', caps: caps, intro: 'Press play to build a shuffle from swaps.',
   setup: function (svg) {
    var st = { cards: {}, tags: [], eps: eps };
    H.text(svg, 170, 18, 'target order: ' + tg.join(' '), 'lab');
    for (var v = 1; v <= 5; v++) { var g = s('g', {}, svg); s('rect', { x: 0, y: 0, width: 44, height: 56, rx: 6, 'class': 'ybox' }, g); H.text(g, 22, 36, String(v), 'mid'); st.cards[v] = g; }
    S.sw.forEach(function (w, j) { var g = s('g', { opacity: 0 }, svg), x = 170 + (j - (k - 1) / 2) * (k > 3 ? 80 : 96); H.text(g, x, 158, 'swap places ' + (w[0] + 1) + ', ' + (w[1] + 1), 'lab small'); st.tags.push({ g: g, val: H.text(g, x, 178, '', 'mid') }); });
    st.prod = H.text(svg, 170, 214, '', 'mid');
    return st;
   },
   draw: function (st, t) {
    st.t = t; st0 = st;
    var done = 0, act = -1, a = 0;
    for (var j = 0; j < k; j++) { var s0 = t0 + 3 * j; if (t >= s0 + 1.6) done = j + 1; else if (t >= s0) { act = j; a = H.phase(t, s0, s0 + 1.6); } }
    var base = S.snaps[act >= 0 ? act : done];
    base.forEach(function (v, i) {
     var x = X(i), y = 64;
     if (act >= 0) { var w = S.sw[act]; if (i === w[0]) { x = X(i) + (X(w[1]) - X(i)) * a; y = 64 - 34 * Math.sin(Math.PI * a); } else if (i === w[1]) { x = X(i) + (X(w[0]) - X(i)) * a; y = 64 + 26 * Math.sin(Math.PI * a); } }
     st.cards[v].setAttribute('transform', 'translate(' + x.toFixed(1) + ',' + y.toFixed(1) + ')');
    });
    var es = st.eps > 0 ? '+1' : '−1';
    st.tags.forEach(function (tg2, j) { tg2.g.setAttribute('opacity', j < done ? 1 : 0); tg2.val.textContent = '× (' + es + ')'; tg2.val.style.fill = st.eps > 0 ? ACCENT : ORANGE; });
    var val = Math.pow(st.eps, done);
    st.prod.textContent = done === 0 ? 'χ(g) = 1 so far (no swaps yet)' : 'χ(g) = ε' + (done > 1 ? supd(done) : '') + ' = ' + (val > 0 ? '+1' : '−1') + (done === k ? (st.eps > 0 ? '  (trivial)' : '  (sign)') : '');
   } });
 }
 build();
};

/* ---------- parity: E/O counts for one row and the identity ---------- */
VIZ.parity = function (el) {
 var n = 9, r = 0;
 function bestRow() { var rc = H.D.race[n - 1][4].join(','); return H.D.tables[n].parts.map(function (p) { return p.join(','); }).indexOf(rc); }
 r = bestRow();
 H.seg(el, 'Number of objects n', [8, 9, 10], n, function (v) { n = v; r = bestRow(); mkSlider(); draw(); });
 var ctl = h('div'); el.appendChild(ctl);
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 btn(bar, 'Best rival row', function () { r = bestRow(); sl.value = r + 1; sl.show(); draw(); });
 btn(bar, 'Trivial row', function () { r = 0; sl.value = 1; sl.show(); draw(); });
 var holder = h('div'); el.appendChild(holder);
 var grid = h('div'); el.appendChild(grid);
 var info = para(el, '');
 var sl;
 function mkSlider() { H.clear(ctl); sl = H.slider(ctl, 'Row number <b class="v"></b> of ' + H.D.tables[n].parts.length, 1, H.D.tables[n].parts.length - 1, 1, r + 1, function (v) { r = Math.round(v) - 1; draw(); }); }
 mkSlider();
 function draw() {
  var T = H.D.tables[n], P = T.parts, sig = T.signs[r], cnt = { E: { '-': 0, '0': 0, '+': 0 }, O: { '-': 0, '0': 0, '+': 0 } }, ev = [], od = [];
  P.forEach(function (mu, c) { var e = (n - mu.length) % 2 === 0; cnt[e ? 'E' : 'O'][sig[c]]++; (e ? ev : od).push([mu, sig[c], T.vals[r][c]]); });
  H.clear(holder);
  var per = 21, cs = 15, rowsE = Math.ceil(ev.length / per), rowsO = Math.ceil(od.length / per), HH = 30 + (rowsE + rowsO) * cs + 26;
  var svg = H.svgBox(holder, 340, HH, 'Entries of the row split into even and odd columns');
  function strip(list, y0, title) {
   H.text(svg, 6, y0 - 5, title, 'lab small', 'start');
   list.forEach(function (it, i) { var x = 6 + (i % per) * cs, y = y0 + Math.floor(i / per) * cs; var rc = s('rect', { x: x, y: y, width: cs - 2, height: cs - 2, rx: 2, 'class': it[1] === '-' ? 'neg' : it[1] === '+' ? 'pos' : 'nil' }, svg); s('title', {}, rc).textContent = pplain(it[0]) + ': ' + un(it[2]); });
  }
  strip(ev, 16, 'even columns (sign row gives +1): ' + ev.length);
  strip(od, 16 + rowsE * cs + 26, 'odd columns (sign row gives −1): ' + od.length);
  var E = cnt.E, O = cnt.O, Nm = E['-'] + O['-'], sm = od.length, lhs = Nm - sm, rhs = E['-'] - (O['+'] + O['0']);
  setHtml(grid, '<table class="tbl"><tr><th></th><th>negative</th><th>zero</th><th>positive</th></tr>' +
   '<tr><td>even columns</td><td>$E_-=' + E['-'] + '$</td><td>$E_0=' + E['0'] + '$</td><td>$E_+=' + E['+'] + '$</td></tr>' +
   '<tr><td>odd columns</td><td>$O_-=' + O['-'] + '$</td><td>$O_0=' + O['0'] + '$</td><td>$O_+=' + O['+'] + '$</td></tr></table>');
  setHtml(info, 'Row $\\chi^{' + H.ptex(P[r]) + '}$ of $S_{' + n + '}$. A column $\\mu$ is even when $n-\\ell(\\mu)$ is even. This row has $N_-=E_-+O_-=' + Nm + '$ negatives; the sign row has $s_-=' + sm + '$ (all the odd columns).<br>' +
   '$N_--s_-=' + Nm + '-' + sm + '=' + lhs + '$ and $E_--(O_++O_0)=' + E['-'] + '-(' + O['+'] + '+' + O['0'] + ')=' + rhs + '$ ' + (lhs === rhs ? '✓' : '✗') + '<br>' +
   (lhs > 0 ? '<b>This row beats sign.</b>' : lhs === 0 ? '<b>A tie with sign.</b>' : 'Sign wins by ' + (-lhs) + ': this row would need $E_-\\gt O_++O_0$ to win.'));
 }
 draw();
};

/* ---------- frobcheck: formula (2) checked on four rows ---------- */
VIZ.frobcheck = function (el) {
 var FR = H.D.frob, k = 0, byF = true;
 H.seg(el, 'Which row', FR.map(function (f, i) { return [i, f.lam.join(',')]; }), k, function (v) { k = v; draw(); });
 var head = para(el, '');
 var svgH = h('div'); el.appendChild(svgH);
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var sortB = btn(bar, 'Sort by f₁', function () { byF = !byF; sortB.setAttribute('aria-pressed', String(byF)); draw(); }, byF);
 var play = H.playButton('Check each column'); bar.appendChild(play);
 var box = h('div', { 'class': 'vscroll' }); el.appendChild(box);
 var info = H.cap(el, '');
 var upto = Infinity;
 play.onclick = async function () { var t = H.token(), m = FR[k].rows.length; for (var i = 0; i <= m; i++) { if (!H.alive(t, el)) return; upto = i; draw(); await H.sleep(500); } upto = Infinity; };
 function draw() {
  var fr = FR[k], D = fr.D, rows = fr.rows.map(function (r, i) { return { mu: r[0], f1: r[1], A: r[2], B: r[3], chi: r[4], v: r[1] * r[2] - r[3], i: i }; });
  if (byF) rows.sort(function (a, b) { return a.f1 - b.f1 || a.i - b.i; });
  setHtml(head, '$\\lambda=' + H.ptex(fr.lam) + '\\vdash ' + fr.n + '$, $r=' + fr.r + '$ parts before the final box, $\\mathcal D=' + D + '$. Formula (2) says $\\mathcal D\\,\\chi^\\lambda(\\mu)=f_1A-B$ for every column $\\mu$ with $f_1\\ge1$.');
  H.clear(svgH);
  var pos = rows.filter(function (r) { return r.A > 0; }), mx = Math.max(2, Math.max.apply(null, pos.map(function (r) { return Math.max(r.f1, r.B / r.A); }).concat([1])));
  var svg = H.svgBox(svgH, 340, 170, 'Columns with A > 0: fixed points against B over A'), xr = [0, mx * 1.1], F = H.frame(svg, 340, 156, xr, xr, 28);
  H.axes(svg, F, xr, xr, [[0, '0'], [Math.round(mx), String(Math.round(mx))]], [[0, '0'], [Math.round(mx), String(Math.round(mx))]], 'f₁ (fixed points)', 'B / A');
  s('path', { d: 'M' + F.X(0) + ' ' + F.Y(0) + 'L' + F.X(xr[1]) + ' ' + F.Y(xr[1]), 'class': 'curve ghost' }, svg);
  H.text(svg, F.X(xr[1] * 0.3), F.Y(xr[1] * 0.92), 'f₁ < B/A: negative', 'lab small alt', 'start');
  H.text(svg, F.X(xr[1] * 0.98), F.Y(xr[1] * 0.1), 'f₁ > B/A: positive', 'lab small acc', 'end');
  pos.forEach(function (r) { var c = s('circle', { cx: F.X(r.f1), cy: F.Y(r.B / r.A), r: 5, 'class': r.v < 0 ? 'dot alt' : r.v > 0 ? 'dot' : 'dot faint' }, svg); s('title', {}, c).textContent = pplain(r.mu); });
  var html = '<table class="tbl"><tr><th>column $\\mu$</th><th>$f_1$</th><th>$A$</th><th>$B$</th><th>$f_1A-B$</th><th>$\\mathcal D\\chi$</th><th></th></tr>', ok = 0;
  rows.forEach(function (r, j) {
   var shown = j < upto, good = r.v === D * r.chi; if (good) ok++;
   var col = r.v < 0 ? ORANGE : r.v > 0 ? ACCENT : '#5f6670';
   html += '<tr' + (j === upto - 1 ? ' class="hi"' : '') + '><td>$' + H.ptex(r.mu) + '$</td><td>' + r.f1 + '</td><td>' + un(r.A) + '</td><td>' + un(r.B) + '</td><td style="color:' + col + ';font-weight:600">' + (shown ? un(r.v) : '') + '</td><td>' + (shown ? un(D * r.chi) : '') + '</td><td>' + (shown ? (good ? '✓' : '✗') : '') + '</td></tr>';
  });
  setHtml(box, html + '</table>');
  setHtml(info, 'All ' + ok + ' of ' + rows.length + ' columns agree (exact computer check). In the picture, each dot is a column with $A\\gt 0$: there $f_1A-B\\lt 0$ exactly when $f_1\\lt B/A$, so columns with <b>few fixed points</b> sit above the dashed line and go negative. ' + (rows.length - pos.length) + ' columns here have $A\\le 0$ and are not drawn; for the paper’s huge rows, almost every column has $A>0$.');
 }
 draw();
};

/* ---------- vandermonde: sum over orderings equals V(z)V(1/z) ---------- */
VIZ.vandermonde = function (el) {
 var m = 2, shown = 0;
 /* Laurent polynomials: { 'e1,e2,..': coefficient } */
 function lmul(a, b) { var o = {}; Object.keys(a).forEach(function (ka) { var ea = ka.split(',').map(Number); Object.keys(b).forEach(function (kb) { var eb = kb.split(',').map(Number), key = ea.map(function (x, i) { return x + eb[i]; }).join(','); o[key] = (o[key] || 0) + a[ka] * b[kb]; }); }); Object.keys(o).forEach(function (x) { if (!o[x]) delete o[x]; }); return o; }
 function ladd(a, b) { var o = {}; [a, b].forEach(function (p) { Object.keys(p).forEach(function (x) { o[x] = (o[x] || 0) + p[x]; }); }); Object.keys(o).forEach(function (x) { if (!o[x]) delete o[x]; }); return o; }
 function one() { var o = {}; o[Array(m).fill(0).join(',')] = 1; return o; }
 function fac(num, den) { var o = one(), e = Array(m).fill(0); e[num] = 1; e[den] = -1; o[e.join(',')] = -1; return o; } /* 1 - z_num/z_den */
 function V(ord) { var o = one(); for (var i = 0; i < m; i++) for (var j = i + 1; j < m; j++) o = lmul(o, fac(ord[j], ord[i])); return o; }
 function Vinv() { var o = one(); for (var i = 0; i < m; i++) for (var j = i + 1; j < m; j++) o = lmul(o, fac(i, j)); return o; }
 function mono(key) { var e = key.split(',').map(Number), nu = '', de = ''; e.forEach(function (x, i) { var z = 'z_{' + (i + 1) + '}' + (Math.abs(x) > 1 ? '^{' + Math.abs(x) + '}' : ''); if (x > 0) nu += z; if (x < 0) de += z; }); return de ? '\\frac{' + (nu || '1') + '}{' + de + '}' : nu; }
 function show(p) {
  var keys = Object.keys(p).sort(function (a, b) { var A = a.split(',').map(Number), B = b.split(',').map(Number), sa = A.reduce(function (s1, x) { return s1 + Math.abs(x); }, 0), sb = B.reduce(function (s1, x) { return s1 + Math.abs(x); }, 0); return sa - sb || (a < b ? 1 : -1); });
  if (!keys.length) return '0';
  return keys.map(function (key, i) { var c = p[key], mo = mono(key), sgn = c < 0 ? '-' : (i ? '+' : ''), a = Math.abs(c); return sgn + (mo ? (a === 1 ? '' : a) + mo : a); }).join('');
 }
 function factTex(ord) { var t = ''; for (var i = 0; i < m; i++) for (var j = i + 1; j < m; j++) t += '\\Bigl(1-\\frac{z_{' + (ord[j] + 1) + '}}{z_{' + (ord[i] + 1) + '}}\\Bigr)'; return t; }
 H.seg(el, 'Number of variables m', [[2, 'm = 2'], [3, 'm = 3']], m, function (v) { m = v; shown = 0; draw(); });
 var defn = para(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 btn(bar, 'Add next ordering', function () { if (shown < perms(m).length + 1) shown++; draw(); });
 var play = H.playButton('Add them all'); bar.appendChild(play);
 btn(bar, 'Start again', function () { shown = 0; draw(); });
 var list = h('div', { style: 'display:flex;flex-direction:column;gap:6px;font-size:14px' }); el.appendChild(list);
 var info = para(el, '');
 play.onclick = async function () { var t = H.token(), tot = perms(m).length + 1; for (var i = shown; i <= tot; i++) { if (!H.alive(t, el)) return; shown = i; draw(); await H.sleep(900); } };
 function draw() {
  var P = perms(m), tot = P.length;
  setHtml(defn, '$V(z)=\\prod_{i\\lt j}\\bigl(1-z_j/z_i\\bigr)$. For $m=' + m + '$, $V(' + P[0].map(function (x) { return 'z_{' + (x + 1) + '}'; }).join(',') + ')=' + factTex(P[0]) + '$. The claim: adding $V$ over all ' + tot + ' orderings of the variables gives $V(z)\\,V(z^{-1})$.');
  var sum = {}, html = '';
  P.forEach(function (ord, i) {
   if (i >= shown) return;
   var v = V(ord); sum = ladd(sum, v);
   html += '<div style="overflow-x:auto">$V(' + ord.map(function (x) { return 'z_{' + (x + 1) + '}'; }).join(',') + ')=' + factTex(ord) + '=' + show(v) + '$</div>';
  });
  var rhs = lmul(V(P[0]), Vinv()), same = show(sum) === show(rhs);
  if (shown > 0) html += '<div style="overflow-x:auto;border-top:1px solid #e5e7eb;padding-top:6px"><b>Running total</b> (' + Math.min(shown, tot) + ' of ' + tot + '): $' + show(sum) + '$</div>';
  if (shown > tot) html += '<div style="overflow-x:auto"><b>Right side</b>: $V(z)V(z^{-1})=' + factTex(P[0]) + '\\cdot ' + factTex(P[0]).replace(/\\frac\{(z_\{\d\})\}\{(z_\{\d\})\}/g, '\\frac{$2}{$1}') + '=' + show(rhs) + '$</div>';
  setHtml(list, html);
  var ct = sum[Array(m).fill(0).join(',')] || 0;
  setHtml(info, shown === 0 ? 'Press “Add next ordering” to expand the first term. Every product here is multiplied out by the page itself, monomial by monomial.' :
   shown <= tot ? 'Terms cancel and combine as you add. The constant term so far is $' + ct + '$: each ordering contributes exactly $1$.' :
   (same ? '<b>They match, term for term.</b> ' : '<b>Mismatch.</b> ') + 'The constant term is $' + ct + '=' + m + '!$, one for each ordering. The paper uses this to turn a sum over orderings into an average over circles.');
 }
 draw();
};

/* ---------- lean: what the computer proof checker did ---------- */
var LEANMODS = /*@MODULES@*/["Abel","AllComparison","AllExactScalePaper","AllFlexMoment","AllIntegralGapEdge","AllIntegralVariable","AllLocalExterior","AllMomentArcTail","AllParityBalance","AllProfileDeformedPower","AllProfilePair","AllProfileSection","AllScaleArc","AllScaleSample","AllStrongPrefix","AllTraceLimits","AsymptoticScale","Chord","CompactLocal","Consequences","CoupledTrace","EqualBlock","FittedConstruction","FittedReference","HighWide","LimitRatio","OutsideGeometry","OutsideTop","PhysicalTrace","QuantAverageCross","QuantDepthFaces","QuantFrameHigh","QuantLater","QuantLogPhase","QuantMixedPair","QuantRateAction","QuantRateConclusion","QuantRateDeficitDir","QuantRateExteriorDriftSum","QuantRateField","QuantRateMarginal","QuantRatePaddedIdentity","QuantRatePaddedTrace","QuantRateQuietScalar","QuantRateRadialRow","QuantRateRow","QuantRateWallSum","QuantSeriesJet","QuantTopLead","RealScaling","SchurPerm","ShiftDensity","ShiftPaid","ShiftWeyl","SliceDensity","SliceSeries","SpinDecay","SpinTelescope","TailClosure","TransportReality","WeightedChords"];
VIZ.lean = function (el) {
 var tiles = [['726', 'Lean modules (files)', 'The proof is split into 726 files of Lean code in the folder Proof. Each file builds on earlier ones, like chapters of a very long, very precise book.'],
  ['17,574', 'declarations replayed', 'A declaration is one named definition or theorem. The audit fed all 17,574 safe ones back through Lean’s small trusted core (the kernel), which re-checked every step from scratch.'],
  ['13,664', 'theorem entries', 'Of the replayed declarations, 13,664 are theorems (proved statements). The count includes extra copies that Lean generates automatically from proofs.'],
  ['2,226', 'partial or unsafe skipped', 'Declarations marked partial or unsafe are programs rather than logic, so the kernel replay leaves them out. That is standard; the audit confirms that no project axiom and no unfinished proof (sorry) is used.'],
  ['3', 'standard axioms', 'Only the three axioms that almost all of Lean’s maths library uses: propext, Classical.choice and Quot.sound. No new assumptions were added.'],
  ['4.19.0', 'Lean version', 'The proof was checked with Lean 4.19.0. Anyone can rerun the check with the files in the paper’s release.']];
 var grid = h('div', { style: 'display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:6px' }); el.appendChild(grid);
 var info = para(el, 'Tap a tile to see what it means.');
 tiles.forEach(function (t) {
  var b = h('button', { type: 'button', 'class': 'btn', 'aria-pressed': 'false', style: 'flex-direction:column;align-items:flex-start;gap:2px;padding:8px 10px;min-height:64px;text-align:left' }, '<span style="font-size:19px;font-weight:700">' + t[0] + '</span><span style="font-size:12px;font-weight:500;line-height:1.2">' + t[1] + '</span>');
  b.onclick = function () { Array.prototype.forEach.call(grid.children, function (c) { c.setAttribute('aria-pressed', 'false'); }); b.setAttribute('aria-pressed', 'true'); info.innerHTML = '<b>' + t[0] + ' ' + t[1] + ':</b> ' + t[2]; };
  grid.appendChild(b);
 });
 var M = LEANMODS, dur = 22;
 H.film(el, { w: 340, h: 200, dur: dur, label: 'A sped-up picture of the kernel replay', intro: 'Press play for a sped-up picture of the replay. The file names are real; the speed is not.',
  caps: [[0, 'Lean opens the proof’s files one after another.'], [3, 'Every definition and theorem is handed to the <b>kernel</b>, a small program whose only job is to check each logical step.'],
   [10, 'Nothing is taken on trust: a proof that skips a step, or uses an assumption it did not state, would be rejected.'], [16, '2,226 partial or unsafe declarations (programs, not logic) are left out of the replay, as is standard.'],
   [19, '<b>PASS.</b> All 17,574 safe declarations replayed. The only axioms are the three standard ones. This checks Theorem A; the $1-1/e$ improvement rests on Proposition 2, which is not checked in Lean.']],
  setup: function (svg) {
   var st = { names: [] };
   s('rect', { x: 8, y: 8, width: 324, height: 96, rx: 8, style: 'fill:#111216' }, svg);
   for (var i = 0; i < 5; i++) { var t = H.text(svg, 18, 30 + i * 17, '', 'lab small', 'start'); t.style.fill = i === 4 ? '#ffffff' : '#9ca3af'; t.style.fontFamily = 'ui-monospace,Menlo,monospace'; st.names.push(t); }
   st.c1 = H.text(svg, 10, 126, '', 'lab', 'start'); st.c2 = H.text(svg, 10, 144, '', 'lab', 'start'); st.c3 = H.text(svg, 10, 162, '', 'lab', 'start');
   s('rect', { x: 10, y: 172, width: 320, height: 10, rx: 5, 'class': 'nil' }, svg);
   st.bar = s('rect', { x: 10, y: 172, width: 0, height: 10, rx: 5, 'class': 'bar' }, svg);
   st.pass = H.text(svg, 330, 196, '', 'mid', 'end');
   return st;
  },
  draw: function (st, t) {
   var a = Math.min(1, t / 18), mi = Math.round(a * 726), k = Math.min(M.length - 1, Math.floor(a * (M.length - 1)));
   st.names.forEach(function (tx, i) { var j = k - 4 + i; tx.textContent = t > 0 && j >= 0 ? (i === 4 && a < 1 ? 'checking ' : '') + 'Proof/' + M[j] + '.lean' : ''; });
   st.c1.textContent = 'modules ' + mi.toLocaleString('en-AU') + ' / 726';
   st.c2.textContent = 'declarations replayed ' + Math.round(a * 17574).toLocaleString('en-AU') + ', theorems ' + Math.round(a * 13664).toLocaleString('en-AU');
   st.c3.textContent = t >= 16 ? 'skipped (partial or unsafe) 2,226' : '';
   st.bar.setAttribute('width', (320 * a).toFixed(1));
   st.pass.textContent = t >= 19 ? 'PASS · axioms: 3 standard' : '';
   st.pass.style.fill = '#0f766e';
  } });
 var ax = h('div'); el.appendChild(ax);
 ax.innerHTML = '<table class="tbl"><tr><th>axiom</th><th style="text-align:left">what it says, in plain words</th></tr>' +
  '<tr><td><code>propext</code></td><td style="text-align:left">If two statements each imply the other, they count as the same statement.</td></tr>' +
  '<tr><td><code>Classical.choice</code></td><td style="text-align:left">If something exists, you may pick one, even without a recipe for finding it. This is what allows proof by contradiction.</td></tr>' +
  '<tr><td><code>Quot.sound</code></td><td style="text-align:left">Things that are equal by an agreed rule (like 1/2 and 2/4) can be treated as truly equal.</td></tr></table>';
};
});

/* OPAC-038 reader: pictures for partitions, probability and limits (witness ... epsilon). */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s;
var ALPHA = Math.PI / Math.sqrt(6), G0 = 16 * ALPHA / 25, THETA = 1 - Math.exp(-G0), GLEAN = 129 * ALPHA / 200;

/* ---------- shared helpers for this file ---------- */
function rng(seed) { /* mulberry32: a small seeded generator, so every sample is reproducible */
 return function () { seed |= 0; seed = seed + 0x6D2B79F5 | 0; var t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}
var ZERO = BigInt(0), ONE = BigInt(1), SC = BigInt('1000000000000000000');
var PT = null; /* exact partition numbers p(0..1000) by Euler's pentagonal recurrence */
function ptab() {
 if (PT) return PT;
 var p = [ONE];
 for (var n = 1; n <= 1000; n++) {
  var t = ZERO;
  for (var k = 1; ; k++) {
   var a = n - k * (3 * k - 1) / 2; if (a < 0) break;
   var b = n - k * (3 * k + 1) / 2, v = p[a] + (b >= 0 ? p[b] : ZERO);
   t = (k % 2) ? t + v : t - v;
  }
  p.push(t);
 }
 PT = p; return p;
}
function pp(n) { return n < 0 ? ZERO : ptab()[n]; }
function rat(a, b) { return Number(a * SC / b) / 1e18; }
var QT = null; /* q(n): partitions into distinct odd parts (so the sign row has (p(n) − q(n))/2 negatives); ordinary numbers, only used in ratios */
function qtab() { if (QT) return QT; var N = 1000, q = new Float64Array(N + 1); q[0] = 1; for (var k = 1; k <= N; k += 2) for (var m = N; m >= k; m--) q[m] += q[m - k]; QT = q; return q; }
function signShare(n) { return (1 - qtab()[n] / Number(pp(n))) / 2; }
function dOf(n) { return Math.round(16 * Math.sqrt(n) / 25); }
function winShare(n) { var d = dOf(n); return rat(pp(n - 1) - pp(n - d - 1), pp(n)); }
var SUP = { '0': '⁰', '1': '¹', '2': '²', '3': '³', '4': '⁴', '5': '⁵', '6': '⁶', '7': '⁷', '8': '⁸', '9': '⁹', '-': '⁻' };
function sup(e) { return String(e).split('').map(function (c) { return SUP[c] || c; }).join(''); }
var SUB = '₀₁₂₃₄₅₆₇₈₉';
function uniL(lg, d) { /* a number given by its log10, as text with a superscript power */
 if (lg < 4) return H.num(Math.pow(10, lg), lg < 1 ? (d == null ? 2 : d) : 0);
 var e = Math.floor(lg), m = Math.pow(10, lg - e); if (m >= 9.995) { m = 1; e++; }
 return m.toFixed(d == null ? 1 : d) + ' × 10' + sup(e);
}
function texL(lg, d) {
 if (lg < 4) return H.num(Math.pow(10, lg), lg < 1 ? (d == null ? 2 : d) : 0).replace(/,/g, '{,}');
 var e = Math.floor(lg), m = Math.pow(10, lg - e); if (m >= 9.995) { m = 1; e++; }
 return m.toFixed(d == null ? 1 : d) + '\\times 10^{' + e + '}';
}
function texN(x, d) { return x > 0 ? texL(Math.log10(x), d) : '0'; }
function pts(arr, F, yr) { /* polyline through [x, y] points, clipped to the y range */
 return arr.map(function (p, i) { var y = Math.max(yr[0], Math.min(yr[1], p[1])); return (i ? 'L' : 'M') + F.X(p[0]).toFixed(1) + ' ' + F.Y(y).toFixed(1); }).join('');
}
function logTicks(a, b) { var out = []; for (var k = Math.ceil(a); k <= b; k++) out.push([k, k <= 3 ? String(Math.pow(10, k)) : '10' + sup(k)]); return out; }
function bigStr(b) { return b.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ','); }
function capSet(c, html) { c.innerHTML = html; H.math(c); }

/* ---------- witness: the shape of the paper's winning row ---------- */
VIZ['witness'] = function (el) {
 var W = 340, HH = 272, L = 10;
 var svg = H.svgBox(el, W, HH, "Schematic of the paper's row: blocks of equal rows and one final box, next to a typical partition, with a log-scale size comparison");
 H.text(svg, 10, 16, 'the paper’s row λₙ', 'lab', 'start');
 var blocks = [[4, 96], [3, 78], [3, 60], [2, 42]], y = 24, cell = 7;
 blocks.forEach(function (b, i) {
  for (var k = 0; k < b[0]; k++) { s('rect', { x: 10, y: y, width: b[1], height: cell - 1.5, rx: 1.5, 'class': i % 2 ? 'ybox hot' : 'ybox' }, svg); y += cell; }
  H.text(svg, 14 + b[1], y - b[0] * cell / 2 + 3, i < 3 ? 'N' + SUB[i] + ' rows of length H' + SUB[i] : 'more blocks …', 'lab small', 'start');
  y += 3;
 });
 s('rect', { x: 10, y: y, width: cell - 1.5, height: cell - 1.5, rx: 1.5, 'class': 'ybox one' }, svg);
 H.text(svg, 14 + cell, y + 6, 'one final box', 'lab small', 'start');
 /* a typical partition: Vershik's limit curve e^(−αx) + e^(−αy) = 1, as 26 thin rows */
 var tx = 236, ty = 24, box = 94, rows = 26;
 H.text(svg, tx, 16, 'a typical partition', 'lab', 'start');
 for (var i = 0; i < rows; i++) {
  var yy = (i + 0.5) / rows * 2.2, xx = Math.min(2.2, -Math.log(1 - Math.exp(-ALPHA * yy)) / ALPHA);
  s('rect', { x: tx, y: ty + i * box / rows, width: xx / 2.2 * box, height: box / rows - 0.6, 'class': 'bar faint' }, svg);
 }
 H.text(svg, 170, 146, 'shapes not to scale', 'lab small');
 var g = s('g', {}, svg);
 H.slider(el, 'Size: $n = 10^{L}$ with $L =$ <b class="v"></b>', 2, 60, 1, L, function (v) { L = Math.round(v); draw(); });
 var c = H.cap(el, '');
 function X(v) { return 14 + v / 60 * 300; }
 function draw() {
  H.clear(g);
  var lr = Math.log10(0.8) + L / 4, lt = L / 2 + Math.log10(L * Math.LN10 / (2 * ALPHA)), la = L - lr;
  var rowsB = [['rows of λₙ, about 0.8·n^(1/4)', lr, 'bar'], ['rows of a typical partition, √n·ln n/(2α)', lt, 'bar faint'], ['average row length of λₙ, n/r', la, 'bar'], ['area of both: n boxes', L, 'bar alt']];
  rowsB.forEach(function (r, k) {
   var y0 = 160 + k * 24;
   H.text(g, 14, y0, r[0], 'lab small', 'start');
   s('rect', { x: X(0), y: y0 + 4, width: Math.max(1.5, X(Math.max(0, r[1])) - X(0)), height: 8, rx: 2, 'class': r[2] }, g);
   H.text(g, 326, y0, uniL(r[1]), 'lab small', 'end');
  });
  H.line(g, X(0), 256, X(60), 256, 'axis faint');
  [0, 20, 40, 60].forEach(function (v) { H.line(g, X(v), 253, X(v), 259, 'axis faint'); H.text(g, X(v), 270, v ? '10' + sup(v) : '1', 'lab small'); });
  capSet(c, 'At $n=' + texL(L) + '$ the paper’s row has about $r\\approx' + texL(lr, 1) + '$ rows. A typical partition of the same $n$ has about $' + texL(lt, 1) + '$ rows, so it is ' + (lt - lr > 1 ? 'about $' + texL(lt - lr, 1) + '$ times' : 'a few times') + ' taller. ' +
   'λₙ is a few very long rows: on average $n/r\\approx' + texL(la, 1) + '$ boxes each. The bars use a log scale, so each step of 20 on the ruler is a factor of $10^{20}$.');
 }
 draw();
};

/* ---------- threshold: the key film ---------- */
VIZ['threshold'] = function (el) {
 var n = 1000, J = 120, sN = Math.sqrt(n) / ALPHA, pn = pp(n), P = [];
 for (var j = 0; j <= J; j++) P.push(rat(pp(n - j) - pp(n - j - 1), pn));
 var maxP = Math.max.apply(null, P), d0 = Math.round(G0 * sN);
 function share(d) { return d < 1 ? 0 : rat(pp(n - 1) - pp(n - d - 1), pn); }
 var sh0 = share(d0), win = (H.D.window || []).filter(function (r) { return r[0] > n; });
 var x0 = 30, x1 = 322, bw = (x1 - x0) / (J + 1), base = 226, top = 84;
 function X(j) { return x0 + j * bw; }
 function MX(v) { return 30 + v * 292; }
 var caps = [
  [0, 'Every column of the character table is a partition $\\mu$ of $n$. Here $n=1000$, so there are $p(1000)\\approx 2.4\\times10^{31}$ columns. We line them up by $f_1$, the number of 1s (fixed points) in $\\mu$.'],
  [7, 'Bar $j$ is the share of columns with exactly $j$ ones, computed exactly from $p(n-j)-p(n-j-1)$. The shares shrink like $e^{-j/s}$ with $s=\\sqrt n/\\alpha\\approx' + sN.toFixed(1) + '$.'],
  [13, 'Formula (2): the character is $f_1A-B$, with $A>0$ and $B\\approx\\gamma s\\,A$ for almost every column. So it is negative while $f_1$ is below $\\gamma s$. Watch the line sweep across.'],
  [23, 'The line stops at $\\gamma s=\\tfrac{16}{25}\\sqrt{1000}\\approx' + (G0 * sN).toFixed(1) + '$. Orange: negative. Blue: positive. Columns with $1\\le f_1\\le ' + d0 + '$ make up $' + sh0.toFixed(4) + '$ of all columns, more than the sign row’s $\\tfrac12$.'],
  [30, 'Exact counts for larger $n$ creep upwards: ' + win.map(function (r) { return '$' + r[2].toFixed(4) + '$ at $n=' + H.num(r[0]).replace(/,/g, '{,}') + '$'; }).join(', ') + ' (dots on the meter).'],
  [36, 'In the limit the chance of fewer than $\\gamma s$ ones is $1-e^{-\\gamma}$. With $\\gamma=16\\alpha/25$ that is $\\theta\\approx' + THETA.toFixed(4) + '\\gt\\tfrac12$. The sign row is beaten (for huge $n$).']
 ];
 var wrap, f = H.film(el, { w: 340, h: 256, dur: 42, label: 'Columns sorted by number of fixed points, coloured by the sign of the character', caps: caps,
  intro: 'Press play: the key idea of the proof in 42 seconds.',
  setup: function (svg) {
   var st = { g: G0, bars: [], dots: [] };
   s('rect', { x: MX(0), y: 24, width: MX(1) - MX(0), height: 12, rx: 3, 'class': 'nil' }, svg);
   st.fill = s('rect', { x: MX(0), y: 24, width: 0, height: 12, rx: 3, 'class': 'neg' }, svg);
   H.line(svg, MX(0.5), 19, MX(0.5), 41, 'band'); H.text(svg, MX(0.5), 52, 'sign ½', 'lab small');
   st.th = H.line(svg, MX(THETA), 19, MX(THETA), 41, 'axis'); st.thl = H.text(svg, MX(THETA) + 3, 52, 'θ', 'lab small acc', 'start');
   H.text(svg, MX(0), 52, '0', 'lab small'); H.text(svg, MX(1), 52, '1', 'lab small');
   win.forEach(function (r) { st.dots.push(s('circle', { cx: MX(r[2]), cy: 30, r: 3.2, 'class': 'dot' }, svg)); });
   st.meter = H.text(svg, MX(0), 14, '', 'lab small', 'start');
   for (var j = 0; j <= J; j++) st.bars.push(s('rect', { x: X(j) + 0.2, width: Math.max(0.8, bw - 0.5), y: base, height: 0, 'class': 'bar faint' }, svg));
   H.line(svg, x0, base, x1, base, 'axis');
   [0, 20, 40, 60, 80, 100, 120].forEach(function (v) { H.text(svg, X(v) + bw / 2, base + 13, String(v), 'lab small'); });
   H.text(svg, x1, base + 27, 'f₁ = number of 1s in the column', 'lab small', 'end');
   st.line = H.line(svg, 0, top - 6, 0, base, 'band'); st.lab = H.text(svg, 0, top - 10, '', 'lab small alt', 'start');
   return st;
  },
  draw: function (st, t) {
   var user = st.g !== G0 && t >= 41.95, g = user ? st.g : G0, d = Math.round(g * sN);
   var grow = H.phase(t, 0.5, 6), thr = user ? d : (t < 13 ? -1 : d * Math.min(1, (t - 13) / 10)), after = user || t >= 23;
   for (var j = 0; j <= J; j++) {
    var b = st.bars[j], hgt = P[j] / maxP * (base - top) * grow;
    b.setAttribute('y', base - hgt); b.setAttribute('height', hgt);
    b.setAttribute('class', j === 0 ? 'bar faint' : (j <= thr ? 'bar alt' : (after ? 'bar' : 'bar faint')));
   }
   var on = thr >= 0, lx = X(Math.floor(thr) + 1);
   st.line.setAttribute('x1', lx); st.line.setAttribute('x2', lx); st.line.style.display = on ? '' : 'none';
   st.lab.setAttribute('x', lx + 3); st.lab.textContent = on ? (after ? 'γs ≈ ' + (g * sN).toFixed(1) : 'f₁ ≤ ' + Math.floor(thr)) : '';
   var sh = on ? share(Math.floor(thr)) : 0;
   st.fill.setAttribute('width', sh * (MX(1) - MX(0)));
   st.meter.textContent = on ? 'orange share at n = 1000: ' + sh.toFixed(4) : 'share of columns where the character is negative';
   var lim = 1 - Math.exp(-g);
   st.th.setAttribute('x1', MX(lim)); st.th.setAttribute('x2', MX(lim)); st.thl.setAttribute('x', MX(lim) + (lim < 0.5 ? -3 : 3)); st.thl.setAttribute('text-anchor', lim < 0.5 ? 'end' : 'start'); st.thl.setAttribute('y', Math.abs(lim - 0.5) < 0.08 ? 64 : 52);
   st.thl.textContent = user ? 'limit ' + lim.toFixed(4) : 'θ';
   st.th.style.opacity = st.thl.style.opacity = (user || t >= 30) ? 1 : 0.25;
   st.dots.forEach(function (c, i) { c.style.display = (!user && t >= 30 + i * 1.2) ? '' : 'none'; });
  } });
 wrap = f.svg.parentNode;
 var out = H.cap(el, '');
 var sl = H.slider(el, 'Try another $\\gamma$: <b class="v"></b>', 0.1, 1.2, 0.01, 0.82, function (v) { var b = wrap.querySelector('.film-btn'); if (b.getAttribute('aria-label') === 'Pause') b.click(); f.state.g = v; f.seek(42); show(v); }, function (v) { return v.toFixed(2); });
 function show(g) {
  var d = Math.round(g * sN);
  capSet(out, (g === G0 ? 'With the paper’s choice $\\gamma=16\\alpha/25\\approx0.8208$,' : 'With $\\gamma=' + g.toFixed(2) + '$,') + ' the line sits at $f_1\\le' + d + '$. At $n=1000$ those columns are $' + share(d).toFixed(4) + '$ of all columns. As $n\\to\\infty$ the share tends to $1-e^{-\\gamma}=' + (1 - Math.exp(-g)).toFixed(4) + '$, which beats $\\tfrac12$ exactly when $\\gamma\\gt\\ln2\\approx0.693$.');
 }
 function reset() { f.state.g = G0; sl.value = '0.82'; sl.show(); show(G0); }
 wrap.querySelector('.film-btn').addEventListener('click', function () { if (this.getAttribute('aria-label') === 'Pause') reset(); });
 wrap.querySelector('.film-bar input').addEventListener('input', reset);
 show(G0);
};

/* ---------- fixedtail: chance of at least j ones ---------- */
VIZ['fixedtail'] = function (el) {
 var D = H.D.fixed || {}, ns = Object.keys(D).map(Number).sort(function (a, b) { return a - b; }), n = 1000, k = 20;
 var W = 340, HH = 210, xr = [0, 4], yr = [0, 1];
 var svg = H.svgBox(el, W, HH, 'Chance of at least j ones in a random partition, against e to the minus alpha x'), F = H.frame(svg, W, HH - 10, xr, yr, 30);
 H.axes(svg, F, xr, yr, [[0, '0'], [1, '1'], [2, '2'], [3, '3'], [4, '4']], [[0, '0'], [0.5, '0.5'], [1, '1']], 'x = j/√n', 'chance');
 s('path', { 'class': 'curve ghost', d: H.pathOf(function (x) { return Math.exp(-ALPHA * x); }, F, xr, yr, 200) }, svg);
 var faint = s('g', {}, svg), main = s('path', { 'class': 'curve' }, svg), dots = s('g', {}, svg), mark = s('g', {}, svg);
 el.appendChild(h('p', { 'class': 'legend' }, '<span class="sw ghost"></span>limit $e^{-\\alpha x}$ <span class="sw"></span>exact $p(n-j)/p(n)$'));
 H.seg(el, 'Choose n', ns.map(function (v) { return [v, H.num(v)]; }), n, function (v) { n = v; k = Math.min(k, D[n].length - 1); sl.max = String(D[n].length - 1); sl.value = String(k); draw(); });
 var sl = H.slider(el, 'Point number <b class="v"></b>', 0, D[n].length - 1, 1, k, function (v) { k = Math.round(v); draw(); });
 var c = H.cap(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var why = h('button', { type: 'button', 'class': 'btn', 'aria-pressed': 'false' }, 'Why p(n − j)/p(n)?'); bar.appendChild(why);
 var ex = h('div'); el.appendChild(ex);
 function draw() {
  H.clear(faint); H.clear(dots); H.clear(mark);
  ns.forEach(function (m) { if (m !== n) s('path', { 'class': 'curve ghost', style: 'stroke-dasharray:none;stroke-width:1;opacity:.5', d: pts(D[m], F, yr) }, faint); });
  var a = D[n]; main.setAttribute('d', pts(a, F, yr));
  if (a.length < 60) a.forEach(function (p) { s('circle', { cx: F.X(p[0]), cy: F.Y(p[1]), r: 2.2, 'class': 'dot' }, dots); });
  var p = a[k], j = Math.round(p[0] * Math.sqrt(n));
  H.line(mark, F.X(p[0]), F.Y(0), F.X(p[0]), F.Y(p[1]), 'band');
  s('circle', { cx: F.X(p[0]), cy: F.Y(p[1]), r: 5, 'class': 'dot alt' }, mark);
  sl.show();
  capSet(c, 'For $n=' + H.num(n).replace(/,/g, '{,}') + '$ and $j=' + j + '$ ones ($x=' + p[0].toFixed(2) + '$): exact chance $p(n-j)/p(n)=' + p[1].toFixed(4) + '$, limit $e^{-\\alpha x}=' + Math.exp(-ALPHA * p[0]).toFixed(4) + '$. The faint lines are the other sizes; all hug the dashed curve.');
 }
 why.onclick = function () {
  var on = why.getAttribute('aria-pressed') !== 'true'; why.setAttribute('aria-pressed', String(on)); H.clear(ex);
  if (!on) return;
  var list = H.partitions(6).filter(function (p) { return p.filter(function (v) { return v === 1; }).length >= 2; });
  var cell = 9, tot = 24; list.forEach(function (p) { tot += p.length * cell + 12; });
  var sv = H.svgBox(ex, 340, tot, 'Partitions of 6 with at least two ones matched with partitions of 4');
  H.text(sv, 10, 15, 'partitions of 6 with ≥ 2 ones', 'lab small', 'start'); H.text(sv, 236, 15, 'partitions of 4', 'lab small', 'start');
  var y0 = 26;
  list.forEach(function (p) {
   H.young(sv, p, 30, y0, cell, function (r) { return r >= p.length - 2 ? 'ybox one' : 'ybox'; });
   H.line(sv, 108, y0 + 5, 214, y0 + 5, 'axis faint'); H.text(sv, 214, y0 + 9, '›', 'lab', 'middle'); H.text(sv, 160, y0 + 1, 'remove two 1s', 'lab small');
   H.young(sv, p.slice(0, p.length - 2), 236, y0, cell, 'ybox');
   y0 += p.length * cell + 12;
  });
  H.cap(ex, 'Taking away $j$ ones (amber) turns a partition of $n$ with at least $j$ ones into a partition of $n-j$, and adding them back undoes it. So both sets have the same size, and the chance is $p(n-j)/p(n)$. Here: $p(4)/p(6)=5/11\\approx0.455$.');
  H.math(ex);
 };
 draw();
};

/* ---------- randpart: Fristedt's sampler ---------- */
VIZ['randpart'] = function (el) {
 var n = 100, R, tries, kept, hist, last, lastF1, q, lq, qk, binK;
 var W = 340, HH = 258;
 var svg = H.svgBox(el, W, HH, 'A random partition drawn by independent geometric part counts, and a histogram of its number of ones');
 var gd = s('g', {}, svg), gt = s('g', {}, svg), gh = s('g', {}, svg);
 H.seg(el, 'Choose n', [30, 100, 400], n, function (v) { n = v; reset(); });
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var b1 = h('button', { type: 'button', 'class': 'btn' }, 'Draw 1'), b2 = h('button', { type: 'button', 'class': 'btn' }, 'Draw 200'); bar.appendChild(b1); bar.appendChild(b2);
 var c = H.cap(el, '');
 function reset() {
  R = rng(20261215 + n); tries = 0; kept = 0; hist = []; last = null;
  var sN = Math.sqrt(n) / ALPHA; q = Math.exp(-1 / sN); lq = Math.log(q); qk = [1];
  for (var k = 1; k <= n; k++) qk.push(Math.pow(q, k));
  binK = Math.max(1, Math.round(0.2 * Math.sqrt(n)));
  draw();
 }
 function trial() { /* one try: f_k independent with P(f_k >= m) = q^(km); keep it if sum k f_k = n */
  tries++;
  var sum = 0, parts = [];
  for (var k = 1; k <= n; k++) {
   var u = R(); if (u >= qk[k] || u === 0) continue;
   var m = Math.floor(Math.log(u) / (k * lq)); sum += k * m; if (sum > n) return false;
   parts.push([k, m]);
  }
  if (sum !== n) return false;
  kept++; var p = [];
  for (var i = parts.length - 1; i >= 0; i--) for (var r = 0; r < parts[i][1]; r++) p.push(parts[i][0]);
  last = p; lastF1 = parts.length && parts[0][0] === 1 ? parts[0][1] : 0;
  var bin = Math.floor(lastF1 / binK); hist[bin] = (hist[bin] || 0) + 1;
  return true;
 }
 async function run(count) {
  var tk = H.token(), goal = kept + count;
  while (kept < goal) {
   var t0 = performance.now();
   while (kept < goal && performance.now() - t0 < 30) trial();
   draw();
   await new Promise(function (r) { setTimeout(r, 0); });
   if (!H.alive(tk, el)) return;
  }
 }
 b1.onclick = function () { run(1); };
 b2.onclick = function () { run(200); };
 function draw() {
  H.clear(gd); H.clear(gt); H.clear(gh);
  H.text(gd, 10, 14, last ? 'latest kept draw' : 'no draw yet', 'lab small', 'start');
  if (last) {
   var cell = Math.min(10, 120 / last.length, 150 / last[0]);
   last.forEach(function (len, r) { s('rect', { x: 10, y: 20 + r * cell, width: Math.max(1, len * cell - (cell > 3 ? 1 : 0)), height: Math.max(0.8, cell - (cell > 3 ? 1 : 0.3)), 'class': len === 1 ? 'ybox one' : 'ybox' }, gd); });
  }
  var lines = ['n = ' + n + ',  s = √n/α ≈ ' + (Math.sqrt(n) / ALPHA).toFixed(2), 'tries: ' + H.num(tries), 'kept: ' + kept + (tries ? '  (' + (100 * kept / tries).toFixed(2) + '%)' : ''), last ? 'latest: ' + last.length + ' rows, ' + lastF1 + ' ones' : ''];
  lines.forEach(function (t, i) { H.text(gt, 186, 34 + i * 18, t, 'lab small', 'start'); });
  /* histogram of f1/√n against the density α e^(−αx) */
  var xr = [0, 3.2], yr = [0, 1.7], F = H.frame(svg, W, 105, xr, yr, 24), off = 140;
  var Fy = function (y) { return F.Y(y) + off; };
  H.line(gh, F.X(0), Fy(0), F.X(3.2), Fy(0), 'axis');
  [0, 1, 2, 3].forEach(function (v) { H.text(gh, F.X(v), Fy(0) + 13, String(v), 'lab small'); });
  H.text(gh, F.X(3.2), Fy(0) + 26, 'f₁/√n', 'lab small', 'end');
  var w = binK / Math.sqrt(n);
  hist.forEach(function (cnt, i) {
   if (!cnt || i * w > 3.2) return;
   var dens = cnt / (kept * w), x0 = F.X(i * w), x1 = F.X(Math.min(3.2, (i + 1) * w));
   s('rect', { x: x0, y: Fy(Math.min(1.7, dens)), width: Math.max(0.5, x1 - x0 - 0.6), height: Fy(0) - Fy(Math.min(1.7, dens)), 'class': 'bar', style: 'opacity:.55' }, gh);
  });
  var d = '';
  for (var i = 0; i <= 80; i++) { var x = 3.2 * i / 80; d += (i ? 'L' : 'M') + F.X(x).toFixed(1) + ' ' + Fy(ALPHA * Math.exp(-ALPHA * x)).toFixed(1); }
  s('path', { 'class': 'curve low', d: d }, gh);
  H.text(gh, F.X(0.55), Fy(1.25), 'density α e^(−αx)', 'lab small alt', 'start');
  capSet(c, kept ? 'A seeded sample, so it repeats exactly. Each count $f_k$ (how many parts equal $k$) is drawn on its own, with $P(f_k\\ge m)=q^{km}$ and $q=e^{-1/s}$. Most tries add up to the wrong total and are thrown away; the ones kept are exactly uniform random partitions of $n$. The bars show $f_1/\\sqrt n$; they follow the orange curve, the density of the limit $e^{-\\alpha x}$.' :
   'Fristedt’s trick: draw how many parts of each size, independently, and keep the draw only if the parts add up to $n$. Press Draw.');
 }
 reset();
};

/* ---------- gamma: the curve 1 − e^(−γ) ---------- */
VIZ['gamma'] = function (el) {
 var W = 340, HH = 220, xr = [0, 1.2], yr = [0, 0.75], g = G0;
 var svg = H.svgBox(el, W, HH, 'The curve 1 minus e to the minus gamma, with the paper\'s marked values'), F = H.frame(svg, W, HH - 10, xr, yr, 32);
 H.axes(svg, F, xr, yr, [[0, '0'], [0.4, '0.4'], [0.8, '0.8'], [1.2, '1.2']], [[0, '0'], [0.25, '0.25'], [0.5, '0.5'], [0.75, '0.75']], 'γ', 'share');
 H.line(svg, F.X(0), F.Y(0.5), F.X(1.2), F.Y(0.5), 'band'); H.text(svg, F.X(0.02), F.Y(0.5) + 14, 'sign row ½', 'lab small', 'start');
 H.line(svg, F.X(GLEAN), F.Y(0), F.X(GLEAN), F.Y(0.75), 'band'); H.text(svg, F.X(GLEAN) + 3, F.Y(0.04), 'Lean limit', 'lab small', 'start');
 s('rect', { x: F.X(GLEAN), y: F.Y(0.75), width: F.X(1) - F.X(GLEAN), height: F.Y(0) - F.Y(0.75), 'class': 'area alt' }, svg);
 s('path', { 'class': 'curve', d: H.pathOf(function (x) { return 1 - Math.exp(-x); }, F, xr, yr, 200) }, svg);
 s('circle', { cx: F.X(G0), cy: F.Y(THETA), r: 5, 'class': 'dot' }, svg); H.text(svg, F.X(G0) - 6, F.Y(THETA) - 8, 'θ', 'lab acc', 'end');
 s('circle', { cx: F.X(1), cy: F.Y(1 - Math.exp(-1)), r: 5, 'class': 'ring', style: 'stroke:#ea580c;stroke-width:2;fill:#fff' }, svg); H.text(svg, F.X(1) + 7, F.Y(1 - Math.exp(-1)) + 16, '1 − 1/e', 'lab small alt', 'start');
 s('circle', { cx: F.X(Math.LN2), cy: F.Y(0.5), r: 3, 'class': 'dot faint' }, svg); H.text(svg, F.X(Math.LN2), F.Y(0.5) + 14, 'ln 2', 'lab small');
 var mk = s('g', {}, svg);
 H.slider(el, '$\\gamma=$ <b class="v"></b>', 0.02, 1.2, 0.01, 0.82, function (v) { g = v; draw(); }, function (v) { return v.toFixed(2); });
 var c = H.cap(el, '');
 H.math(el.appendChild(h('p', { 'class': 'vcap' }, 'Blue dot: Theorem A, $\\gamma=16\\alpha/25\\approx' + G0.toFixed(4) + '$, giving $\\theta\\approx' + THETA.toFixed(4) + '$. Orange band: $0.645\\alpha\\lt\\gamma\\lt1$, argued on paper (Proposition 2) but beyond the fitted Lean estimate, which stops at $\\gamma=\\tfrac{129}{200}\\alpha\\approx' + GLEAN.toFixed(4) + '$. Open circle: the conditional limit $1-1/e\\approx0.6321$ as $\\gamma\\to1$.')));
 function draw() {
  H.clear(mk); var v = 1 - Math.exp(-g);
  H.line(mk, F.X(g), F.Y(0), F.X(g), F.Y(v), 'axis faint'); H.line(mk, F.X(0), F.Y(v), F.X(g), F.Y(v), 'axis faint');
  s('circle', { cx: F.X(g), cy: F.Y(v), r: 4, 'class': 'dot alt' }, mk);
  var status = g < Math.LN2 ? 'This is below $\\tfrac12$, so a row with this $\\gamma$ would not beat the sign row (that needs $\\gamma\\gt\\ln2\\approx0.693$).' :
   g <= GLEAN ? 'This beats $\\tfrac12$, and $\\gamma/\\alpha=' + (g / ALPHA).toFixed(3) + '\\le0.645$ is inside the range the Lean-checked estimate covers.' :
   g < 1 ? 'Here $\\gamma/\\alpha=' + (g / ALPHA).toFixed(3) + '\\gt0.645$: the paper argues this case through Proposition 2, which is not checked in Lean.' :
   'The paper’s method works with $0\\lt\\gamma\\lt1$, so values from $1$ on are outside it.';
  capSet(c, '$1-e^{-' + g.toFixed(2) + '}=' + v.toFixed(4) + '$. ' + status);
 }
 draw();
};

/* ---------- window: exact shares creeping up to θ ---------- */
VIZ['window'] = function (el) {
 var data = H.D.window || [], W = 340, HH = 220, xr = [1, 4.45], yr = [0.3, 0.6];
 var list = [10, 20, 30, 50, 75, 100, 150, 200, 300, 500, 750, 1000].concat(data.filter(function (r) { return r[0] > 1000; }).map(function (r) { return r[0]; }));
 var svg = H.svgBox(el, W, HH, 'Exact share of columns with 1 to d_n ones, approaching theta'), F = H.frame(svg, W, HH - 10, xr, yr, 32);
 H.axes(svg, F, xr, yr, logTicks(1, 4.45), [[0.3, '0.3'], [0.4, '0.4'], [0.5, '0.5'], [0.6, '0.6']], 'n (log scale)', 'share');
 H.line(svg, F.X(1), F.Y(THETA), F.X(4.45), F.Y(THETA), 'band'); H.text(svg, F.X(1.05), F.Y(THETA) - 5, 'θ ≈ 0.5599', 'lab small acc', 'start');
 var live = [], sg = [];
 for (var n = 10; n <= 1000; n++) { live.push([Math.log10(n), winShare(n)]); sg.push([Math.log10(n), signShare(n)]); }
 data.forEach(function (r) { sg.push([Math.log10(r[0]), r[3]]); });
 s('path', { 'class': 'curve ghost', d: pts(sg, F, yr) }, svg);
 s('path', { 'class': 'curve', style: 'stroke-width:1.4', d: pts(live, F, yr) }, svg);
 data.forEach(function (r) { s('circle', { cx: F.X(Math.log10(r[0])), cy: F.Y(r[2]), r: 3.5, 'class': 'dot' }, svg); });
 H.text(svg, F.X(3.2), F.Y(0.5) + 14, 'sign row', 'lab small', 'start');
 var mk = s('g', {}, svg);
 el.appendChild(h('p', { 'class': 'legend' }, '<span class="sw"></span>window share $W_n/p(n)$ (line: every $n\\le1000$, dots: exact values) <span class="sw ghost"></span>sign share'));
 H.math(el.lastChild);
 var idx = 11;
 H.slider(el, '$n=$ <b class="v"></b>', 0, list.length - 1, 1, idx, function (v) { idx = Math.round(v); draw(); }, function (v) { return H.num(list[Math.round(v)]); });
 var c = H.cap(el, '');
 function draw() {
  var n = list[idx], d = dOf(n), row = data.filter(function (r) { return r[0] === n; })[0];
  var w = n <= 1000 ? winShare(n) : row[2], sgn = n <= 1000 ? signShare(n) : row[3];
  H.clear(mk); s('circle', { cx: F.X(Math.log10(n)), cy: F.Y(w), r: 6, 'class': 'ring', style: 'stroke:#ea580c;stroke-width:2.5' }, mk);
  capSet(c, '$n=' + H.num(n).replace(/,/g, '{,}') + '$, window $1\\le f_1\\le d_n=' + d + '$: share $' + w.toFixed(4) + '$. Sign row: $' + sgn.toFixed(6) + '$. Still $' + (THETA - w).toFixed(4) + '$ below $\\theta$. The saw-teeth come from rounding: each time $d_n$ goes up by one, the window gains a whole bar. The climb is slow, which is why the theorem is about very large $n$. (This is the share of columns in the window, not yet the real character’s sign count at this size.)');
 }
 draw();
};

/* ---------- hr: Hardy–Ramanujan ---------- */
VIZ['hr'] = function (el) {
 var data = H.D.hr || [], W = 340, HH = 210, xr = [0, 4.4], yr = [0.5, 1.03], n = 100;
 function hrf(n) { return Math.exp(Math.PI * Math.sqrt(2 * n / 3)) / (4 * Math.sqrt(3) * n); }
 var svg = H.svgBox(el, W, HH, 'Ratio of p(n) to the Hardy-Ramanujan formula, approaching 1'), F = H.frame(svg, W, HH - 10, xr, yr, 32);
 H.axes(svg, F, xr, yr, logTicks(0, 4.4), [[0.5, '0.5'], [0.75, '0.75'], [1, '1']], 'n (log scale)', 'ratio');
 H.line(svg, F.X(0), F.Y(1), F.X(4.4), F.Y(1), 'band');
 var live = []; for (var k = 1; k <= 400; k++) live.push([Math.log10(k), Number(pp(k)) / hrf(k)]);
 s('path', { 'class': 'curve', style: 'stroke-width:1.4', d: pts(live, F, yr) }, svg);
 data.forEach(function (r) { s('circle', { cx: F.X(Math.log10(r[0])), cy: F.Y(r[1]), r: 3.5, 'class': 'dot' }, svg); });
 var mk = s('g', {}, svg);
 H.slider(el, '$n=$ <b class="v"></b>', 1, 400, 1, n, function (v) { n = Math.round(v); draw(); });
 var c = H.cap(el, ''), tb = h('div'); el.appendChild(tb);
 function draw() {
  var p = pp(n), e = hrf(n), r = Number(p) / e;
  H.clear(mk); s('circle', { cx: F.X(Math.log10(n)), cy: F.Y(r), r: 6, 'class': 'ring', style: 'stroke:#ea580c;stroke-width:2.5' }, mk);
  tb.innerHTML = '<table class="tbl"><tr><td>true $p(' + n + ')$</td><td>' + bigStr(p) + '</td></tr><tr><td>formula $\\dfrac{e^{\\pi\\sqrt{2n/3}}}{4\\sqrt3\\,n}$</td><td>' + (e < 1e15 ? H.num(e, e < 100 ? 2 : 0) : H.num(e / Math.pow(10, Math.floor(Math.log10(e))), 4) + ' × 10' + sup(Math.floor(Math.log10(e)))) + '</td></tr><tr><td>ratio</td><td>' + r.toFixed(4) + '</td></tr></table>';
  H.math(tb);
  capSet(c, 'The line is every $n\\le400$, computed exactly here; the dots go up to $n=20{,}000$ (ratio $0.9969$). The ratio creeps towards $1$, which is what $p(n)\\sim\\frac{e^{\\pi\\sqrt{2n/3}}}{4\\sqrt3\\,n}$ means. The two numbers still differ in absolute terms, by about $' + texN(Math.abs(e - Number(p)), 1) + '$ here.');
 }
 draw();
};

/* ---------- divisors: σ sums and the recurrence ---------- */
VIZ['divisors'] = function (el) {
 var data = H.D.div || [], W = 340, HH = 200, xr = [0, 3.4], yr = [0.9, 1.75], M = 2000, m = 100, n = 12;
 var sig = [0]; for (var j = 1; j <= M; j++) sig.push(0);
 for (var a = 1; a <= M; a++) for (var b = a; b <= M; b += a) sig[b] += a;
 var cum = [0]; for (j = 1; j <= M; j++) cum.push(cum[j - 1] + sig[j]);
 function ratio(k) { return cum[k] / (k * (k + 1) / 2); }
 var svg = H.svgBox(el, W, HH, 'Average of sigma approaching pi squared over 6'), F = H.frame(svg, W, HH - 10, xr, yr, 32);
 H.axes(svg, F, xr, yr, logTicks(0, 3.4), [[1, '1'], [1.25, '1.25'], [1.5, '1.5'], [1.75, '1.75']], 'm (log scale)', 'ratio');
 H.line(svg, F.X(0), F.Y(ALPHA * ALPHA), F.X(3.4), F.Y(ALPHA * ALPHA), 'band'); H.text(svg, F.X(3.35), F.Y(ALPHA * ALPHA) + 14, 'π²/6 ≈ 1.6449', 'lab small acc', 'end');
 var line = []; for (j = 1; j <= M; j++) line.push([Math.log10(j), ratio(j)]);
 s('path', { 'class': 'curve', style: 'stroke-width:1.4', d: pts(line, F, yr) }, svg);
 data.forEach(function (r) { s('circle', { cx: F.X(Math.log10(r[0])), cy: F.Y(r[1]), r: 3, 'class': 'dot' }, svg); });
 var mk = s('g', {}, svg);
 H.slider(el, '$m=$ <b class="v"></b>', 1, M, 1, m, function (v) { m = Math.round(v); draw(); });
 var c = H.cap(el, '');
 H.slider(el, 'Check the recurrence for $n=$ <b class="v"></b>', 1, 40, 1, n, function (v) { n = Math.round(v); tab(); });
 var tb = h('div', { 'class': 'vscroll' }), tot = H.cap(el, ''); el.appendChild(tb); el.appendChild(tot);
 function draw() {
  H.clear(mk); s('circle', { cx: F.X(Math.log10(m)), cy: F.Y(ratio(m)), r: 6, 'class': 'ring', style: 'stroke:#ea580c;stroke-width:2.5' }, mk);
  capSet(c, '$\\sigma(j)$ is the sum of the divisors of $j$, e.g. $\\sigma(6)=1+2+3+6=12$. Here $\\sigma(1)+\\dots+\\sigma(' + m + ')=' + H.num(cum[m]).replace(/,/g, '{,}') + '$, and dividing by $1+2+\\dots+' + m + '$ gives $' + ratio(m).toFixed(4) + '$. It settles at $\\pi^2/6=\\alpha^2$.');
 }
 function tab() {
  var rows = '', sum = ZERO;
  for (var j = 1; j <= n; j++) { var t = BigInt(sig[j]) * pp(n - j); sum += t; rows += '<tr><td>' + j + '</td><td>' + sig[j] + '</td><td>' + bigStr(pp(n - j)) + '</td><td>' + bigStr(t) + '</td></tr>'; }
  tb.innerHTML = '<table class="tbl"><tr><th>$j$</th><th>$\\sigma(j)$</th><th>$p(n-j)$</th><th>product</th></tr>' + rows + '</table>';
  var np = BigInt(n) * pp(n);
  capSet(tot, 'Sum of the products: $' + bigStr(sum).replace(/,/g, '{,}') + '$. And $n\\,p(n)=' + n + '\\times' + bigStr(pp(n)).replace(/,/g, '{,}') + '=' + bigStr(np).replace(/,/g, '{,}') + '$. ' + (sum === np ? 'They agree exactly.' : 'They differ!'));
  H.math(tb);
 }
 draw(); tab();
};

/* ---------- concentration: averages of many coin-flip counts ---------- */
VIZ['concentration'] = function (el) {
 var K = 1, S = 3000, tdev = 0.5, vals = [], W = 340, HH = 210, xr = [0, 4], yr = [0, 1.08];
 function I(x) { return (x > 0 ? x * Math.log(x) : 0) - (1 + x) * Math.log((1 + x) / 2); } /* Cramér rate for mean-1 geometric, q = 1/2 */
 var svg = H.svgBox(el, W, HH, 'Histogram of averages of K independent geometric pieces, with the exponential bound shape'), F = H.frame(svg, W, HH - 10, xr, yr, 26);
 H.axes(svg, F, xr, yr, [[0, '0'], [1, '1'], [2, '2'], [3, '3'], [4, '4']], [], 'average of K pieces', '');
 H.line(svg, F.X(1), F.Y(0), F.X(1), F.Y(1.06), 'band'); H.text(svg, F.X(1) + 3, F.Y(1.0), 'mean 1', 'lab small', 'start');
 var gh = s('g', {}, svg), curve = s('path', { 'class': 'curve low' }, svg), info = H.text(svg, F.X(4), 22, '', 'lab small', 'end');
 el.appendChild(h('p', { 'class': 'legend' }, '<span class="sw" style="border-top-color:#2f3bff"></span>sample histogram <span class="sw" style="border-top-color:#ea580c"></span>bound shape $e^{-K\\,I(x)}$'));
 H.math(el.lastChild);
 var segBox = H.seg(el, 'Number of pieces K', [1, 10, 100, 1000], K, function (v) { K = v; fill(); });
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = H.playButton('Play K = 1 → 1000'); bar.appendChild(play);
 H.slider(el, 'Distance from the mean $t=$ <b class="v"></b>', 0.1, 1, 0.05, tdev, function (v) { tdev = v; draw(); }, function (v) { return v.toFixed(2); });
 var c = H.cap(el, '');
 async function fill(tk) {
  tk = tk || H.token(); var R = rng(4242 + K), lh = Math.log(0.5); vals = [];
  while (vals.length < S) {
   var t0 = performance.now();
   while (vals.length < S && performance.now() - t0 < 25) { var sum = 0; for (var i = 0; i < K; i++) sum += Math.floor(Math.log(1 - R()) / lh); vals.push(sum / K); }
   draw(); await new Promise(function (r) { setTimeout(r, 0); });
   if (!H.alive(tk, el)) return false;
  }
  return true;
 }
 play.onclick = async function () {
  var tk = H.token();
  for (var i = 0; i < 4; i++) {
   K = [1, 10, 100, 1000][i];
   Array.prototype.forEach.call(segBox.children, function (b, j) { b.setAttribute('aria-pressed', String(j === i)); });
   if (!(await fill(tk))) return; await H.sleep(900); if (!H.alive(tk, el)) return;
  }
 };
 function draw() {
  H.clear(gh);
  var w = K <= 10 ? 0.1 : 0.02, nb = Math.round(4 / w) + 1, cnt = new Array(nb).fill(0);
  vals.forEach(function (v) { var b = Math.round(v / w); if (b < nb) cnt[b]++; });
  var mx = Math.max.apply(null, cnt) || 1;
  cnt.forEach(function (k, b) { if (!k) return; var x = b * w; s('rect', { x: F.X(x - w / 2) + 0.3, y: F.Y(k / mx), width: Math.max(0.8, F.X(w) - F.X(0) - 0.6), height: F.Y(0) - F.Y(k / mx), 'class': 'bar', style: 'opacity:.6' }, gh); });
  curve.setAttribute('d', H.pathOf(function (x) { return Math.exp(-K * I(x)); }, F, [0, 4], yr, 400));
  var mean = 0; vals.forEach(function (v) { mean += v; }); mean /= vals.length || 1;
  var sd = 0; vals.forEach(function (v) { sd += (v - mean) * (v - mean); }); sd = Math.sqrt(sd / Math.max(1, vals.length - 1));
  info.textContent = vals.length + ' averages · spread ' + sd.toFixed(3) + ' (theory √(2/K) = ' + Math.sqrt(2 / K).toFixed(3) + ')';
  var far = vals.filter(function (v) { return Math.abs(v - 1) >= tdev - 1e-12; }).length;
  var bound = Math.min(1, Math.exp(-K * I(1 + tdev)) + (tdev < 1 ? Math.exp(-K * I(1 - tdev)) : Math.pow(2, -K)));
  capSet(c, 'Each piece counts the tails before the first head when tossing a fair coin (mean $1$). A seeded sample of ' + vals.length + ' averages of $K=' + K + '$ pieces. Share at least $' + tdev.toFixed(2) + '$ from the mean: <b>' + (vals.length ? (100 * far / vals.length).toFixed(1) : '0') + '%</b> in the sample; Chernoff’s bound says at most $' + (bound >= 0.001 ? (100 * bound).toFixed(1) + '\\%' : texN(bound, 1)) + '$. The orange curve $e^{-K\,I(x)}$ (drawn at the same height) is the shape of that bound; as $K$ grows it squeezes in. Big deviations are exponentially unlikely in $K$: this is the Bernstein-type idea the paper uses.');
 }
 fill();
};

/* ---------- bignumbers: how large is sufficiently large ---------- */
VIZ['bignumbers'] = function (el) {
 var L = 40, W = 340, HH = 200, xr = [10, 100], yr = [-4, 16];
 function vals(L) {
  var lM = L / 2, T = lM * Math.LN10, lq = L / 4 - 5 * Math.log10(T), x = Math.pow(10, lq);
  return { lM: lM, T: T, lq: lq, x: x, N: x >= 1 ? Math.pow(2, Math.floor(Math.log2(x))) : 0, v: Math.pow(T, -1 / 3), lr: Math.log10(0.8) + L / 4 };
 }
 var a = 10, b = 100; for (var k = 0; k < 60; k++) { var mm = (a + b) / 2; if (vals(mm).lq < 0) a = mm; else b = mm; } var cross = (a + b) / 2;
 var svg = H.svgBox(el, W, HH, 'Size of the block parameter as n grows'), F = H.frame(svg, W, HH - 10, xr, yr, 32);
 H.axes(svg, F, xr, yr, [[10, '10¹⁰'], [40, '10⁴⁰'], [70, '10⁷⁰'], [100, '10¹⁰⁰']], [[-4, '10⁻⁴'], [0, '1'], [8, '10⁸'], [16, '10¹⁶']], 'n', '');
 H.line(svg, F.X(10), F.Y(0), F.X(100), F.Y(0), 'band');
 s('path', { 'class': 'curve', d: H.pathOf(function (L) { return vals(L).lq; }, F, xr, yr, 200) }, svg);
 s('path', { 'class': 'curve low', style: 'stroke-width:1.6', d: H.pathOf(function (L) { var N = vals(L).N; return N ? Math.log10(N) : NaN; }, F, xr, yr, 900) }, svg);
 H.text(svg, F.X(60), F.Y(9.5), '√M / T⁵', 'lab small acc', 'end'); H.text(svg, F.X(78), F.Y(5), 'N (orange steps)', 'lab small alt', 'start');
 H.text(svg, F.X(cross), F.Y(0) + 14, 'N = 1 from here', 'lab small alt', 'start');
 var mk = s('g', {}, svg);
 H.slider(el, '$n=10^{L}$ with $L=$ <b class="v"></b>', 10, 100, 1, L, function (v) { L = Math.round(v); draw(); });
 var tb = h('div'); el.appendChild(tb);
 var c = H.cap(el, '');
 function draw() {
  var v = vals(L);
  H.clear(mk); H.line(mk, F.X(L), F.Y(-4), F.X(L), F.Y(16), 'axis faint'); s('circle', { cx: F.X(L), cy: F.Y(Math.max(-4, Math.min(16, v.lq))), r: 4.5, 'class': 'dot' }, mk);
  tb.innerHTML = '<table class="tbl"><tr><td>$M=\\sqrt n$</td><td>$' + texL(v.lM, 0) + '$</td></tr><tr><td>$T=\\log M$</td><td>$' + v.T.toFixed(1) + '$</td></tr><tr><td>$\\sqrt M/T^5$</td><td>$' + (v.x < 1 ? v.x.toPrecision(2) : texL(v.lq, 2)) + '$</td></tr><tr class="' + (v.N ? '' : 'hi') + '"><td>$N$ (largest power of 2 below it)</td><td>$' + (v.N ? (v.N < 1e6 ? H.num(v.N).replace(/,/g, '{,}') : '2^{' + Math.round(Math.log2(v.N)) + '}') : '0') + '$</td></tr><tr><td>$v=T^{-1/3}$</td><td>$' + v.v.toFixed(3) + '$</td></tr><tr><td>rows $r\\approx0.8\\,n^{1/4}$</td><td>$' + texL(v.lr, 1) + '$</td></tr></table>';
  H.math(tb);
  capSet(c, '$\\sqrt M/T^5$ only passes $1$ near $n\\approx10^{' + cross.toFixed(0) + '}$, so below that $N=0$ and the construction cannot even start. At $n=10^{40}$, $N$ is only $32$. The argument is asymptotic (it needs $N$ and $T$ to keep growing), so it only really gets going around $10^{40}$ and beyond. For comparison, the number of atoms in the observable universe is often estimated at about $10^{80}$. The theorem gives no explicit threshold.');
 }
 draw();
};

/* ---------- limits: a notation trainer ---------- */
VIZ['limits'] = function (el) {
 var W = 340, HH = 200, which = 'sim';
 function hrf(n) { return Math.exp(Math.PI * Math.sqrt(2 * n / 3)) / (4 * Math.sqrt(3) * n); }
 var tailInf = [], A = function (n) { return 0.6 - 0.6 / Math.sqrt(n) + 0.3 * Math.abs(Math.sin(n / 3)); };
 (function () { var m = Infinity; for (var k = 3000; k >= 1; k--) { m = Math.min(m, A(k)); tailInf[k] = m; } })();
 var defs = {
  sim: { name: '∼', min: 1, max: 400, v: 50, xr: [0, 400], yr: [0.4, 1.1], seq: function (n) { return Number(pp(n)) / hrf(n); }, lines: [[1, 'ratio 1']],
   say: function (n, a) { return '$f\\sim g$ means $f(n)/g(n)\\to1$. Here $f=p(n)$ and $g$ is the Hardy–Ramanujan formula: the ratio at $n=' + n + '$ is $' + a.toFixed(4) + '$. Careful: the difference $f-g$ need not be small. Here it is about $' + texN(Math.abs(hrf(n) - Number(pp(n))), 1) + '$.'; } },
  o: { name: 'o(1)', min: 0.3, max: 12, v: 3, step: 0.1, log: true, xr: [0, 12], yr: [0, 1.5], seq: function (n) { return 1 / Math.log(n); }, lines: [[0, '0']],
   say: function (n, a, lg) { return '$o(1)$ means "tends to $0$". Here $1/\\ln n=' + a.toFixed(4) + '$ at $n=' + texL(lg, 1) + '$. It does go to $0$, but slowly: at $n=10^{12}$ it is still $0.036$. In the paper, $o(1)$ errors are like this: they vanish only for huge $n$.'; } },
  O: { name: 'O, ≪', min: 1, max: 200, v: 40, xr: [0, 200], yr: [0, 1.4], seq: function (n) { return Math.abs(Math.sin(n)); }, lines: [[1, 'C = 1']],
   say: function (n, a) { return '$f=O(g)$, also written $f\\ll g$, means $|f(n)|\\le C\\,g(n)$ for some fixed $C$ once $n$ is large. Here $f=\\sqrt n\\,|\\sin n|$ and $g=\\sqrt n$; the plotted ratio $f/g=' + a.toFixed(3) + '$ never passes $C=1$. It never settles and can come close to $0$: that is allowed.'; } },
  asymp: { name: '≍', min: 1, max: 200, v: 40, xr: [0, 200], yr: [0, 3.5], seq: function (n) { return 2 + Math.sin(n); }, lines: [[1, 'c = 1'], [3, 'C = 3']],
   say: function (n, a) { return '$f\\asymp g$ means bounded both ways: $c\\,g\\le f\\le C\\,g$ with fixed $c,C\\gt0$. Here $f=n(2+\\sin n)$ and $g=n$; the ratio $' + a.toFixed(3) + '$ always stays between $1$ and $3$. Same size up to a constant factor.'; } },
  liminf: { name: 'liminf', min: 1, max: 300, v: 20, xr: [0, 300], yr: [0, 1], seq: A, lines: [[0.6, 'liminf 0.6']],
   say: function (n, a) { return '$\\liminf$ is the eventual floor. Take the lowest value from term $n$ onwards (orange steps): here $' + tailInf[n].toFixed(4) + '$. Here $a_n=0.6-0.6/\\sqrt n+0.3|\\sin(n/3)|$. As $n$ grows the floor rises towards $\\liminf a_n=0.6$, even though the sequence keeps wobbling up to about $0.9$. The paper proves $\\liminf$ of the negative share is at least $\\theta$.'; } }
 };
 H.seg(el, 'Choose a notation', Object.keys(defs).map(function (k) { return [k, defs[k].name]; }), which, function (v) { which = v; build(); });
 var box = h('div', { style: 'display:flex;flex-direction:column;gap:10px' }); el.appendChild(box);
 function build() {
  box.innerHTML = '';
  var d = defs[which], svg = H.svgBox(box, W, HH, 'Sequence for the notation ' + d.name), F = H.frame(svg, W, HH - 10, d.xr, d.yr, 30), x = d.v;
  var xt = d.log ? [[0, '1'], [4, '10⁴'], [8, '10⁸'], [12, '10¹²']] : [[d.xr[0], String(d.xr[0])], [d.xr[1] / 2, String(d.xr[1] / 2)], [d.xr[1], String(d.xr[1])]];
  H.axes(svg, F, d.xr, d.yr, xt, [[d.yr[0], String(d.yr[0])], [d.yr[1], String(d.yr[1])]], 'n' + (d.log ? ' (log scale)' : ''), '');
  d.lines.forEach(function (l) { H.line(svg, F.X(d.xr[0]), F.Y(l[0]), F.X(d.xr[1]), F.Y(l[0]), 'band'); H.text(svg, F.X(d.xr[1]), F.Y(l[0]) - 4, l[1], 'lab small acc', 'end'); });
  var arr = [];
  if (d.log) { for (var i = 0; i <= 240; i++) { var lg = 0.3 + 11.7 * i / 240; arr.push([lg, d.seq(Math.pow(10, lg))]); } s('path', { 'class': 'curve', d: pts(arr, F, d.yr) }, svg); }
  else { for (var n = d.min; n <= d.max; n++) s('circle', { cx: F.X(n), cy: F.Y(Math.min(d.yr[1], d.seq(n))), r: d.max > 250 ? 1.3 : 1.8, 'class': 'dot faint' }, svg); }
  if (which === 'liminf') { var st = []; for (n = 1; n <= 300; n++) st.push([n, tailInf[n]]); s('path', { 'class': 'curve low', style: 'stroke-width:1.8', d: pts(st, F, d.yr) }, svg); }
  var mk = s('g', {}, svg), c;
  function draw() {
   H.clear(mk);
   var n = d.log ? Math.pow(10, x) : x, a = d.seq(n), px = d.log ? x : n;
   H.line(mk, F.X(px), F.Y(d.yr[0]), F.X(px), F.Y(d.yr[1]), 'axis faint');
   s('circle', { cx: F.X(px), cy: F.Y(Math.min(d.yr[1], a)), r: 5, 'class': 'dot alt' }, mk);
   capSet(c, d.say(Math.round(n), a, x));
  }
  H.slider(box, d.log ? 'Scrub: $n=10^{x}$, $x=$ <b class="v"></b>' : 'Scrub: $n=$ <b class="v"></b>', d.min, d.max, d.step || 1, x, function (v) { x = d.log ? v : Math.round(v); draw(); }, d.log ? function (v) { return v.toFixed(1); } : null);
  c = H.cap(box, '');
  draw();
 }
 build();
};

/* ---------- epsilon: for every ε there is an N ---------- */
VIZ['epsilon'] = function (el) {
 var eps = 0.03, which = 'wob', W = 340, HH = 220;
 var seqs = {
  wob: { name: '1 + (−1)ⁿ/√n', L: 1, Ltex: '1', a: function (n) { return 1 + (n % 2 ? -1 : 1) / Math.sqrt(n); }, max: 1e6, tex: '1+\\tfrac{(-1)^n}{\\sqrt n}' },
  e: { name: '(1 + 1/n)ⁿ', L: Math.E, Ltex: 'e\\approx2.71828', a: function (n) { return Math.exp(n * Math.log1p(1 / n)); }, max: 1e6, tex: '\\left(1+\\tfrac1n\\right)^n' },
  share: { name: 'window share', L: THETA, Ltex: '\\theta\\approx0.5599', a: function (n) { return winShare(n); }, max: 1000, tex: 'W_n/p(n)' }
 };
 H.seg(el, 'Choose a sequence', Object.keys(seqs).map(function (k) { return [k, seqs[k].name]; }), which, function (v) { which = v; draw(); });
 H.seg(el, 'Choose epsilon', [[0.1, 'ε = 0.1'], [0.03, '0.03'], [0.01, '0.01'], [0.003, '0.003']], eps, function (v) { eps = v; draw(); });
 var holder = h('div'); el.appendChild(holder);
 var c = H.cap(el, '');
 function firstN(q) { /* last n (within range) with |a_n − L| >= ε, plus one */
  var bad = 0, lim = q.max;
  if (q === seqs.wob) return Math.floor(1 / (eps * eps)) + 1; /* |a_n − 1| = 1/√n < ε exactly when n > 1/ε² */
  if (q === seqs.e) lim = 20000; /* e − a_n shrinks steadily, so this range is enough */
  for (var n = 1; n <= lim; n++) if (Math.abs(q.a(n) - q.L) >= eps) { bad = n; if (q === seqs.e && n > 20000) break; }
  return bad + 1;
 }
 function draw() {
  holder.innerHTML = '';
  var q = seqs[which], N = firstN(q), inRange = N <= q.max;
  var top = which === 'share' ? 3 : Math.min(6, Math.max(2, Math.ceil(Math.log10(Math.max(N, 10)) + 1)));
  var xr = [0, top], half = Math.max(5 * eps, 0.02), yr = which === 'share' ? [0.3, 0.66] : [q.L - half, q.L + half];
  var svg = H.svgBox(holder, W, HH, 'Sequence with a band of width epsilon around its limit'), F = H.frame(svg, W, HH - 10, xr, yr, 38);
  s('rect', { x: F.X(0), y: F.Y(q.L + eps), width: F.X(top) - F.X(0), height: F.Y(q.L - eps) - F.Y(q.L + eps), 'class': 'area' }, svg);
  H.axes(svg, F, xr, yr, logTicks(0, top), (which === 'share' ? [[0.3, '0.30'], [THETA, '0.56'], [0.66, '0.66']] : [[q.L - half, (q.L - half).toFixed(2)], [q.L, q.L.toFixed(2)], [q.L + half, (q.L + half).toFixed(2)]]), 'n (log scale)', '');
  H.line(svg, F.X(0), F.Y(q.L), F.X(top), F.Y(q.L), 'band');
  var ns = []; for (var n = 1; n <= Math.min(300, Math.pow(10, top)); n++) ns.push(n);
  for (var i = 0; i <= 260; i++) { var m = Math.round(Math.pow(10, 2.48 + (top - 2.48) * i / 260)); if (m > 300 && m < Math.pow(10, top)) { ns.push(m); ns.push(m + 1); } }
  ns.forEach(function (n) {
   var a = q.a(n), inside = Math.abs(a - q.L) < eps, y = Math.max(yr[0], Math.min(yr[1], a));
   s('circle', { cx: F.X(Math.log10(n)), cy: F.Y(y), r: 1.6, 'class': inside ? 'dot' : 'dot alt' }, svg);
  });
  if (inRange) { var xN = F.X(Math.log10(N)); H.line(svg, xN, F.Y(yr[0]), xN, F.Y(yr[1]), 'axis'); H.text(svg, xN + 3, F.Y(yr[1]) + 10, 'N = ' + H.num(N), 'lab small', 'start'); }
  capSet(c, 'Sequence $a_n=' + q.tex + '$, limit $L=' + q.Ltex + '$. Shaded: the band $L\\pm\\varepsilon$ with $\\varepsilon=' + eps + '$ (the picture zooms in as $\\varepsilon$ shrinks, except for the share). Orange points are outside it. ' +
   (inRange ? 'From $N=' + H.num(N).replace(/,/g, '{,}') + '$ on, every term is inside' + (which === 'share' ? ' (checked up to $n=1000$)' : '') + '. That is what "$a_n\\to L$" means: <b>for every</b> $\\varepsilon\\gt0$, however small, <b>there is</b> an $N$ after which the sequence stays within $\\varepsilon$. "Eventually" and "for sufficiently large $n$" mean exactly this.' :
   'At $n=1000$ the share is still more than $\\varepsilon$ away from $\\theta$. The paper proves an $N$ exists for every $\\varepsilon$, but does not say what it is: it could be astronomically large.'));
 }
 draw();
};
});

/* OPAC-038 reader: pictures for the analysis sections (constant terms, circles, scales,
   random matrices, Laplace, contraction, centre, chord, cosines, exterior). */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, TAU = 2 * Math.PI;
/* seeded random numbers (mulberry32) and Gaussians, so every sample is reproducible */
function rng(seed) { var a = seed >>> 0; return function () { a = (a + 0x6D2B79F5) >>> 0; var t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
function gauss(r) { var u = r() || 1e-12, v = r(); return Math.sqrt(-2 * Math.log(u)) * Math.cos(TAU * v); }
function wrap(x) { x = (x + Math.PI) % TAU; if (x < 0) x += TAU; return x - Math.PI; }
function vbar(el) { var b = h('div', { 'class': 'vbar' }); el.appendChild(b); return b; }
function btn(bar, label) { var b = h('button', { type: 'button', 'class': 'btn' }, label); bar.appendChild(b); return b; }
function capm(el, html) { var c = H.cap(el, html); H.math(c); return c; }
function setCap(c, html) { c.innerHTML = html; H.math(c); }
/* pointer position in svg user units (null where the browser cannot tell) */
function svgXY(svg, ev) {
 if (!svg.getScreenCTM || !svg.createSVGPoint) return null;
 var m = svg.getScreenCTM(); if (!m) return null;
 var p = svg.createSVGPoint(); p.x = ev.clientX; p.y = ev.clientY; p = p.matrixTransform(m.inverse());
 return [p.x, p.y];
}
function dragOn(svg, fn) {
 var down = false;
 svg.style.touchAction = 'none';
 svg.addEventListener('pointerdown', function (e) { var p = svgXY(svg, e); if (!p) return; down = true; if (svg.setPointerCapture) try { svg.setPointerCapture(e.pointerId); } catch (x) {} fn(p, true); });
 svg.addEventListener('pointermove', function (e) { if (!down) return; var p = svgXY(svg, e); if (p) fn(p, false); });
 ['pointerup', 'pointercancel', 'pointerleave'].forEach(function (k) { svg.addEventListener(k, function () { down = false; }); });
}
function pw(l10, d) { /* 10^l10 as TeX, decimal when moderate */
 if (l10 > -3.5) return H.fmt(Math.pow(10, l10), d == null ? 3 : d).replace('−', '-');
 return '10^{' + (l10).toFixed(1) + '}';
}

/* ---------- consterm: the constant term is the average round the circle ---------- */
VIZ['consterm'] = function (el) {
 var P = {
  a: { name: 'z+2+\\tfrac1z', c: [[1, 1], [0, 2], [-1, 1]] },
  b: { name: 'z^2-3+\\tfrac4z', c: [[2, 1], [0, -3], [-1, 4]] },
  c: { name: '(1-z)(1-\\tfrac1z)=2-z-\\tfrac1z', c: [[0, 2], [1, -1], [-1, -1]] }
 };
 var key = 'a', laps = 3, run = 24, dur = 30, film;
 H.seg(el, 'Which Laurent polynomial', [['a', 'z + 2 + 1/z'], ['b', 'z² − 3 + 4/z'], ['c', '(1 − z)(1 − 1/z)']], key, function (v) { key = v; film.state.build(); film.seek(film.state.t); });
 function re(th) { return P[key].c.reduce(function (a, t) { return a + t[1] * Math.cos(t[0] * th); }, 0); }
 function im(th) { return P[key].c.reduce(function (a, t) { return a + t[1] * Math.sin(t[0] * th); }, 0); }
 function ct() { var v = 0; P[key].c.forEach(function (t) { if (t[0] === 0) v += t[1]; }); return v; }
 function avg(th) { if (th < 1e-9) return re(0); return P[key].c.reduce(function (a, t) { return a + (t[0] === 0 ? t[1] : t[1] * Math.sin(t[0] * th) / (t[0] * th)); }, 0); }
 film = H.film(el, { w: 340, h: 250, dur: dur, label: 'A point goes round the unit circle while the running average of f(z) settles on the constant term',
  intro: 'Press play. A point will walk round the unit circle three times.',
  caps: [[0, 'A point $z=e^{i\\theta}$ walks round the unit circle. The blue trace is the real part of $f(z)$ at each moment.'],
   [4, 'The orange line is the <b>average of everything seen so far</b>. At first it wobbles a lot.'],
   [8.5, 'After one full lap the average is <b>exactly</b> the constant term. Each $z^k$ with $k\\ne0$ is $\\cos k\\theta+i\\sin k\\theta$: over a lap it spends as long above zero as below, so it averages to $0$.'],
   [15, 'More laps: in between full laps the wobble gets smaller and smaller. Only the constant term survives.'],
   [24, 'This is how the paper turns a constant term into an integral round circles: $\\operatorname{CT}G=\\int G\\,\\frac{d\\theta}{2\\pi}$. Try the other polynomials above.']],
  setup: function (svg) {
   var st = { t: 0 }, cx = 58, cy = 62, r = 42;
   s('circle', { cx: cx, cy: cy, r: r, 'class': 'ring' }, svg);
   H.line(svg, cx - r - 8, cy, cx + r + 8, cy, 'axis faint'); H.line(svg, cx, cy - r - 8, cx, cy + r + 8, 'axis faint');
   H.text(svg, cx + r + 6, cy + 14, '1', 'lab small');
   st.arm = H.line(svg, cx, cy, cx + r, cy, 'band');
   st.dot = s('circle', { cx: cx + r, cy: cy, r: 6, 'class': 'dot' }, svg);
   H.text(svg, 120, 118, 'z = e^(iθ) goes round the unit circle', 'lab small', 'start');
   st.ftxt = H.text(svg, 120, 30, '', 'lab', 'start');
   st.vtxt = H.text(svg, 120, 52, '', 'lab', 'start');
   st.atxt = H.text(svg, 120, 76, '', 'mid', 'start');
   st.ctxt = H.text(svg, 120, 98, '', 'lab acc', 'start');
   st.plot = s('g', {}, svg);
   st.build = function () {
    H.clear(st.plot);
    var lo = Infinity, hi = -Infinity;
    for (var i = 0; i <= 400; i++) { var v = re(TAU * i / 400); lo = Math.min(lo, v); hi = Math.max(hi, v); }
    lo = Math.floor(lo - 0.5); hi = Math.ceil(hi + 0.5);
    st.xr = [0, laps * TAU]; st.yr = [lo, hi];
    st.F = { X: function (x) { return 30 + x / (laps * TAU) * 300; }, Y: function (y) { return 238 - (y - lo) / (hi - lo) * 110; } };
    H.line(st.plot, 30, st.F.Y(0), 330, st.F.Y(0), 'axis faint');
    H.line(st.plot, 30, 238, 30, 128, 'axis');
    [lo, 0, hi].forEach(function (y) { H.text(st.plot, 26, st.F.Y(y) + 4, H.num(y), 'lab small', 'end'); });
    for (var k = 1; k <= laps; k++) { H.line(st.plot, st.F.X(k * TAU), 128, st.F.X(k * TAU), 238, 'band'); H.text(st.plot, st.F.X(k * TAU) - 3, 138, 'lap ' + k, 'lab small', 'end'); }
    H.line(st.plot, 30, st.F.Y(ct()), 330, st.F.Y(ct()), 'curve ghost');
    st.tr = s('path', { 'class': 'curve' }, st.plot);
    st.av = s('path', { 'class': 'curve low' }, st.plot);
    st.ftxt.textContent = 'f(z) = ' + { a: 'z + 2 + 1/z', b: 'z² − 3 + 4/z', c: '2 − z − 1/z' }[key];
    st.ctxt.textContent = 'constant term = ' + H.num(ct());
   };
   st.build(); return st;
  },
  draw: function (st, t) {
   st.t = t;
   var th = laps * TAU * Math.min(1, t / run), cx = 58, cy = 62, r = 42;
   var px = cx + r * Math.cos(th), py = cy - r * Math.sin(th);
   st.dot.setAttribute('cx', px); st.dot.setAttribute('cy', py); st.arm.setAttribute('x2', px); st.arm.setAttribute('y2', py);
   var F = st.F, d1 = '', d2 = '', n = Math.max(2, Math.round(600 * th / (laps * TAU)));
   for (var i = 0; i <= n; i++) { var x = th * i / n; d1 += (i ? 'L' : 'M') + F.X(x).toFixed(1) + ' ' + F.Y(re(x)).toFixed(1); d2 += (i ? 'L' : 'M') + F.X(x).toFixed(1) + ' ' + F.Y(avg(x)).toFixed(1); }
   st.tr.setAttribute('d', d1); st.av.setAttribute('d', d2);
   var reV = re(th), imV = im(th);
   st.vtxt.textContent = 'now: ' + H.num(reV, 2) + (imV < 0 ? ' − ' : ' + ') + Math.abs(imV).toFixed(2) + 'i';
   st.atxt.textContent = 'average so far: ' + H.num(avg(th), 3);
  }
 });
};

/* ---------- circles: nodes on concentric circles and the complex shift ---------- */
VIZ['circles'] = function (el) {
 var cx = 150, cy = 128, P = 0.55, rad = [100, 80, 62, 45], tau = [0.05, 0.08, 0.12, 0.18], Rw = 2.4;
 var r = rng(38), pts = [];
 [10, 5, 4, 3].forEach(function (n, l) { for (var i = 0; i < n; i++) { var x = Math.max(-2, Math.min(2, gauss(r) * 0.8)); pts.push({ l: l, x: x, th: P + tau[l] * x, ex: false }); } });
 pts.push({ l: 0, x: 0, th: P + 1.9, ex: true }); pts.push({ l: 2, x: 0, th: P - 1.5, ex: true }); pts.push({ l: 3, x: 0, th: P + 2.7, ex: true });
 function disp(p) { if (p.ex) return [0, 0]; var x = p.x; return [tau[p.l] * 0.35 * x, 0.11 * (1 - x * x / 4)]; } /* [real part, imaginary part], exaggerated */
 H.film(el, { w: 340, h: 250, dur: 27, label: 'Points on concentric circles near a common angle P, moved by a complex shift',
  caps: [[0, 'Each block of the row gets its own circle. The top block sits on the unit circle; later blocks sit on smaller circles of radius $e^{-d_l}$. (Sizes are schematic.)'],
   [5, 'For a typical column the top points $z_i=e^{i\\theta_i}$ crowd round one angle $P$. Later blocks spread a little more, still near $P$. The shaded arcs are the windows of width about $R\\tau_l$.'],
   [10, 'Now the contour moves: each angle $\\theta_i$ becomes $\\theta_i+\\Delta_i$ with $\\Delta_i$ <b>complex</b>. The real part turns the point; the imaginary part changes its distance from the centre (exaggerated here). Grey rings show where they started.'],
   [17, 'Lemma 6 says such a move does not change the constant term. So the paper may pick whichever $\\Delta$ makes the integral easiest to estimate.'],
   [21, 'Points far from $P$ (orange) are <b>exceptional</b>. They are not moved. Sections 9 to 12 show they cost so much that, all together, they hardly matter.']],
  setup: function (svg) {
   var st = {};
   rad.forEach(function (R, l) { s('circle', { cx: cx, cy: cy, r: R, 'class': 'ring' }, svg); });
   H.text(svg, cx + rad[0] + 4, cy - 2, 'radius 1', 'lab small', 'start');
   H.text(svg, cx, cy + rad[3] - 8, 'radius e^(−d₃)', 'lab small');
   st.win = s('g', { opacity: 0 }, svg);
   rad.forEach(function (R, l) {
    var a0 = P - Rw * tau[l] - 0.03, a1 = P + Rw * tau[l] + 0.03;
    s('path', { d: 'M' + (cx + R * Math.cos(a0)) + ' ' + (cy - R * Math.sin(a0)) + 'A' + R + ' ' + R + ' 0 0 0 ' + (cx + R * Math.cos(a1)) + ' ' + (cy - R * Math.sin(a1)), fill: 'none', stroke: '#dbeafe', 'stroke-width': 12, 'stroke-linecap': 'round' }, st.win);
   });
   H.line(svg, cx, cy, cx + 118 * Math.cos(P), cy - 118 * Math.sin(P), 'band');
   H.text(svg, cx + 124 * Math.cos(P), cy - 124 * Math.sin(P), 'P', 'lab acc', 'middle');
   st.ghost = s('g', { opacity: 0 }, svg); st.g = s('g', {}, svg);
   st.dots = pts.map(function (p) {
    s('circle', { cx: cx + rad[p.l] * Math.cos(p.th), cy: cy - rad[p.l] * Math.sin(p.th), r: 4, 'class': 'ring' }, st.ghost);
    return s('circle', { r: 4.5, 'class': 'dot' }, st.g);
   });
   st.lab = H.text(svg, 12, 240, '', 'lab small', 'start');
   return st;
  },
  draw: function (st, t) {
   var a = H.phase(t, 10.5, 15), show = H.phase(t, 0, 4), ex = H.phase(t, 21, 23);
   st.win.setAttribute('opacity', H.phase(t, 5, 7).toFixed(2));
   st.ghost.setAttribute('opacity', (a * 0.9).toFixed(2));
   pts.forEach(function (p, i) {
    var d = disp(p), R = rad[p.l] * Math.exp(-d[1] * a * 1.6), th = p.th + d[0] * a;
    var c = st.dots[i];
    c.setAttribute('cx', cx + R * Math.cos(th)); c.setAttribute('cy', cy - R * Math.sin(th));
    c.setAttribute('class', p.ex && ex > 0.5 ? 'dot alt' : 'dot');
    c.setAttribute('r', p.ex && ex > 0.5 ? 6 : 4.5);
    c.setAttribute('opacity', (p.l === 0 ? 1 : show).toFixed(2));
   });
   st.lab.textContent = a > 0.01 ? 'z = exp(−d + i(θ + Δ)), Δ complex' : 'z = exp(−d + iθ), θ real';
  }
 });
};

/* ---------- scales: the ladder of scales on a logarithmic ruler ---------- */
VIZ['scales'] = function (el) {
 var L = 4, lgM = 12;
 var svg = H.svgBox(el, 340, 170, 'Logarithmic ruler with the depths d_l and widths tau_l');
 var g = s('g', {}, svg);
 var sl = H.slider(el, '$M=10^{k}$ with $k=$ <b class="v"></b>', 3, 200, 1, lgM, function (v) { lgM = v; draw(); });
 var c = H.cap(el, '');
 function draw() {
  H.clear(g);
  var lnM = lgM * Math.LN10, T = lnM, q = Math.log(T) / lnM; /* log_M T */
  var dl = [], tl = [-1 - 5 * q];
  for (var l = 1; l <= L; l++) { dl.push(-2 / 3 + l / (3 * (L + 1))); tl.push(dl[l - 1] - q); }
  var x0 = Math.min(-1.12, tl[0] - 0.08), X = function (e) { return 20 + (e - x0) / (0 - x0) * 300; };
  H.line(g, 20, 88, 320, 88, 'axis');
  [[-1, 'M⁻¹'], [-2 / 3, 'M^(−2/3)'], [-1 / 3, 'M^(−1/3)'], [0, '1']].forEach(function (k) { H.line(g, X(k[0]), 22, X(k[0]), 146, 'band'); H.line(g, X(k[0]), 82, X(k[0]), 94, 'axis'); H.text(g, X(k[0]), 16, k[1], 'lab small'); });
  H.text(g, 20, 164, 'depths d_l (above the ruler), widths τ_l (below); log scale', 'lab small', 'start');
  dl.forEach(function (e, i) { var x = X(e); s('circle', { cx: x, cy: 70, r: 5, 'class': 'dot' }, g); H.line(g, x, 75, x, 88, 'axis faint'); H.text(g, x, 56 - (i % 2) * 14, 'd' + '₁₂₃₄'[i], 'lab acc'); });
  tl.forEach(function (e, i) { var x = X(e); s('circle', { cx: x, cy: 108, r: 5, 'class': 'dot alt' }, g); H.line(g, x, 88, x, 103, 'axis faint'); H.text(g, x, 128 + (i % 2) * 12, 'τ' + '₀₁₂₃₄'[i], 'lab alt'); });
  /* the rule of thumb: each scale is negligible against the next */
  var rl = -lgM / (3 * (L + 1)), lt = Math.log10(T), cross = [1, 2, 3].map(function (A) { for (var k = 3; k <= 2000; k++) { if (-k / 15 < -A * Math.log10(k * Math.LN10)) return k; } return null; });
  var smaller = [1, 2, 3].filter(function (A) { return rl < -A * lt; });
  setCap(c, '$T=\\log M\\approx' + H.fmt(T, 1) + '$. With $L=4$ blocks the depths are $d_l=M^{-2/3+l/15}$, so each depth is the next one times $d_{l-1}/d_l=M^{-1/15}\\approx' + pw(rl) + '$. Compare $1/T\\approx' + pw(-lt) + '$, $1/T^2\\approx' + pw(-2 * lt) + '$, $1/T^3\\approx' + pw(-3 * lt) + '$.<br>' +
   (smaller.length ? 'At this $M$ the ratio is already below $1/T^{' + smaller[smaller.length - 1] + '}$. ' : 'At this $M$ the ratio is still bigger than $1/T$. ') +
   'It drops below $1/T$ from about $M=10^{' + cross[0] + '}$, below $1/T^2$ from $10^{' + cross[1] + '}$, below $1/T^3$ from $10^{' + cross[2] + '}$: eventually smaller than <b>any</b> fixed power of $1/\\log M$. The paper calls such ratios negligible and writes $d_g/d_l=\\mathcal E_T$ for $g\\lt l$.<br>' +
   'Widths $\\tau_l=d_l\\sigma_l$ sit a little below each depth; here $\\sigma_l=1/T$ and $\\tau_0=T^{-5}/M$ are illustrative choices. As $M$ grows the powers of $T$ shrink on this ruler and only the powers of $M$ remain. In the paper $L$ also grows slowly with $M$, and the same comparison still wins.');
 }
 draw();
};

/* ---------- gue: Metropolis sampler for the GUE-type density ---------- */
VIZ['gue'] = function (el) {
 var p = 20, rep = true, x = [], hist, total, sweeps, acc, tries, R, nb = 32, lo = -2.8, hi = 2.8;
 H.seg(el, 'Number of points', [[5, 'p = 5'], [20, 'p = 20'], [60, 'p = 60']], p, function (v) { p = v; reset(); });
 var svg = H.svgBox(el, 340, 220, 'Points on a line and their histogram compared with the semicircle');
 var g = s('g', {}, svg);
 var bar = vbar(el), play = H.playButton('Run 300 sweeps'); bar.appendChild(play);
 var tog = h('button', { type: 'button', 'class': 'btn', 'aria-pressed': 'true' }, 'Repulsion on'); bar.appendChild(tog);
 var rst = btn(bar, 'Reset');
 var c = H.cap(el, '');
 function reset() { H.token(); R = rng(1000 + p); x = []; for (var i = 0; i < p; i++) x.push(gauss(R) * 0.12); hist = new Array(nb).fill(0); total = 0; sweeps = 0; acc = 0; tries = 0; draw(); }
 function sweep() {
  var N = p, st = 0.6 / Math.sqrt(p);
  for (var i = 0; i < p; i++) {
   var xo = x[i], y = xo + st * gauss(R), la = -N / 2 * (y * y - xo * xo);
   if (rep) for (var j = 0; j < p; j++) if (j !== i) la += 2 * Math.log(Math.abs(y - x[j]) / Math.abs(xo - x[j]));
   tries++; if (Math.log(R() || 1e-300) < la) { x[i] = y; acc++; }
  }
  sweeps++;
  if (sweeps > 20) { x.forEach(function (v) { var b = Math.floor((v - lo) / (hi - lo) * nb); if (b >= 0 && b < nb) hist[b]++; }); total += p; }
 }
 function semi(t) { return Math.abs(t) < 2 ? Math.sqrt(4 - t * t) / TAU : 0; }
 function draw() {
  H.clear(g);
  var F = { X: function (t) { return 24 + (t - lo) / (hi - lo) * 300; } };
  H.line(g, 24, 30, 324, 30, 'axis faint');
  [-2, 0, 2].forEach(function (t) { H.line(g, F.X(t), 25, F.X(t), 35, 'axis faint'); });
  H.text(g, 24, 16, 'current points (one sample)', 'lab small', 'start');
  x.forEach(function (v) { if (v > lo && v < hi) s('circle', { cx: F.X(v), cy: 30, r: 3.5, 'class': rep ? 'dot' : 'dot alt', opacity: 0.8 }, g); });
  var bw = (hi - lo) / nb, dens = hist.map(function (k) { return total ? k / (total * bw) : 0; });
  var gpk = rep ? 0 : Math.sqrt(p / TAU), top = Math.max(0.42, Math.max.apply(null, dens) * 1.05, Math.min(gpk * 1.05, 3.4));
  var Y = function (v) { return 200 - v / top * 140; };
  dens.forEach(function (d, b) { var y = Y(Math.min(d, top)); s('rect', { x: F.X(lo + b * bw) + 0.5, y: y, width: 300 / nb - 1, height: 200 - y, 'class': rep ? 'bar faint' : 'bar alt', opacity: rep ? 1 : 0.45 }, g); });
  H.line(g, 24, 200, 324, 200, 'axis');
  [-2, -1, 0, 1, 2].forEach(function (t) { H.text(g, F.X(t), 214, H.num(t), 'lab small'); });
  var d = ''; for (var i = 0; i <= 300; i++) { var t = lo + (hi - lo) * i / 300; d += (i ? 'L' : 'M') + F.X(t).toFixed(1) + ' ' + Y(semi(t)).toFixed(1); }
  s('path', { d: d, 'class': 'curve' }, g);
  if (!rep) { var d2 = ''; for (i = 0; i <= 300; i++) { t = lo + (hi - lo) * i / 300; d2 += (i ? 'L' : 'M') + F.X(t).toFixed(1) + ' ' + Y(Math.min(top * 1.02, Math.sqrt(p / TAU) * Math.exp(-p * t * t / 2))).toFixed(1); } s('path', { d: d2, 'class': 'curve low' }, g); }
  H.text(g, 320, 58, 'blue curve: semicircle (1/2π)√(4 − x²)', 'lab small acc', 'end');
  if (!rep) H.text(g, 320, 72, 'orange curve: Gaussian, spread 1/√p', 'lab small alt', 'end');
  var inside = 0; hist.forEach(function (k, b) { var mid = lo + (b + 0.5) * bw; if (Math.abs(mid) < 2) inside += k; });
  setCap(c, (sweeps ? 'A seeded sample: ' + sweeps + ' sweeps of a Metropolis random walk, histogram of ' + total.toLocaleString('en-AU') + ' recorded positions (after 20 warm-up sweeps), ' + (tries ? Math.round(100 * acc / tries) : 0) + '% of moves accepted. ' : 'The points start squeezed near $0$. Press run. ') +
   (rep ? 'The factor $\\prod_{i\\lt j}(x_i-x_j)^2$ makes points <b>repel</b>: they spread out to fill $[-2,2]$ and the histogram follows Wigner\'s semicircle, better as $p$ grows.' + (total ? ' Share recorded inside $[-2,2]$: ' + Math.round(100 * inside / total) + '%.' : '')
       : 'Repulsion off: each point is an independent Gaussian with weight $e^{-px^2/2}$, so they bunch near $0$ with spread $1/\\sqrt p$. The repulsion is what pushes them out to $\\pm2$.') +
   ' The paper uses this density, with $p=N$ points per block, as its reference model.');
 }
 play.onclick = async function () {
  var tk = H.token(), per = p >= 60 ? 4 : p >= 20 ? 8 : 20;
  for (var k = 0; k < 300; k += per) { for (var j = 0; j < per; j++) sweep(); draw(); await H.sleep(30); if (!H.alive(tk, el)) return; }
 };
 tog.onclick = function () { rep = !rep; tog.setAttribute('aria-pressed', String(rep)); tog.textContent = rep ? 'Repulsion on' : 'Repulsion off'; reset(); };
 rst.onclick = reset;
 reset();
};

/* ---------- laplace: e^{N f} piles up at the top and becomes a bell ---------- */
VIZ['laplace'] = function (el) {
 var fs = { cos: { f: function (x) { return Math.cos(x) - 1; }, w: [-Math.PI, Math.PI], t: 'f(x) = cos x − 1' }, cub: { f: function (x) { return -x * x / 2 + x * x * x / 6; }, w: [-2.5, 2], t: 'f(x) = −x²/2 + x³/6' } };
 var key = 'cub', N = 10, zoom = false;
 H.seg(el, 'Which function', [['cos', 'cos x − 1'], ['cub', '−x²/2 + x³/6']], key, function (v) { key = v; draw(); });
 var svg = H.svgBox(el, 340, 210, 'The normalised curve e to the N f and its Gaussian approximation');
 var g = s('g', {}, svg);
 var sl = H.slider(el, 'Size $N=$ <b class="v"></b>', 0, 100, 1, 39, function (v) { N = Math.round(Math.exp(v / 100 * Math.log(400))); draw(); }, function (v) { return String(Math.round(Math.exp(v / 100 * Math.log(400)))); });
 N = Math.round(Math.exp(0.39 * Math.log(400)));
 H.seg(el, 'Window', [[false, 'Fixed window'], [true, 'Zoom with N']], zoom, function (v) { zoom = v; draw(); });
 var c = H.cap(el, '');
 function draw() {
  H.clear(g);
  var F0 = fs[key], f = F0.f, w = F0.w, n = 3000, dx = (w[1] - w[0]) / n, Z = 0, i, xs = [], ps = [];
  for (i = 0; i <= n; i++) { var x = w[0] + i * dx, v = Math.exp(N * f(x)); xs.push(x); ps.push(v); Z += (i === 0 || i === n ? 0.5 : 1) * v * dx; }
  var gd = function (t) { return Math.sqrt(N / TAU) * Math.exp(-N * t * t / 2); };
  var tv = 0, gin = 0; for (i = 0; i <= n; i++) { var wt = (i === 0 || i === n ? 0.5 : 1) * dx; tv += Math.abs(ps[i] / Z - gd(xs[i])) * wt; gin += gd(xs[i]) * wt; }
  tv = 0.5 * (tv + Math.max(0, 1 - gin));
  var xr = zoom ? [Math.max(w[0], -4.5 / Math.sqrt(N)), Math.min(w[1], 4.5 / Math.sqrt(N))] : w;
  var top = 0; for (i = 0; i <= n; i++) if (xs[i] >= xr[0] && xs[i] <= xr[1]) top = Math.max(top, ps[i] / Z, gd(xs[i]));
  top *= 1.12;
  var F = H.frame(svg, 340, 210, xr, [0, top], 30);
  var ticks = zoom ? [[xr[0], H.fmt(xr[0], 2)], [0, '0'], [xr[1], H.fmt(xr[1], 2)]] : [[w[0], H.fmt(w[0], 2)], [0, '0'], [w[1], H.fmt(w[1], 2)]];
  H.axes(g, F, xr, [0, top], ticks, [[0, '0'], [top / 1.12, H.fmt(top / 1.12, 2)]], '', '');
  s('path', { d: H.pathOf(function (t) { return Math.exp(N * f(t)) / Z; }, F, xr, [0, top], 400), 'class': 'curve' }, g);
  s('path', { d: H.pathOf(gd, F, xr, [0, top], 400), 'class': 'curve low' }, g);
  H.text(g, 336, 24, F0.t, 'lab small', 'end');
  H.text(g, 336, 38, 'blue: e^(N f(x)), scaled to area 1', 'lab small acc', 'end');
  H.text(g, 336, 52, 'orange: bell from f(x) ≈ −x²/2', 'lab small alt', 'end');
  setCap(c, 'With $N=' + N + '$ the two curves differ in <b>' + H.fmt(100 * tv, 1) + '%</b> of their area. As $N$ grows, almost all the mass piles up at the top of $f$ (at $x=0$), within about $1/\\sqrt N$ of it, and there only the quadratic part $f(x)\\approx-x^2/2$ matters. So the bell fits better and better.' + (key === 'cub' ? ' The lopsided cubic needs larger $N$ before the bell fits.' : '') + ' This is <b>Laplace\'s method</b>. The paper\'s saddle-point analysis rests on the same idea: near the best point a huge exponent makes the integrand look Gaussian.');
 }
 draw();
};

/* ---------- contraction: a map that halves distances has one fixed point ---------- */
VIZ['contraction'] = function (el) {
 var A = 0.45, rot = 1.1, eps = 0.04, cvec = [0.35, -0.2], ball = 1, K = 8;
 function phi(u) { var a = A * (Math.cos(rot) * u[0] - Math.sin(rot) * u[1]), b = A * (Math.sin(rot) * u[0] + Math.cos(rot) * u[1]); return [cvec[0] + a + eps * Math.sin(u[1]), cvec[1] + b + eps * Math.sin(u[0])]; }
 var fix = [0, 0]; for (var i = 0; i < 200; i++) fix = phi(fix);
 var presets = [[-1.8, 1.6], [1.9, 1.7], [-1.6, -1.8], [1.7, -1.5]], pi = 0, start = presets[0].slice(), film;
 var X = function (v) { return 112 + v * 48; }, Y = function (v) { return 118 - v * 48; };
 function dist(a, b) { return Math.hypot(a[0] - b[0], a[1] - b[1]); }
 function orbit() { var o = [start.slice()]; for (var k = 0; k < K; k++) o.push(phi(o[k])); return o; }
 film = H.film(el, { w: 340, h: 236, dur: 26, label: 'Iterates of a contraction map spiralling into the fixed point',
  intro: 'Press play, or drag in the square to choose a starting point.',
  caps: [[0, 'Drag in the square to place the blue start point. The map $\\Phi$ squeezes every distance by at least half: $|\\Phi(u)-\\Phi(v)|\\le\\frac12|u-v|$.'],
   [2, 'Apply $\\Phi$ again and again. Each jump is at most half as long as the one before.'],
   [9, 'The bars on the right are the distances to the fixed point $u^*$. Each is at most half the previous one, so after $k$ steps the distance is at most $2^{-k}$ times the start.'],
   [17, 'The dashed circle is a ball of radius $\\varepsilon$ round $0$. Since $\\Phi(0)$ is small and $\\Phi$ halves distances, $\\Phi$ maps the ball <b>inside itself</b> (shaded).'],
   [21.5, 'Section 6 does the same on a space of holomorphic functions $u_l$: its map has Lipschitz constant below $\\frac12$ on a ball of radius $\\epsilon$, so it has exactly one fixed point there. That fixed point is the displacement the paper uses.']],
  setup: function (svg) {
   var st = {};
   s('rect', { x: 4, y: 10, width: 216, height: 216, rx: 10, fill: '#fff', stroke: '#e5e7eb' }, svg);
   H.line(svg, X(-2.2), Y(0), X(2.2), Y(0), 'axis faint'); H.line(svg, X(0), Y(-2.2), X(0), Y(2.2), 'axis faint');
   s('circle', { cx: X(0), cy: Y(0), r: ball * 48, 'class': 'band', fill: 'none' }, svg);
   H.text(svg, X(0) - 6, Y(-ball) + 14, 'ball, radius ε', 'lab small', 'end');
   var d = ''; for (var k = 0; k <= 120; k++) { var q = phi([ball * Math.cos(TAU * k / 120), ball * Math.sin(TAU * k / 120)]); d += (k ? 'L' : 'M') + X(q[0]).toFixed(1) + ' ' + Y(q[1]).toFixed(1); }
   st.img = s('path', { d: d + 'Z', 'class': 'area alt' }, svg); st.img.style.opacity = '0';
   s('circle', { cx: X(fix[0]), cy: Y(fix[1]), r: 5, fill: '#111216' }, svg);
   H.text(svg, X(fix[0]) + 8, Y(fix[1]) - 6, 'u*', 'lab', 'start');
   st.path = s('g', {}, svg); st.bars = s('g', {}, svg);
   H.text(svg, 282, 22, 'distance to u*', 'lab small');
   H.line(svg, 232, 200, 334, 200, 'axis');
   st.rt = H.text(svg, 282, 226, '', 'lab small');
   dragOn(svg, function (p) { if (p[0] > 220) return; start = [Math.max(-2.2, Math.min(2.2, (p[0] - 112) / 48)), Math.max(-2.2, Math.min(2.2, (118 - p[1]) / 48))]; film.seek(st.t || 0); });
   return st;
  },
  draw: function (st, t) {
   st.t = t;
   var o = orbit(), shown = Math.max(0, Math.min(K, Math.floor((t - 2) / 2.2) + 1));
   if (t < 2) shown = 0;
   H.clear(st.path); H.clear(st.bars);
   for (var k = 0; k < shown; k++) H.line(st.path, X(o[k][0]), Y(o[k][1]), X(o[k + 1][0]), Y(o[k + 1][1]), 'edge');
   o.forEach(function (q, k) { if (k <= shown) s('circle', { cx: X(q[0]), cy: Y(q[1]), r: k ? 4 : 7, 'class': k ? 'dot faint' : 'dot' }, st.path); });
   var d0 = dist(o[0], fix) || 1, worst = 0;
   for (k = 0; k <= shown; k++) {
    var dk = dist(o[k], fix), hgt = 160 * dk / d0;
    s('rect', { x: 236 + k * 11, y: 200 - hgt, width: 8, height: Math.max(0.5, hgt), 'class': 'bar' }, st.bars);
    if (k) worst = Math.max(worst, dk / dist(o[k - 1], fix));
   }
   st.rt.textContent = shown ? 'max ratio ' + worst.toFixed(2) : 'step 0';
   st.img.style.opacity = (0.25 * H.phase(t, 17, 19)).toFixed(3);
  }
 });
 var bar = vbar(el), b = btn(bar, 'Another start');
 b.onclick = function () { pi = (pi + 1) % presets.length; start = presets[pi].slice(); film.seek(film.state.t || 0); };
 capm(el, 'The map in this picture is $\\Phi(u)=c+0.45\\,(\\text{rotation of }u)+0.04\\,(\\sin u_2,\\sin u_1)$. Its Lipschitz constant is at most $0.45+0.04=0.49\\lt\\frac12$, and $|\\Phi(0)|=|c|\\approx' + H.fmt(Math.hypot(cvec[0], cvec[1]), 2) + '$, so it sends the ball of radius $1$ into itself.');
};

/* ---------- centre: choosing P_b by the balance equation ---------- */
VIZ['centre'] = function (el) {
 var N = 20, b = 0.8, c0 = 0.9, mode = 'narrow', th = [], sel = 18, base;
 function make() {
  var r = rng(mode === 'narrow' ? 7 : 11); th = [];
  if (mode === 'narrow') { for (var i = 0; i < 18; i++) th.push(c0 + (r() * 2 - 1) * b / 20); th.push(c0 + 0.6 * b); th.push(c0 + 2.3); }
  else { for (i = 0; i < N; i++) th.push(c0 + (i / N) * TAU * 0.9 + (r() - 0.5) * 0.35); }
  th = th.map(wrap); base = null;
 }
 function psi(x) { x = wrap(x); var a = Math.abs(x); return (x < 0 ? -1 : 1) * Math.min(a, b, Math.PI - a); }
 function arc() { /* least radius w of an arc holding 0.9N points, and its centre */
  var k = Math.ceil(0.9 * N), a = th.slice().sort(function (p, q) { return p - q; }), best = Infinity, cen = 0;
  for (var i = 0; i < N; i++) { var j = i + k - 1, end = j < N ? a[j] : a[j - N] + TAU, len = end - a[i]; if (len < best) { best = len; cen = a[i] + len / 2; } }
  return { w: best / 2, c: wrap(cen) };
 }
 function solve(c) { /* sum psi(theta_i - P) = 0 near c: decreasing there, so bisect */
  var S = function (P) { return th.reduce(function (s0, t) { return s0 + psi(t - P); }, 0); };
  var lo = c - b / 3, hi = c + b / 3; if (S(lo) < 0 || S(hi) > 0) return null;
  for (var k = 0; k < 60; k++) { var m = (lo + hi) / 2; if (S(m) > 0) lo = m; else hi = m; }
  return wrap((lo + hi) / 2);
 }
 H.seg(el, 'Spread of the top angles', [['narrow', 'Narrow: 90% in a short arc'], ['wide', 'Wide: spread out']], mode, function (v) { mode = v; make(); sl.value = String(v === 'narrow' ? 0.6 * b : 0); sl.show(); draw(); });
 var svg = H.svgBox(el, 340, 314, 'Points on a circle, the centre P_b and the clipped function psi');
 var g = s('g', {}, svg), cx = 170, cy = 106, R = 70;
 var sl = H.slider(el, 'Move the highlighted point: offset <b class="v"></b> rad', -3.1, 3.1, 0.01, 0.6 * b, function (v) { th[sel] = wrap(c0 + v); draw(); }, function (v) { return H.fmt(v, 2); });
 var c = H.cap(el, '');
 dragOn(svg, function (p, first) {
  if (p[1] > 184) return;
  var a = Math.atan2(cy - p[1], p[0] - cx);
  if (first) { var bi = 0, bd = 9; th.forEach(function (t, i) { var d = Math.abs(wrap(t - a)); if (d < bd) { bd = d; bi = i; } }); if (bd > 0.35) return; sel = bi; }
  th[sel] = wrap(a); sl.value = String(wrap(th[sel] - c0)); sl.show(); draw();
 });
 function arcPath(a0, a1, r) { return 'M' + (cx + r * Math.cos(a0)) + ' ' + (cy - r * Math.sin(a0)) + 'A' + r + ' ' + r + ' 0 ' + (a1 - a0 > Math.PI ? 1 : 0) + ' 0 ' + (cx + r * Math.cos(a1)) + ' ' + (cy - r * Math.sin(a1)); }
 function draw() {
  H.clear(g);
  var A = arc(), narrowEnough = A.w < b / 8, P = narrowEnough ? solve(A.c) : null, narrow = A.w < b / 16 && P != null;
  if (base == null && P != null) base = { P: P, t: th.slice() };
  s('circle', { cx: cx, cy: cy, r: R, 'class': 'ring' }, g);
  if (narrowEnough) s('path', { d: arcPath(A.c - b / 8, A.c + b / 8, R + 10), fill: 'none', stroke: '#ea580c', 'stroke-width': 3 }, g);
  if (P != null) {
   s('path', { d: arcPath(P - b, P + b, R), fill: 'none', stroke: '#dbeafe', 'stroke-width': 14, 'stroke-linecap': 'round' }, g);
   H.line(g, cx, cy, cx + (R + 24) * Math.cos(P), cy - (R + 24) * Math.sin(P), 'band');
   H.text(g, cx + (R + 34) * Math.cos(P), cy - (R + 34) * Math.sin(P) + 4, 'P_b', 'lab acc');
  }
  th.forEach(function (t, i) {
   var ret = narrow && Math.abs(wrap(t - P)) <= b;
   s('circle', { cx: cx + R * Math.cos(t), cy: cy - R * Math.sin(t), r: i === sel ? 6.5 : 4.5, 'class': ret ? 'dot' : 'dot alt', stroke: i === sel ? '#111216' : 'none', 'stroke-width': 2 }, g);
  });
  H.text(g, 8, 14, 'orange arc: radius b/8', 'lab small alt', 'start');
  H.text(g, 8, 28, 'blue band: |θ − P| ≤ b = Rτ', 'lab small acc', 'start');
  /* lower strip: psi(theta_i - P) as bars */
  var cen = P != null ? P : A.c, X = function (x) { return 170 + x / (1.6 * b) * 150; }, Y0 = 236, Sc = 38 / b;
  H.line(g, 20, Y0, 320, Y0, 'axis');
  s('path', { d: H.pathOf(function (x) { return x; }, { X: X, Y: function (y) { return Y0 - Math.max(-b, Math.min(b, y)) * Sc; } }, [-1.6 * b, 1.6 * b], [-9, 9], 80), 'class': 'curve ghost' }, g);
  [-b, 0, b].forEach(function (x, k) { H.line(g, X(x), Y0 - 4, X(x), Y0 + 4, 'axis'); H.text(g, X(x), Y0 + 15, ['−b', 'P', 'b'][k], 'lab small'); });
  H.text(g, 20, Y0 - 48, 'ψ(θᵢ − P): dashed is ψ, bars are the points', 'lab small', 'start');
  var pos = 0, neg = 0, offL = 0, offR = 0;
  th.forEach(function (t, i) { var x = wrap(t - cen), v = psi(x); if (v > 0) pos += v; else neg -= v; if (x > 1.6 * b) offR++; else if (x < -1.6 * b) offL++; else s('rect', { x: X(x) - 1.5, y: Math.min(Y0, Y0 - v * Sc), width: 3, height: Math.max(1, Math.abs(v * Sc)), 'class': v >= 0 ? 'bar' : 'bar alt', opacity: 0.75 }, g); });
  if (offR) H.text(g, 322, Y0 + 29, offR + ' further right →', 'lab small', 'end');
  if (offL) H.text(g, 20, Y0 + 29, '← ' + offL + ' further left', 'lab small', 'start');
  /* the balance: total positive pull against total negative pull */
  if (P != null) {
  var k2 = 120 / Math.max(pos, neg, b);
  s('rect', { x: 170, y: Y0 + 46, width: Math.max(0.5, pos * k2), height: 10, 'class': 'bar' }, g);
  s('rect', { x: 170 - neg * k2, y: Y0 + 60, width: Math.max(0.5, neg * k2), height: 10, 'class': 'bar alt' }, g);
  H.line(g, 170, Y0 + 42, 170, Y0 + 74, 'axis');
  H.text(g, 166, Y0 + 55, 'total +', 'lab small acc', 'end'); H.text(g, 174, Y0 + 69, 'total −', 'lab small alt', 'start');
  }
  var msg;
  if (mode === 'wide' || !narrowEnough) msg = 'Here the tightest arc holding $90\\%$ of the points has radius $w\\approx' + H.fmt(A.w, 2) + '$, not below $b/8=' + H.fmt(b / 8, 2) + '$. This is the <b>wide case</b>: no short arc, so <b>every top label is exceptional</b> (orange) and the paper picks $P$ by a different rule, used only for the later circles.';
  else {
   var moved = base ? Math.abs(wrap(th[sel] - base.t[sel])) : 0, dP = base ? Math.abs(wrap(P - base.P)) : 0;
   msg = 'Positive bars (blue) and negative bars (orange) balance: $\\sum\\psi(\\theta_i-P_b)\\approx' + H.fmt(pos - neg, 4) + '$. ' +
    (narrow ? 'Narrow case ($w\\approx' + H.fmt(A.w, 3) + '\\lt b/16$): points within $b=R\\tau$ of $P$ are kept (blue), the rest are exceptional (orange). ' : 'Here $b/16\\le w\\lt b/8$: $P_b$ is still defined, but the later circles treat this as the wide case. ') +
    (moved > 1e-6 ? 'You moved one point by $' + H.fmt(moved, 2) + '$ and $P_b$ moved by only $' + H.fmt(dP, 4) + '$. While a point stays in the straight part of $\\psi$ the centre moves at most $1/(0.8N)=' + H.fmt(1 / (0.8 * N), 4) + '$ times as far; beyond $\\pm b$ the bar is capped, so it pulls no harder.' : 'Drag a point or use the slider: $P_b$ hardly moves (it is Lipschitz).');
  }
  setCap(c, msg + ' Schematic: $N=' + N + '$, $b=' + b + '$ radians.');
 }
 make(); draw();
};

/* ---------- chord: D(u) and the two profiles ---------- */
VIZ['chord'] = function (el) {
 var u = 1.0, a = 0.3;
 var svg = H.svgBox(el, 340, 280, 'The chord from 1 to e^{iu} and the profiles U_a and V_a');
 var g = s('g', {}, svg), cx = 72, cy = 78, R = 56;
 var su = H.slider(el, 'Angle $u=$ <b class="v"></b>', -3.14, 3.14, 0.01, u, function (v) { u = v; draw(); }, function (v) { return H.fmt(v, 2); });
 H.slider(el, 'Scale $a=$ <b class="v"></b>', 0.05, 1.5, 0.01, a, function (v) { a = v; draw(); }, function (v) { return H.fmt(v, 2); });
 var c = H.cap(el, '');
 dragOn(svg, function (p) { if (p[1] > 150 || p[0] > 150) return; u = Math.atan2(cy - p[1], p[0] - cx); su.value = String(u); su.show(); draw(); });
 function D(t) { return 2 * Math.abs(Math.sin(t / 2)); }
 function draw() {
  H.clear(g);
  s('circle', { cx: cx, cy: cy, r: R, 'class': 'ring' }, g);
  H.line(g, cx - R - 8, cy, cx + R + 8, cy, 'axis faint');
  var ex = cx + R * Math.cos(u), ey = cy - R * Math.sin(u);
  s('path', { d: 'M' + (cx + 18) + ' ' + cy + 'A18 18 0 0 ' + (u > 0 ? 0 : 1) + ' ' + (cx + 18 * Math.cos(u)) + ' ' + (cy - 18 * Math.sin(u)), fill: 'none', stroke: '#9ca3af', 'stroke-width': 1.5 }, g);
  H.line(g, cx, cy, ex, ey, 'axis faint');
  H.line(g, cx + R, cy, ex, ey, 'edge extra');
  s('circle', { cx: cx + R, cy: cy, r: 5, fill: '#111216' }, g); H.text(g, cx + R + 8, cy + 14, '1', 'lab small', 'start');
  s('circle', { cx: ex, cy: ey, r: 8, 'class': 'dot' }, g); H.text(g, cx + (R - 24) * Math.cos(u), cy - (R - 24) * Math.sin(u) + 4, 'e^(iu)', 'lab small acc');
  var Dv = D(u), U = Math.min(1, Dv * Dv / (a * a)), V = Math.log(1 + Dv * Dv / (a * a));
  [['u = ' + H.num(u, 2), 'lab'], ['D(u) = |1 − e^(iu)| = ' + H.num(Dv, 3), 'lab alt'], ['= 2|sin(u/2)|', 'lab small'], ['D/a = ' + H.num(Dv / a, 2), 'lab'], ['U_a = min(1, D²/a²) = ' + H.num(U, 3), 'lab acc'], ['V_a = log(1 + D²/a²) = ' + H.num(V, 3), 'lab acc']].forEach(function (r, i) { H.text(g, 152, 22 + i * 21, r[0], r[1], 'start'); });
  [['U_a(u)', function (t) { return Math.min(1, D(t) * D(t) / (a * a)); }, 1.1, 0], ['V_a(u)', function (t) { return Math.log(1 + D(t) * D(t) / (a * a)); }, Math.log(1 + 4 / (a * a)) * 1.1, 172]].forEach(function (pl) {
   var X = function (t) { return pl[3] + 14 + (t + Math.PI) / TAU * 140; }, Y = function (v) { return 266 - v / pl[2] * 92; };
   H.line(g, X(-Math.PI), 266, X(Math.PI), 266, 'axis'); H.line(g, X(0), 266, X(0), 170, 'axis faint');
   var d = ''; for (var i = 0; i <= 200; i++) { var t = -Math.PI + TAU * i / 200; d += (i ? 'L' : 'M') + X(t).toFixed(1) + ' ' + Y(pl[1](t)).toFixed(1); }
   s('path', { d: d, 'class': 'curve' }, g);
   s('circle', { cx: X(u), cy: Y(pl[1](u)), r: 4.5, 'class': 'dot alt' }, g);
   H.text(g, X(-Math.PI) + 2, 168, pl[0], 'lab acc', 'start');
   H.text(g, X(-Math.PI), 278, '−π', 'lab small'); H.text(g, X(Math.PI), 278, 'π', 'lab small'); H.text(g, X(0), 278, '0', 'lab small');
  });
  setCap(c, 'The chord $D(u)=|1-e^{iu}|=2|\\sin(u/2)|$ is a "distance between angles" that knows $u$ and $u+2\\pi$ are the same. For small $u$ it is about $|u|$. ' +
   (Dv < a ? 'Now $D\\lt a$: $U_a\\approx D^2/a^2$ and $V_a\\approx D^2/a^2$ grow like $u^2$.' : 'Now $D\\ge a$: $U_a$ has <b>saturated</b> at $1$, while $V_a=\\log(1+D^2/a^2)$ keeps growing slowly, like $2\\log(D/a)$.') +
   ' Lemmas 3 and 4 use these two shapes, with $a=d_l$ the scale of a block, as lower bounds for what an angle difference $u$ costs.');
 }
 draw();
};

/* ---------- cosines: band sums and the log identity ---------- */
VIZ['cosines'] = function (el) {
 var tab = 'band', m = 10, uk = 50, t = 0.5, u2 = 1.2;
 H.seg(el, 'Which check', [['band', 'Band of cosines'], ['ident', 'The log identity']], tab, function (v) { tab = v; build(); });
 var box = h('div', { 'class': 'viz-in' }); box.style.display = 'flex'; box.style.flexDirection = 'column'; box.style.gap = '10px'; el.appendChild(box);
 function uval(k) { return 0.001 * Math.pow(Math.PI / 0.001, k / 100); }
 function band(mm, u) { var S = 0; for (var k = mm; k <= 2 * mm; k++) S += 1 - Math.cos(k * u); return S; }
 function build() {
  H.clear(box);
  if (tab === 'band') {
   var svg = H.svgBox(box, 340, 264, 'Bars for 1 minus cos k u for k from m to 2m, and the normalised band sum'), g = s('g', {}, svg);
   H.slider(box, '$m=$ <b class="v"></b>', 1, 40, 1, m, function (v) { m = v; draw(); });
   H.slider(box, '$u=$ <b class="v"></b>', 0, 100, 1, uk, function (v) { uk = v; draw(); }, function (v) { return H.fmt(uval(v), 4); });
   var c = H.cap(box, '');
   var draw = function () {
    H.clear(g);
    var u = uval(uk), S = band(m, u), ref = m * Math.min(1, m * m * u * u), n = m + 1, bw = 300 / n;
    H.text(g, 20, 14, '1 − cos(ku) for k = m … 2m (each between 0 and 2)', 'lab small', 'start');
    H.line(g, 20, 100, 320, 100, 'axis'); H.line(g, 20, 30, 320, 30, 'band'); H.text(g, 18, 34, '2', 'lab small', 'end'); H.text(g, 18, 104, '0', 'lab small', 'end');
    for (var k = m; k <= 2 * m; k++) { var v = 1 - Math.cos(k * u), hh = v / 2 * 70; s('rect', { x: 20 + (k - m) * bw + 0.5, y: 100 - hh, width: Math.max(1, bw - 1), height: Math.max(0.3, hh), 'class': 'bar' }, g); }
    /* lower plot: S/m against m u on a log axis, with min(1,(mu)^2) */
    var zmax = Math.min(100, Math.PI * m), ys = [], i, z;
    for (i = 0; i <= 240; i++) { z = Math.pow(10, -2 + Math.log10(zmax * 100) * i / 240); ys.push([z, band(m, z / m) / m]); }
    var ytop = Math.max(1.2, Math.max.apply(null, ys.map(function (q) { return q[1]; })) * 1.05);
    var X = function (z) { return 40 + (Math.log10(z) + 2) / 4 * 280; }, Y = function (v2) { return 232 - v2 / ytop * 100; };
    H.line(g, 40, 232, 320, 232, 'axis'); H.line(g, 40, 232, 40, 126, 'axis');
    [[0.01, '0.01'], [0.1, '0.1'], [1, '1'], [10, '10'], [100, '100']].forEach(function (q) { H.line(g, X(q[0]), 232, X(q[0]), 236, 'axis'); H.text(g, X(q[0]), 247, q[1], 'lab small'); });
    [[0, '0'], [1, '1'], [2, '2']].forEach(function (q) { if (q[0] < ytop) H.text(g, 36, Y(q[0]) + 4, q[1], 'lab small', 'end'); });
    var d1 = '', d2 = '';
    H.line(g, X(zmax), 130, X(zmax), 232, 'band'); H.text(g, X(zmax) - 3, 144, 'u = π', 'lab small', 'end');
    ys.forEach(function (q, j) { d1 += (j ? 'L' : 'M') + X(q[0]).toFixed(1) + ' ' + Y(q[1]).toFixed(1); d2 += (j ? 'L' : 'M') + X(q[0]).toFixed(1) + ' ' + Y(Math.min(1, q[0] * q[0])).toFixed(1); });
    s('path', { d: d2, 'class': 'curve ghost' }, g); s('path', { d: d1, 'class': 'curve' }, g);
    var mu = m * u; if (mu >= 0.01 && mu <= 100) s('circle', { cx: X(mu), cy: Y(S / m), r: 5, 'class': 'dot alt' }, g);
    H.text(g, 20, 120, 'blue: sum ÷ m      dashed: min(1, (mu)²)', 'lab small', 'start'); H.text(g, 180, 261, 'm·u (log scale)', 'lab small');
    setCap(c, 'Sum of the bars: $' + H.fmt(S, 4) + '$. Compare $m\\min(1,m^2u^2)=' + H.fmt(ref, 4) + '$: the ratio is $' + H.fmt(S / ref, 3) + '$. ' +
     (mu < 1 ? 'Here $mu\\lt1$: every wave is still near its start, $1-\\cos ku\\approx k^2u^2/2$, so the sum grows like $u^2$.' : 'Here $mu\\ge1$: the waves are out of step and average about $1$ each, so the sum saturates near $m$.') +
     ' The paper\'s claim (11) is that this ratio never falls below a fixed positive constant (for large $m$): the blue curve stays above a fixed fraction of the dashed one.');
   };
   draw();
  } else {
   var svg2 = H.svgBox(box, 340, 170, 'Partial sums of the series approaching the closed form'), g2 = s('g', {}, svg2);
   H.slider(box, '$t=$ <b class="v"></b>', 0.02, 3, 0.01, t, function (v) { t = v; draw2(); }, function (v) { return H.fmt(v, 2); });
   H.slider(box, '$u=$ <b class="v"></b>', 0, 3.14, 0.01, u2, function (v) { u2 = v; draw2(); }, function (v) { return H.fmt(v, 2); });
   var c2 = H.cap(box, '');
   var draw2 = function () {
    H.clear(g2);
    var sum = 0, comp = 0, k = 0, parts = [];
    while (true) { k++; var term = Math.exp(-k * t) * (1 - Math.cos(k * u2)) / k, y = term - comp, tt = sum + y; comp = (tt - sum) - y; sum = tt; if (k <= 400) parts.push(sum); if (Math.exp(-k * t) / k < 1e-19 || k > 200000) break; }
    var sh = Math.sinh(t / 2), D2 = 4 * Math.sin(u2 / 2) * Math.sin(u2 / 2), rhs = 0.5 * Math.log1p(D2 / (4 * sh * sh));
    var top = Math.max(rhs, Math.max.apply(null, parts)) * 1.15 || 1, n = parts.length;
    var X = function (i) { return 36 + i / (n - 1 || 1) * 290; }, Y = function (v) { return 140 - v / top * 112; };
    H.line(g2, 36, 140, 326, 140, 'axis'); H.line(g2, 36, Y(rhs), 326, Y(rhs), 'curve ghost');
    var d = ''; parts.forEach(function (v, i) { d += (i ? 'L' : 'M') + X(i).toFixed(1) + ' ' + Y(v).toFixed(1); }); s('path', { d: d, 'class': 'curve' }, g2);
    H.text(g2, 36, 156, 'k = 1', 'lab small', 'start'); H.text(g2, 326, 156, 'k = ' + n, 'lab small', 'end');
    H.text(g2, 326, Y(rhs) - 6, 'right side', 'lab small', 'end');
    H.text(g2, 40, 18, 'blue: partial sums of e^(−kt)(1 − cos ku)/k', 'lab small acc', 'start');
    setCap(c2, '$\\displaystyle\\sum_{k\\ge1}\\frac{e^{-kt}(1-\\cos ku)}{k}=' + sum.toPrecision(12) + '$ (' + k.toLocaleString('en-AU') + ' terms)<br>$\\displaystyle\\tfrac12\\log\\Bigl(1+\\frac{D(u)^2}{4\\sinh^2(t/2)}\\Bigr)=' + rhs.toPrecision(12) + '$<br>Difference: $' + (Math.abs(sum - rhs) < 1e-300 ? '0' : Math.abs(sum - rhs).toExponential(1).replace('e', '\\times10^{') + '}') + '$, rounding error only. Why it holds: $\\sum_k x^k/k=-\\log(1-x)$, used with $x=e^{-t}$ and $x=e^{-t+iu}$, and $|1-e^{-t+iu}|^2=(1-e^{-t})^2+e^{-t}D(u)^2$.');
   };
   draw2();
  }
 }
 build();
};

/* ---------- exterior: outliers cost a factor e^{-cR^2 x block size} ---------- */
VIZ['exterior'] = function (el) {
 var cx = 92, cy = 118, P = 0.35, rad = [86, 62, 40], Nb = [8, 5, 3], spread = [0.05, 0.08, 0.13];
 var r = rng(9), pts = [];
 Nb.forEach(function (n, l) { for (var i = 0; i < n - 1; i++) pts.push({ l: l, th: P + spread[l] * gauss(r) * 0.8 }); });
 var outs = [{ l: 0, th: P + 2.3, t0: 4, t1: 9 }, { l: 1, th: P - 1.9, t0: 17, t1: 20 }, { l: 2, th: P + 2.7, t0: 18, t1: 21 }];
 var ex = 2 * (Math.exp(1000 * Math.exp(-30)) - 1); /* example sizes for Lemma 9's bound */
 H.film(el, { w: 340, h: 250, dur: 34, label: 'Exceptional points moved to the centre and the weight factor on a log scale',
  caps: [[0, 'One column\'s points on three circles (one per block). Most crowd round the centre $P$, but one top point (orange) is far away: an <b>exceptional</b> label.'],
   [4, 'For comparison, move the exceptional point to the centre $P$. That gives the comparison weight $|F^\\circ|$: the full bar on the right.'],
   [10, 'Proposition 8: the real configuration weighs at most $e^{-cR^2N}$ times as much, here $e^{-8}$. The scale on the right is logarithmic, so each step down is a factor of $e$. (Illustrative numbers: $cR^2=1$, block sizes $8,5,3$.)'],
   [16, 'Outliers in later blocks cost too. The total cost is $\\mathcal U=Nm_0+\\sum_{l\\gt0}N_lm_l$, the block sizes of all exceptional labels added up. Here $\\mathcal U=8+5+3=16$, a factor $e^{-16}$.'],
   [25, 'Lemma 9 adds this up over <b>every</b> possible choice of exceptional labels. The total is at most $2\\bigl(\\exp(re^{-N_{\\min}})-1\\bigr)$, which tends to $0$. For example $r=1000$, $N_{\\min}=30$ gives about $' + ex.toExponential(1).replace('e-', '\\times10^{-') + '}$. Configurations away from the centre are negligible.']],
  setup: function (svg) {
   var st = {};
   rad.forEach(function (R, l) { s('circle', { cx: cx, cy: cy, r: R, 'class': 'ring' }, svg); H.text(svg, cx, cy + R - 6, 'N' + '₀₁₂'[l] + ' = ' + Nb[l], 'lab small'); });
   H.line(svg, cx, cy, cx + 96 * Math.cos(P), cy - 96 * Math.sin(P), 'band'); H.text(svg, cx + 102 * Math.cos(P), cy - 102 * Math.sin(P) - 4, 'P', 'lab acc');
   pts.forEach(function (p) { s('circle', { cx: cx + rad[p.l] * Math.cos(p.th), cy: cy - rad[p.l] * Math.sin(p.th), r: 4, 'class': 'dot' }, svg); });
   st.ghost = outs.map(function (o) { return s('circle', { cx: cx + rad[o.l] * Math.cos(o.th), cy: cy - rad[o.l] * Math.sin(o.th), r: 5, 'class': 'ring', opacity: 0 }, svg); });
   st.out = outs.map(function () { return s('circle', { r: 6, 'class': 'dot alt' }, svg); });
   /* log scale bars */
   var Y = function (e) { return 40 + e / 20 * 180; };
   st.Y = Y;
   H.line(svg, 234, 40, 234, 220, 'axis');
   [0, 4, 8, 12, 16, 20].forEach(function (e) { H.line(svg, 230, Y(e), 234, Y(e), 'axis'); H.text(svg, 228, Y(e) + 4, e ? 'e^−' + e : '1', 'lab small', 'end'); });
   H.text(svg, 290, 18, 'weight (log scale)', 'lab small');
   st.ref = s('rect', { x: 246, y: Y(0), width: 34, height: 0, 'class': 'bar faint' }, svg);
   st.act = s('rect', { x: 290, y: Y(0), width: 34, height: 0, 'class': 'bar alt' }, svg);
   H.text(svg, 263, 236, '|F°|', 'lab small'); H.text(svg, 307, 236, '|F|', 'lab small alt');
   st.ut = H.text(svg, 338, 34, '', 'lab small alt', 'end');
   return st;
  },
  draw: function (st, t) {
   var bot = st.Y(20);
   outs.forEach(function (o, i) {
    var vis = i === 0 ? 1 : H.phase(t, 15.5, 16.5), mv = H.phase(t, o.t0, o.t1), th = o.th + wrap(P - o.th) * mv;
    st.out[i].setAttribute('cx', cx + rad[o.l] * Math.cos(th)); st.out[i].setAttribute('cy', cy - rad[o.l] * Math.sin(th));
    st.out[i].setAttribute('opacity', vis.toFixed(2)); st.ghost[i].setAttribute('opacity', (mv * vis * 0.9).toFixed(2));
   });
   var refOn = H.phase(t, 6, 9);
   st.ref.setAttribute('y', st.Y(0)); st.ref.setAttribute('height', ((bot - st.Y(0)) * refOn).toFixed(1));
   var U = 8 * H.phase(t, 10, 13) + 8 * H.phase(t, 20, 23), on = H.phase(t, 9, 10);
   st.act.setAttribute('y', st.Y(U)); st.act.setAttribute('height', ((bot - st.Y(U)) * on).toFixed(1));
   st.ut.textContent = on > 0.5 ? '|F| ≤ e^−' + Math.round(U) + ' |F°|' : '';
  }
 });
};
});
