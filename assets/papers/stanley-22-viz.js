/* Pictures and animations for read/stanley-22.html. Drawn by this site; every number is
   computed live in the browser or read from stanley-22-data.js, which was computed exactly. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.S22 || {};
var COL = ['#2f3bff', '#ea580c', '#0f766e', '#a21caf'];
var INK = '#111216', GREY = '#c9c9c2', SOFT = '#e7e7e1', ORANGE = '#ea580c', ACCENT = '#2f3bff';

/* ---------- small helpers ---------- */
function clear(g) { while (g.firstChild) g.removeChild(g.firstChild); }
function ease(x) { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); }
function phase(t, a, b) { return ease((t - a) / (b - a)); }
function lerp(a, b, t) { return a + (b - a) * t; }
function num(v) { return (v < 0 ? '−' : '') + Math.abs(v).toLocaleString('en-AU'); }
function vn(x) { return x === 'l' ? 'ℓ' : x; }
function en(e) { return vn(e[0]) + vn(e[1]); }
function meets(e, f) { return e !== f && (e[0] === f[0] || e[0] === f[1] || e[1] === f[0] || e[1] === f[1]); }
function adjOf(E) { return E.map(function (e) { var a = []; E.forEach(function (f, j) { if (meets(e, f)) a.push(j); }); return a; }); }
function mid(e) { var p = D.HV[e[0]], q = D.HV[e[1]]; return [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2]; }
function g(parent, cls) { return s('g', cls ? { 'class': cls } : {}, parent); }
function circ(parent, x, y, r, fill, stroke, sw) { return s('circle', { cx: x, cy: y, r: r, fill: fill, stroke: stroke || 'none', 'stroke-width': sw || 0 }, parent); }
function ln(parent, x1, y1, x2, y2, stroke, sw, extra) { var a = { x1: x1, y1: y1, x2: x2, y2: y2, stroke: stroke, 'stroke-width': sw, 'stroke-linecap': 'round' }; for (var k in extra || {}) a[k] = extra[k]; return s('line', a, parent); }
function tx(parent, x, y, str, size, fill, weight, anchor) {
 var t = s('text', { x: x, y: y, 'font-size': size || 13, fill: fill || INK, 'font-weight': weight || 600, 'text-anchor': anchor || 'middle', 'font-family': 'Inter,system-ui,sans-serif' }, parent);
 t.textContent = str; return t;
}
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
function btn(el, label, onclick, primary) { var b = h('button', { type: 'button', 'class': 'btn' + (primary ? ' primary' : '') }, label); b.onclick = onclick; el.appendChild(b); return b; }
function row(el) { var r = h('div', { 'class': 's22-row' }); el.appendChild(r); return r; }
/* An animation that behaves like a video: play or pause, a scrub bar and captions. Never starts by itself. */
function film(el, opts) {
 var w = opts.w || 340, hh = opts.h || 230, dur = opts.dur || 20;
 var wrap = h('div', { 'class': 'film' }); el.appendChild(wrap);
 var svg = H.svgBox(wrap, w, hh, opts.label || 'Animation');
 var st = opts.setup ? opts.setup(svg) : {};
 var bar = h('div', { 'class': 'film-bar' }); wrap.appendChild(bar);
 var b = h('button', { type: 'button', 'class': 'film-btn', 'aria-label': 'Play' }); bar.appendChild(b);
 var rng = h('input', { type: 'range', min: '0', max: String(dur * 10), step: '1', value: '0', 'aria-label': 'Position in the animation' }); bar.appendChild(rng);
 var clock = h('span', { 'class': 'film-time' }, ''); bar.appendChild(clock);
 var capEl = h('p', { 'class': 'vcap film-cap', 'aria-live': 'polite' }, ''); wrap.appendChild(capEl);
 var t = 0, playing = false, lastCap = -2;
 function icon() { b.innerHTML = playing ? '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 4h4v16H6zM14 4h4v16h-4z" fill="currentColor"/></svg>' : '<svg width="16" height="16" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4v16l13-8z" fill="currentColor"/></svg>'; b.setAttribute('aria-label', playing ? 'Pause' : 'Play'); }
 function mmss(x) { x = Math.round(x); return Math.floor(x / 60) + ':' + ('0' + (x % 60)).slice(-2); }
 function show() {
  opts.draw(st, t);
  rng.value = String(Math.round(t * 10));
  clock.textContent = mmss(t) + ' / ' + mmss(dur);
  var caps = opts.caps || [], k = -1;
  for (var i = 0; i < caps.length; i++) if (caps[i][0] <= t + 1e-9) k = i;
  if (k !== lastCap) { lastCap = k; capEl.innerHTML = k >= 0 ? caps[k][1] : (opts.intro || 'Press play.'); H.math(capEl); }
 }
 function frame() { return new Promise(function (r) { (window.requestAnimationFrame || setTimeout)(r, 33); }); }
 async function run() {
  var tk = H.token(); playing = true; icon();
  if (t >= dur - 0.05) t = 0;
  var last = (window.performance || Date).now();
  while (playing && H.alive(tk, wrap) && t < dur) {
   await frame();
   var now = (window.performance || Date).now(); t = Math.min(dur, t + (H.reduce ? 0.5 : (now - last) / 1000)); last = now; show();
  }
  if (H.alive(tk, wrap)) { playing = false; icon(); }
 }
 b.onclick = function () { if (playing) { playing = false; H.token(); icon(); } else run(); };
 rng.oninput = function () { playing = false; H.token(); icon(); t = +rng.value / 10; show(); };
 icon(); show();
 return { svg: svg, state: st, seek: function (x) { t = x; show(); }, wrap: wrap };
}
/* every proper colouring of the edges E with k colours (labels 0..k-1), as arrays */
function colourings(E, k) {
 var A = adjOf(E), n = E.length, col = new Array(n), out = [];
 (function rec(i) {
  if (i === n) { out.push(col.slice()); return; }
  for (var c = 0; c < k; c++) {
   var ok = true;
   for (var j = 0; j < A[i].length; j++) if (A[i][j] < i && col[A[i][j]] === c) { ok = false; break; }
   if (ok) { col[i] = c; rec(i + 1); }
  }
 })(0);
 return out;
}
var cache = {};
function allCol(which) { return cache[which] || (cache[which] = colourings(which === 'Gp' ? D.Ep : D.E, 4)); }
function countsOf(cols, k) { var c = []; for (var i = 0; i < k; i++) c.push(0); cols.forEach(function (x) { c[x]++; }); return c; }
/* draw the root graph H (or another edge list) with vertex names */
function drawRoot(svg, E, o) {
 o = o || {};
 var gE = g(svg), gV = g(svg), lines = [], dots = {};
 E.forEach(function (e, i) {
  var p = D.HV[e[0]], q = D.HV[e[1]];
  lines.push(ln(gE, p[0], p[1], q[0], q[1], o.stroke ? o.stroke(i) : INK, o.width ? o.width(i) : 2.4));
 });
 Object.keys(D.HV).forEach(function (v) {
  var p = D.HV[v], gg = g(gV);
  circ(gg, p[0], p[1], o.r || 11, '#fff', INK, 1.8);
  tx(gg, p[0], p[1] + 4.5, vn(v), 13, INK, 600);
  dots[v] = gg;
 });
 return { lines: lines, dots: dots, gE: gE, gV: gV };
}
/* draw the line graph of E with each vertex at the midpoint of its edge */
function drawLine(svg, E, o) {
 o = o || {};
 var A = adjOf(E), gL = g(svg), gD = g(svg), links = [], dots = [];
 E.forEach(function (e, i) { A[i].forEach(function (j) { if (j > i) { var p = mid(E[i]), q = mid(E[j]); links.push({ i: i, j: j, el: ln(gL, p[0], p[1], q[0], q[1], '#9ca3af', 1.6) }); } }); });
 E.forEach(function (e, i) {
  var p = mid(e), gg = g(gD);
  var c = circ(gg, p[0], p[1], o.r || 10, o.fill ? o.fill(i) : '#fff', INK, 1.6);
  var t = tx(gg, p[0], p[1] + 3.5, en(e), 9.5, INK, 700);
  dots.push({ g: gg, c: c, t: t });
 });
 return { links: links, dots: dots, A: A };
}
function legend(el, html) { var p = h('p', { 'class': 'vcap' }, html); el.appendChild(p); H.math(p); return p; }
H.S22U = { film: film, seg: seg, btn: btn, row: row, legend: legend, clear: clear, ease: ease, phase: phase, lerp: lerp, num: num, vn: vn, en: en,
 meets: meets, adjOf: adjOf, mid: mid, g: g, circ: circ, ln: ln, tx: tx, colourings: colourings, allCol: allCol, countsOf: countsOf, drawRoot: drawRoot, drawLine: drawLine, COL: COL };

/* ---------- 1. the site's own film about the solution ---------- */
VIZ.film22 = function (el) {
 var v = h('video', { controls: '', preload: 'none', playsinline: '', poster: '../problems/videos/stanley-22-solution.jpg', src: '../problems/videos/stanley-22-solution.mp4', 'aria-label': 'Stanley-22 solution, a silent film by Simon Watts' });
 el.appendChild(v);
 legend(el, 'This site’s one-minute silent film about the counterexample. It plays only when you press play. The same story is told step by step in the paper below.');
};

/* ---------- 2. what X_G is, on small graphs ---------- */
VIZ.xgdemo = function (el) {
 var graphs = {
  'Path': { V: [[60, 60], [150, 60], [240, 60]], E: [[0, 1], [1, 2]] },
  'Triangle': { V: [[150, 25], [95, 100], [205, 100]], E: [[0, 1], [1, 2], [0, 2]] },
  'Claw': { V: [[150, 70], [70, 30], [230, 30], [150, 120]], E: [[0, 1], [0, 2], [0, 3]] }
 };
 var name = 'Path', k = 3;
 var top = row(el);
 seg(top, 'Graph', Object.keys(graphs), name, function (v) { name = v; draw(); });
 seg(top, 'Colours', [[2, '2 colours'], [3, '3 colours']], k, function (v) { k = v; draw(); });
 var svg = H.svgBox(el, 300, 140, 'A small graph and one of its proper colourings');
 var list = h('div', { 'class': 's22-mono' }); el.appendChild(list);
 var c = legend(el, '');
 var timer = null;
 function draw() {
  var G = graphs[name], n = G.V.length, out = [], col = new Array(n);
  (function rec(i) { if (i === n) { out.push(col.slice()); return; } for (var a = 0; a < k; a++) { if (G.E.every(function (e) { return !((e[0] === i && e[1] < i && col[e[1]] === a) || (e[1] === i && e[0] < i && col[e[0]] === a)); })) { col[i] = a; rec(i + 1); } } })(0);
  var tally = {};
  out.forEach(function (cl) { var cnt = []; for (var a = 0; a < k; a++) cnt.push(0); cl.forEach(function (a) { cnt[a]++; }); var key = cnt.map(function (e, i) { return e ? 'x_{' + (i + 1) + '}' + (e > 1 ? '^{' + e + '}' : '') : ''; }).join(''); tally[key] = (tally[key] || 0) + 1; });
  var keys = Object.keys(tally);
  list.innerHTML = out.length ? '$X_G(x_1,\\dots,x_' + k + ')=' + keys.map(function (q) { return (tally[q] > 1 ? tally[q] : '') + q; }).join('+') + '$' : '$X_G(x_1,x_2)=0$: two colours are not enough.';
  H.math(list);
  c.innerHTML = 'There are <b>' + out.length + '</b> proper colourings with ' + k + ' named colours. Each one gives one monomial: multiply $x_i$ once for every vertex of colour $i$. Watch them cycle above.';
  H.math(c);
  var i = 0; if (timer) clearInterval(timer);
  function paint() {
   clear(svg);
   G.E.forEach(function (e) { ln(svg, G.V[e[0]][0], G.V[e[0]][1], G.V[e[1]][0], G.V[e[1]][1], INK, 2.2); });
   var cl = out[i % Math.max(1, out.length)];
   G.V.forEach(function (p, j) { circ(svg, p[0], p[1], 14, cl ? COL[cl[j]] : '#fff', INK, 1.6); if (cl) tx(svg, p[0], p[1] + 4.5, String(cl[j] + 1), 13, '#fff', 700); });
   if (out.length) tx(svg, 290, 135, 'colouring ' + (i % out.length + 1) + ' of ' + out.length, 11, '#5f6670', 500, 'end');
   i++;
  }
  paint();
  var tk = H.token();
  timer = setInterval(function () { if (!H.alive(tk, el)) { clearInterval(timer); return; } paint(); }, H.reduce ? 4000 : 1100);
 }
 draw();
};

/* ---------- 3. the claw, and why it is the troublemaker ---------- */
VIZ.claw = function (el) {
 var svg = H.svgBox(el, 340, 160, 'The claw K one three, and a graph that contains it as an induced subgraph');
 var mode = 'claw';
 seg(el, 'Picture', [['claw', 'The claw'], ['induced', 'Find a claw'], ['notinduced', 'Not a claw']], mode, function (v) { mode = v; draw(); });
 var c = legend(el, '');
 function draw() {
  clear(svg);
  var P = { c: [170, 80], p: [90, 30], q: [250, 30], r: [170, 140], z: [300, 110] };
  var E = [['c', 'p'], ['c', 'q'], ['c', 'r']];
  if (mode === 'induced') E = E.concat([['q', 'z'], ['r', 'z']]);
  if (mode === 'notinduced') E = E.concat([['p', 'q']]);
  E.forEach(function (e) { var hot = (e[0] === 'c'); ln(svg, P[e[0]][0], P[e[0]][1], P[e[1]][0], P[e[1]][1], hot ? ORANGE : INK, hot ? 3.2 : 2.2); });
  Object.keys(P).forEach(function (k) { if (k === 'z' && mode !== 'induced') return; circ(svg, P[k][0], P[k][1], 12, k === 'c' ? ORANGE : '#fff', INK, 1.6); });
  if (mode === 'claw') c.innerHTML = 'The <b>claw</b> $K_{1,3}$: one centre joined to three tips, and <b>no links between the tips</b>. Its own chromatic symmetric function is not Schur-positive: $X_{K_{1,3}}=s_{31}-s_{22}+5s_{211}+8s_{1111}$ (computed for this page). That is why claws are banned in the conjecture.';
  if (mode === 'induced') c.innerHTML = 'Here the orange vertex and its three neighbours form a claw, even though the graph has more edges elsewhere. “Induced” means: look only at those four vertices and every edge among them. The tips have no links among themselves, so this graph is <b>not</b> claw-free.';
  if (mode === 'notinduced') c.innerHTML = 'Now two of the tips are joined. Those four vertices still contain the shape of a claw, but not as an <b>induced</b> subgraph, because a link between tips is present. A graph is claw-free when no centre has three neighbours that are pairwise unlinked.';
  H.math(c);
 }
 draw();
};

/* ---------- 4. (3+1)-free posets and incomparability graphs ---------- */
VIZ.poset31 = function (el) {
 var mode = '3+1';
 seg(el, 'Poset', [['3+1', 'The poset 3+1'], ['2+2', 'The poset 2+2']], mode, function (v) { mode = v; draw(); });
 var svg = H.svgBox(el, 340, 170, 'A small poset and its incomparability graph');
 var c = legend(el, '');
 function draw() {
  clear(svg);
  var P, E, I, pos;
  if (mode === '3+1') { P = { 1: [50, 140], 2: [50, 90], 3: [50, 40], 4: [110, 90] }; E = [[1, 2], [2, 3]]; }
  else { P = { 1: [40, 130], 2: [40, 60], 3: [110, 130], 4: [110, 60] }; E = [[1, 2], [3, 4]]; }
  tx(svg, 80, 165, 'poset', 11, '#5f6670', 500);
  E.forEach(function (e) { ln(svg, P[e[0]][0], P[e[0]][1], P[e[1]][0], P[e[1]][1], INK, 2); });
  Object.keys(P).forEach(function (k) { circ(svg, P[k][0], P[k][1], 11, '#fff', INK, 1.6); tx(svg, P[k][0], P[k][1] + 4.5, k, 12); });
  /* comparable = below or above via chains */
  var less = {}; E.forEach(function (e) { less[e[0] + '<' + e[1]] = 1; });
  if (mode === '3+1') less['1<3'] = 1;
  function comp(a, b) { return less[a + '<' + b] || less[b + '<' + a]; }
  pos = mode === '3+1' ? { 4: [250, 85], 1: [190, 140], 2: [250, 30], 3: [310, 140] } : { 1: [200, 40], 3: [300, 40], 2: [200, 130], 4: [300, 130] };
  ln(svg, 160, 20, 160, 150, GREY, 1, { 'stroke-dasharray': '4 4' });
  tx(svg, 250, 165, 'incomparability graph', 11, '#5f6670', 500);
  var keys = Object.keys(pos);
  keys.forEach(function (a) { keys.forEach(function (b) { if (a < b && !comp(a, b)) ln(svg, pos[a][0], pos[a][1], pos[b][0], pos[b][1], ORANGE, 2.6); }); });
  keys.forEach(function (k) { circ(svg, pos[k][0], pos[k][1], 11, '#fff', INK, 1.6); tx(svg, pos[k][0], pos[k][1] + 4.5, k, 12); });
  c.innerHTML = mode === '3+1' ? 'Left: a chain $1&lt;2&lt;3$ and a lone element $4$. Right: join two elements when the poset <b>cannot compare</b> them. Element $4$ is incomparable with all three, and $1,2,3$ are all comparable, so the result is exactly a claw. So “no $3+1$ inside the poset” is what keeps claws out of its graph: Gasharov’s graphs are a special family of claw-free graphs.' : 'The poset $2+2$ is two separate chains. Its incomparability graph is a square (a $4$-cycle), which is claw-free. Stanley’s conjecture asked whether every claw-free graph, not only those coming from posets, behaves like Gasharov’s family.';
  H.math(c);
 }
 draw();
};

/* ---------- 5. timeline ---------- */
VIZ.timeline = function (el) {
 var ev = [
  [1995, 'Stanley defines $X_G$ [3]'], [1996, 'Gasharov: $(3+1)$-free posets give Schur-positive graphs [1]'], [1998, 'Stanley records the claw-free conjecture [4]'],
  [1999, 'Gasharov: more special cases [2]'], [2025, 'Shelburne and van Willigenburg: generalized nets [7]'],
  [2026.55, '22 July: the example is posted in a public code repository'], [2026.56, '23 July: Matherne and Morales send in their preprint [5]'], [2026.58, '29 July: this paper, version 1'], [2026.64, '22 August: version 2 (the one shown here)']
 ];
 var svg = H.svgBox(el, 340, 120, 'Timeline from 1995 to 2026');
 var c = legend(el, 'Tap a dot.');
 var x0 = 20, x1 = 320;
 var XS = [20, 40, 80, 100, 200, 250, 272, 294, 316];
 function X(y) { var i = ev.map(function (e) { return e[0]; }).indexOf(y); return i >= 0 ? XS[i] : y === 1999 ? 100 : y === 2025 ? 200 : 250; }
 ln(svg, x0, 60, x1, 60, INK, 1.6);
 tx(svg, 150, 64, '//', 13, '#5f6670', 600);
 [[1995, '1995'], [1999, '1999'], [2025, '2025'], [2026.55, 'Jul 2026'], [2026.64, 'Aug']].forEach(function (t) { tx(svg, X(t[0]), 100, t[1], 10, '#5f6670', 500); });
 ev.forEach(function (e, i) {
  var gg = g(svg); gg.setAttribute('tabindex', '0'); gg.setAttribute('role', 'button'); gg.setAttribute('aria-label', window.plainMath(e[1]).replace(/ \[\d\]/g, ''));
  var cc = circ(gg, X(e[0]), 60 - (i >= 5 ? (i - 5) * 0 : 0), i >= 5 ? 7 : 6, i >= 5 ? ORANGE : ACCENT, '#fff', 1.5);
  gg.style.cursor = 'pointer';
  gg.onclick = gg.onfocus = gg.onmouseenter = function () { c.innerHTML = '<b>' + (e[0] > 2026 ? '2026' : e[0]) + '.</b> ' + e[1]; H.math(c); };
 });
 c.innerHTML = 'Twenty-eight years between the conjecture and its counterexample, then three busy weeks in 2026. Tap a dot.';
};
});
/* Stanley-22 reader pictures, part 2: the graph H, its line graph, claws, graph6, matchings. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.S22 || {}, U = H.S22U;
function seg() { return U.seg.apply(null, arguments); }
var INK = '#111216', GREY = '#c9c9c2', ORANGE = '#ea580c', ACCENT = '#2f3bff', TEAL = '#0f766e';

/* ---------- 6. building H, as a short film ---------- */
VIZ.buildH = function (el) {
 var groups = [['ab', 'bc', 'cd', 'da'], ['au', 'av', 'uv'], ['cx', 'cy', 'xy'], ['bl', 'dm']];
 var cols = [INK, ACCENT, TEAL, ORANGE];
 U.film(el, {
  w: 340, h: 230, dur: 16, label: 'Building the graph H from a square, two triangles and two pendant edges',
  setup: function (svg) {
   var st = { lines: {}, dots: {}, count: null };
   D.E.forEach(function (e) { var p = D.HV[e[0]], q = D.HV[e[1]]; st.lines[e] = U.ln(svg, p[0], p[1], q[0], q[1], INK, 2.6); });
   Object.keys(D.HV).forEach(function (v) { var gg = U.g(svg); U.circ(gg, D.HV[v][0], D.HV[v][1], 11, '#fff', INK, 1.8); U.tx(gg, D.HV[v][0], D.HV[v][1] + 4.5, U.vn(v), 13); st.dots[v] = gg; });
   st.count = U.tx(svg, 330, 225, '', 13, INK, 700, 'end');
   return st;
  },
  draw: function (st, t) {
   var starts = [0.5, 4, 7.5, 11], total = 0;
   groups.forEach(function (gr, k) {
    var f = U.phase(t, starts[k], starts[k] + 2.2);
    gr.forEach(function (e) {
     var p = D.HV[e[0]], q = D.HV[e[1]], L = st.lines[e];
     L.setAttribute('x2', U.lerp(p[0], q[0], f)); L.setAttribute('y2', U.lerp(p[1], q[1], f));
     L.setAttribute('stroke', cols[k]); L.style.opacity = f > 0 ? 1 : 0;
     if (f > 0.98) total++;
    });
   });
   var need = { a: 0, b: 0, c: 0, d: 0, u: 4, v: 4, x: 7.5, y: 7.5, l: 11, m: 11 };
   Object.keys(st.dots).forEach(function (v) { st.dots[v].style.opacity = t >= need[v] ? 1 : 0; });
   st.count.textContent = total ? total + ' edge' + (total > 1 ? 's' : '') : '';
  },
  caps: [[0, 'Start with a $4$-cycle $abcda$: four corners, four edges.'], [3.8, 'Attach a triangle at $a$: new vertices $u,v$ and edges $au,av,uv$.'], [7.3, 'Attach a triangle at the opposite corner $c$: edges $cx,cy,xy$.'], [10.8, 'Attach a pendant edge (an edge to a new dead-end vertex) at $b$ and at $d$: $b\\ell$ and $dm$.'], [14, 'Done: $10$ vertices and $4+3+3+2=12$ edges. Vertices $a$ and $c$ each touch $4$ edges, the most of any vertex.']]
 });
};

/* ---------- 7. from H to its line graph G = L(H) ---------- */
VIZ.linegraph = function (el) {
 var A = U.adjOf(D.E);
 var pairs = []; D.E.forEach(function (e, i) { A[i].forEach(function (j) { if (j > i) pairs.push([i, j]); }); });
 U.film(el, {
  w: 340, h: 230, dur: 18, label: 'Turning each edge of H into a vertex of the line graph G',
  setup: function (svg) {
   var st = { roots: [], links: [], dots: [], n: null };
   D.E.forEach(function (e) { var p = D.HV[e[0]], q = D.HV[e[1]]; st.roots.push(U.ln(svg, p[0], p[1], q[0], q[1], INK, 2.4)); });
   var gv = U.g(svg); Object.keys(D.HV).forEach(function (v) { U.circ(gv, D.HV[v][0], D.HV[v][1], 4, INK); });
   st.gv = gv;
   pairs.forEach(function (pr) { var p = U.mid(D.E[pr[0]]), q = U.mid(D.E[pr[1]]); st.links.push(U.ln(svg, p[0], p[1], q[0], q[1], ORANGE, 2)); });
   D.E.forEach(function (e) { var p = U.mid(e), gg = U.g(svg); U.circ(gg, p[0], p[1], 10, '#fff', ACCENT, 2); U.tx(gg, p[0], p[1] + 3.5, U.en(e), 9.5, ACCENT, 700); st.dots.push(gg); });
   st.n = U.tx(svg, 330, 225, '', 13, INK, 700, 'end');
   return st;
  },
  draw: function (st, t) {
   var fade = U.phase(t, 12, 14.5);
   st.roots.forEach(function (L) { L.style.opacity = 1 - 0.85 * fade; });
   st.gv.style.opacity = 1 - fade;
   st.dots.forEach(function (d, i) { d.style.opacity = U.phase(t, 1 + i * 0.25, 1.6 + i * 0.25); });
   var shown = 0;
   st.links.forEach(function (L, k) { var a = 5 + k * 0.28; var f = U.phase(t, a, a + 0.4); L.style.opacity = f; if (f > 0.9) shown++; });
   st.n.textContent = shown ? shown + ' link' + (shown > 1 ? 's' : '') : '';
  },
  caps: [[0, 'Each edge of $H$ becomes a vertex of $G=L(H)$, drawn at the middle of the edge.'], [4.8, 'Join two new vertices whenever the two edges <b>share an endpoint</b>. For example $ab$ and $bc$ meet at $b$.'], [12, 'Now let the old graph fade. What is left is the line graph $G$: $12$ vertices and $22$ links.'], [15.5, 'Each vertex of $H$ with $d$ edges makes $\\binom d2$ links: $6+6$ from $a$ and $c$, $3+3$ from $b$ and $d$, $1$ each from $u,v,x,y$. Total $22$.']]
 });
};

/* ---------- 8. tap a vertex of G and see its edge in H ---------- */
VIZ.gexplore = function (el) {
 var svg = H.svgBox(el, 340, 230, 'The line graph G drawn over H; tap a vertex');
 var c = U.legend(el, '');
 var A = U.adjOf(D.E), pick = 0;
 function draw() {
  U.clear(svg);
  D.E.forEach(function (e, i) { var p = D.HV[e[0]], q = D.HV[e[1]]; U.ln(svg, p[0], p[1], q[0], q[1], i === pick ? ORANGE : (A[pick].indexOf(i) >= 0 ? ACCENT : '#d4d4cc'), i === pick ? 5 : 3); });
  A.forEach(function (nb, i) { nb.forEach(function (j) { if (j > i) { var p = U.mid(D.E[i]), q = U.mid(D.E[j]); var on = (i === pick || j === pick); U.ln(svg, p[0], p[1], q[0], q[1], on ? ORANGE : '#9ca3af', on ? 2.2 : 1, on ? {} : { 'stroke-dasharray': '3 3' }); } }); });
  D.E.forEach(function (e, i) {
   var p = U.mid(e), gg = U.g(svg); gg.setAttribute('tabindex', '0'); gg.setAttribute('role', 'button'); gg.setAttribute('aria-label', 'vertex ' + U.en(e)); gg.style.cursor = 'pointer';
   var on = i === pick, nb = A[pick].indexOf(i) >= 0;
   U.circ(gg, p[0], p[1], 11, on ? ORANGE : nb ? ACCENT : '#fff', on ? ORANGE : nb ? ACCENT : INK, 1.6);
   U.tx(gg, p[0], p[1] + 3.5, U.en(e), 9.5, on || nb ? '#fff' : INK, 700);
   gg.onclick = function () { pick = i; draw(); };
   gg.onkeydown = function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); pick = i; draw(); } };
  });
  var e = D.E[pick];
  c.innerHTML = 'Vertex <b>' + U.en(e) + '</b> of $G$ is the edge ' + U.en(e) + ' of $H$ (orange). Its neighbours in $G$ are the ' + A[pick].length + ' edges that touch ' + U.vn(e[0]) + ' or ' + U.vn(e[1]) + ' (blue): ' + A[pick].map(function (j) { return U.en(D.E[j]); }).join(', ') + '. Tap another vertex.';
  H.math(c);
 }
 draw();
};

/* ---------- 9. hunting for a claw in G, and finding one in H ---------- */
VIZ.clawhunt = function (el) {
 var mode = 'G';
 seg(el, 'Graph', [['G', 'Line graph G'], ['H', 'Root graph H']], mode, function (v) { mode = v; centre = mode === 'G' ? 0 : 'a'; chosen = []; draw(); });
 var svg = H.svgBox(el, 340, 230, 'Pick a centre and three neighbours to test for a claw');
 var c = U.legend(el, '');
 var A = U.adjOf(D.E), centre = 0, chosen = [];
 var HA = {}; Object.keys(D.HV).forEach(function (v) { HA[v] = []; }); D.E.forEach(function (e) { HA[e[0]].push(e[1]); HA[e[1]].push(e[0]); });
 function draw() {
  U.clear(svg);
  if (mode === 'G') {
   A.forEach(function (nb, i) { nb.forEach(function (j) { if (j > i) { var p = U.mid(D.E[i]), q = U.mid(D.E[j]); var inC = chosen.indexOf(i) >= 0 && chosen.indexOf(j) >= 0; var spoke = (i === centre && chosen.indexOf(j) >= 0) || (j === centre && chosen.indexOf(i) >= 0); U.ln(svg, p[0], p[1], q[0], q[1], inC ? TEAL : spoke ? ORANGE : '#d4d4cc', inC ? 4 : spoke ? 3 : 1.4); } }); });
   D.E.forEach(function (e, i) {
    var p = U.mid(e), gg = U.g(svg); gg.style.cursor = 'pointer'; gg.setAttribute('tabindex', '0'); gg.setAttribute('role', 'button'); gg.setAttribute('aria-label', 'vertex ' + U.en(e));
    var isC = i === centre, isT = chosen.indexOf(i) >= 0, nb = A[centre].indexOf(i) >= 0;
    U.circ(gg, p[0], p[1], 11, isC ? ORANGE : isT ? '#fde68a' : '#fff', isC ? ORANGE : nb ? ORANGE : INK, isT ? 2.4 : 1.4);
    U.tx(gg, p[0], p[1] + 3.5, U.en(e), 9.5, isC ? '#fff' : INK, 700);
    gg.onclick = function () { tap(i); };
    gg.onkeydown = function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); tap(i); } };
   });
   var msg = 'Centre: <b>' + U.en(D.E[centre]) + '</b> (orange, tap any vertex to move it). Now tap three of its neighbours (orange rings). ';
   if (chosen.length === 3) {
    var links = []; for (var p2 = 0; p2 < 3; p2++) for (var q2 = p2 + 1; q2 < 3; q2++) if (A[chosen[p2]].indexOf(chosen[q2]) >= 0) links.push(U.en(D.E[chosen[p2]]) + '–' + U.en(D.E[chosen[q2]]));
    var e = D.E[centre];
    msg = 'The three tips ' + chosen.map(function (j) { return U.en(D.E[j]); }).join(', ') + ' each touch ' + U.vn(e[0]) + ' or ' + U.vn(e[1]) + '. Two of them must touch the same end, so they are linked (green): <b>' + links.join(', ') + '</b>. No claw here. Try again: it never works.';
   }
   c.innerHTML = msg;
  } else {
   D.E.forEach(function (e) { var p = D.HV[e[0]], q = D.HV[e[1]]; var spoke = (e[0] === centre && chosen.indexOf(e[1]) >= 0) || (e[1] === centre && chosen.indexOf(e[0]) >= 0); U.ln(svg, p[0], p[1], q[0], q[1], spoke ? ORANGE : '#9ca3af', spoke ? 4 : 2); });
   Object.keys(D.HV).forEach(function (v) {
    var p = D.HV[v], gg = U.g(svg); gg.style.cursor = 'pointer'; gg.setAttribute('tabindex', '0'); gg.setAttribute('role', 'button'); gg.setAttribute('aria-label', 'vertex ' + U.vn(v));
    var isC = v === centre, isT = chosen.indexOf(v) >= 0;
    U.circ(gg, p[0], p[1], 11, isC ? ORANGE : isT ? '#fde68a' : '#fff', INK, 1.6); U.tx(gg, p[0], p[1] + 4.5, U.vn(v), 13, isC ? '#fff' : INK);
    gg.onclick = function () { tap(v); };
    gg.onkeydown = function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); tap(v); } };
   });
   var m = 'In $H$ itself, try centre $' + U.vn(centre) + '$. Tap three of its neighbours.';
   if (chosen.length === 3) {
    var lk = []; for (var i2 = 0; i2 < 3; i2++) for (var j2 = i2 + 1; j2 < 3; j2++) if (HA[chosen[i2]].indexOf(chosen[j2]) >= 0) lk.push(U.vn(chosen[i2]) + U.vn(chosen[j2]));
    m = lk.length ? 'The tips ' + chosen.map(U.vn).join(', ') + ' include the link ' + lk.join(', ') + ', so this is not a claw. Try other tips.' : 'The tips ' + chosen.map(U.vn).join(', ') + ' have <b>no links among them</b>: this is a claw. So $H$ is not claw-free, but its line graph $G$ is. That switch is the whole trick.';
   }
   c.innerHTML = m;
  }
  H.math(c);
 }
 function tap(i) {
  if (mode === 'G') {
   if (i === centre) return;
   if (A[centre].indexOf(i) < 0) { centre = i; chosen = []; }
   else if (chosen.indexOf(i) >= 0) chosen.splice(chosen.indexOf(i), 1);
   else { if (chosen.length === 3) chosen = []; chosen.push(i); }
  } else {
   if (i === centre) return;
   if (HA[centre].indexOf(i) < 0) { centre = i; chosen = []; }
   else if (chosen.indexOf(i) >= 0) chosen.splice(chosen.indexOf(i), 1);
   else { if (chosen.length === 3) chosen = []; chosen.push(i); }
  }
  draw();
 }
 draw();
};

/* ---------- 10. reading a graph6 code ---------- */
VIZ.graph6 = function (el) {
 var code = 'K?`CRAWWUXIM';
 seg(el, 'Code', [['K?`CRAWWUXIM', 'G'], ['K?`CR@`bAbRB', 'G′']], code, function (v) { code = v; draw(); });
 var box = h('div', { 'class': 's22-g6' }); el.appendChild(box);
 var c = U.legend(el, '');
 function draw() {
  var n = code.charCodeAt(0) - 63, bits = [];
  for (var i = 1; i < code.length; i++) { var v = code.charCodeAt(i) - 63; for (var k = 5; k >= 0; k--) bits.push((v >> k) & 1); }
  var cells = code.split('').map(function (ch, i) { var v = ch.charCodeAt(0) - 63; return '<span class="g6c' + (i ? '' : ' first') + '"><b>' + H.esc(ch) + '</b><small>' + (ch.charCodeAt(0)) + '−63=' + v + '</small>' + (i ? '<code>' + ('00000' + v.toString(2)).slice(-6) + '</code>' : '<code>n=' + v + '</code>') + '</span>'; }).join('');
  var edges = 0, k2 = 0, rows = '';
  var M = []; for (var a = 0; a < n; a++) { M.push([]); for (var b = 0; b < n; b++) M[a].push(0); }
  for (var j = 1; j < n; j++) for (var i3 = 0; i3 < j; i3++) { if (bits[k2]) { M[i3][j] = M[j][i3] = 1; edges++; } k2++; }
  for (var r = 0; r < n; r++) rows += '<tr>' + M[r].map(function (x, cc) { return '<td class="' + (cc === r ? 'dg' : x ? 'on' : '') + '"></td>'; }).join('') + '</tr>';
  box.innerHTML = '<div class="g6chars">' + cells + '</div><table class="g6m" aria-label="Adjacency matrix">' + rows + '</table>';
  c.innerHTML = 'Each character stands for a number: its computer code minus $63$. The first, “K”, gives $75-63=12$ vertices. Every other character gives $6$ bits. Read the bits in order down the columns above the diagonal of the $12\\times12$ table: $1$ means “joined”. That is $66$ yes-or-no answers, and the filled squares show <b>' + edges + ' edges</b>. Graph6 is just a compact way to type a graph into a computer; the same graph can have other codes if its vertices are numbered differently.';
  H.math(c);
 }
 draw();
};

/* ---------- 11. matchings in H are stable sets in G ---------- */
VIZ.matching = function (el) {
 var svg = H.svgBox(el, 340, 230, 'Pick edges of H that share no endpoint');
 var row = U.row(el);
 var on = {}, c = U.legend(el, '');
 U.btn(row, 'Clear', function () { on = {}; draw(); });
 U.btn(row, 'Show a matching of size 4', function () { on = { uv: 1, xy: 1, bl: 1, dm: 1 }; draw(); });
 function draw() {
  U.clear(svg);
  var used = {}; Object.keys(on).forEach(function (e) { used[e[0]] = (used[e[0]] || 0) + 1; used[e[1]] = (used[e[1]] || 0) + 1; });
  D.E.forEach(function (e, i) {
   var p = D.HV[e[0]], q = D.HV[e[1]], o = !!on[e];
   var clash = o && (used[e[0]] > 1 || used[e[1]] > 1);
   var L = U.ln(svg, p[0], p[1], q[0], q[1], clash ? ORANGE : o ? ACCENT : '#c9c9c2', o ? 6 : 3);
   var hit = U.ln(svg, p[0], p[1], q[0], q[1], 'transparent', 18); hit.style.cursor = 'pointer';
   hit.setAttribute('tabindex', '0'); hit.setAttribute('role', 'button'); hit.setAttribute('aria-label', 'edge ' + U.en(e));
   hit.onclick = function () { if (on[e]) delete on[e]; else on[e] = 1; draw(); };
   hit.onkeydown = function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); hit.onclick(); } };
  });
  Object.keys(D.HV).forEach(function (v) { var p = D.HV[v]; U.circ(svg, p[0], p[1], 9, used[v] > 1 ? ORANGE : used[v] ? ACCENT : '#fff', INK, 1.4); U.tx(svg, p[0], p[1] + 4, U.vn(v), 11, used[v] ? '#fff' : INK); });
  var k = Object.keys(on).length, bad = Object.keys(used).some(function (v) { return used[v] > 1; });
  c.innerHTML = k === 0 ? 'Tap edges of $H$ to choose them. A <b>matching</b> is a set of edges with no shared endpoints. In $G$, the same set is a <b>stable set</b>: vertices with no links between them, which may all get the same colour.' :
   bad ? 'Two chosen edges share an endpoint (orange), so this is not a matching. In $G$ those two vertices are linked, so they could not share a colour.' :
   'A matching of size <b>' + k + '</b>' + (k === 4 ? '. That is the most possible (Lemma 2). Try to find a fifth edge that fits: you will not.' : '. Can you reach $4$? Can you reach $5$?');
  H.math(c);
 }
 draw();
};

/* ---------- 12. Lemma 2's proof as a film ---------- */
VIZ.lemma2 = function (el) {
 U.film(el, {
  w: 340, h: 252, dur: 20, label: 'Why H has no matching of five edges',
  setup: function (svg) {
   var st = { L: {}, V: {} };
   D.E.forEach(function (e) { var p = D.HV[e[0]], q = D.HV[e[1]]; st.L[e] = U.ln(svg, p[0], p[1], q[0], q[1], '#c9c9c2', 3); });
   Object.keys(D.HV).forEach(function (v) { var gg = U.g(svg), c = U.circ(gg, D.HV[v][0], D.HV[v][1], 11, '#fff', INK, 1.6); U.tx(gg, D.HV[v][0], D.HV[v][1] + 4.5, U.vn(v), 13); st.V[v] = { g: gg, c: c }; });
   st.big = U.tx(svg, 170, 246, '', 13, INK, 700, 'middle');
   return st;
  },
  draw: function (st, t) {
   var four = ['uv', 'xy', 'bl', 'dm'];
   D.E.forEach(function (e) { var L = st.L[e]; L.setAttribute('stroke', '#c9c9c2'); L.setAttribute('stroke-width', 3); L.style.opacity = 1; });
   Object.keys(st.V).forEach(function (v) { st.V[v].c.setAttribute('fill', '#fff'); st.V[v].g.style.opacity = 1; });
   st.big.textContent = '';
   if (t < 5) { four.forEach(function (e, i) { if (t > 0.5 + i * 0.8) { st.L[e].setAttribute('stroke', ACCENT); st.L[e].setAttribute('stroke-width', 6); } }); if (t > 3.8) st.big.textContent = '4 edges, no shared ends'; }
   else if (t < 9) { Object.keys(st.V).forEach(function (v) { st.V[v].c.setAttribute('fill', t > 5.5 ? '#fde68a' : '#fff'); }); st.big.textContent = t > 5.5 ? '10 vertices → 5 edges would use them all' : ''; }
   else if (t < 13) { ['bl', 'dm'].forEach(function (e) { st.L[e].setAttribute('stroke', ACCENT); st.L[e].setAttribute('stroke-width', 6); }); ['l', 'm'].forEach(function (v) { st.V[v].c.setAttribute('fill', '#fde68a'); }); st.big.textContent = 'ℓ and m have only one edge each'; }
   else {
    var f = U.phase(t, 13, 14.5);
    ['b', 'd', 'l', 'm'].forEach(function (v) { st.V[v].g.style.opacity = 1 - 0.85 * f; });
    D.E.forEach(function (e) { if (/[bdlm]/.test(e)) st.L[e].style.opacity = 1 - 0.85 * f; });
    ['au', 'av', 'uv', 'cx', 'cy', 'xy'].forEach(function (e) { st.L[e].setAttribute('stroke', t > 15 ? ORANGE : INK); });
    st.big.textContent = t > 15 ? 'a triangle has 3 vertices: one is always left over' : '';
   }
  },
  caps: [[0, 'First, a matching of size $4$: $uv,\\ xy,\\ b\\ell,\\ dm$. No two of these edges share an end.'], [5, 'Could there be $5$? Each edge uses $2$ vertices and $H$ has $10$, so $5$ edges would have to use <b>every</b> vertex. That is called a perfect matching.'], [9, 'The dead-end vertices $\\ell$ and $m$ each have only one edge, so a perfect matching must use $b\\ell$ and $dm$.'], [13, 'Remove $b,\\ell,d,m$. What is left is two separate triangles, $\\{a,u,v\\}$ and $\\{c,x,y\\}$.'], [15, 'A triangle has an odd number of vertices, so its edges can never pair them all up. Contradiction: no matching of size $5$. The matching number is $4$. ∎']]
 });
};
});
/* Stanley-22 reader pictures, part 3: colourings, the count of 224, and the signs. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.S22 || {}, U = H.S22U;
function seg() { return U.seg.apply(null, arguments); }
var COL = U.COL, INK = '#111216', ORANGE = '#ea580c', ACCENT = '#2f3bff', TEAL = '#0f766e';
function colouredRoot(svg, E, lab, o) {
 o = o || {};
 E.forEach(function (e, i) {
  var p = D.HV[e[0]], q = D.HV[e[1]], c = lab[i];
  var L = U.ln(svg, p[0], p[1], q[0], q[1], c == null ? '#c9c9c2' : COL[c], c == null ? 3 : 5.5);
  if (o.dash && o.dash(i)) L.setAttribute('stroke-dasharray', '2 6');
  if (c != null) { var m = U.mid(e); U.circ(svg, m[0], m[1], 8, '#fff', COL[c], 1.6); U.tx(svg, m[0], m[1] + 3.8, String(c + 1), 10, COL[c], 800); }
  if (o.onEdge) {
   var hit = U.ln(svg, p[0], p[1], q[0], q[1], 'transparent', 20); hit.style.cursor = 'pointer';
   hit.setAttribute('tabindex', '0'); hit.setAttribute('role', 'button'); hit.setAttribute('aria-label', 'edge ' + U.en(e) + (c == null ? ', no colour' : ', colour ' + (c + 1)));
   hit.onclick = function () { o.onEdge(i); };
   hit.onkeydown = function (ev) { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); o.onEdge(i); } };
  }
 });
 var OFF = { a: [0, -11], c: [0, -11], b: [13, 4], d: [13, 4], u: [-12, 4], v: [-12, 4], x: [12, 4], y: [12, 4], l: [12, 4], m: [12, 4] };
 Object.keys(D.HV).forEach(function (v) { var p = D.HV[v]; U.circ(svg, p[0], p[1], 4.5, INK); U.tx(svg, p[0] + OFF[v][0], p[1] + OFF[v][1], U.vn(v), 11.5, '#30343b', 700); });
}
function monoTex(cnt) { return cnt.map(function (e, i) { return e ? 'x_{' + (i + 1) + '}' + (e > 1 ? '^{' + e + '}' : '') : ''; }).join(''); }
function typeOf(cnt) { return cnt.filter(function (x) { return x; }).sort(function (a, b) { return b - a; }); }

/* ---------- 13. colour the edges of H yourself ---------- */
VIZ.colouring = function (el) {
 var lab = D.E.map(function () { return null; });
 var svg = H.svgBox(el, 340, 230, 'Colour the edges of H; edges that meet must differ');
 var r = U.row(el), c = U.legend(el, '');
 U.btn(r, 'Clear', function () { lab = D.E.map(function () { return null; }); draw(); });
 U.btn(r, 'A random proper colouring', function () { var all = U.allCol('G'); lab = all[Math.floor(Math.random() * all.length)].slice(); draw(); }, true);
 var A = U.adjOf(D.E);
 function draw() {
  U.clear(svg);
  colouredRoot(svg, D.E, lab, { onEdge: function (i) { lab[i] = lab[i] == null ? 0 : lab[i] === 3 ? null : lab[i] + 1; draw(); }, dash: function (i) { return lab[i] != null && A[i].some(function (j) { return lab[j] === lab[i]; }); } });
  var bad = []; D.E.forEach(function (e, i) { A[i].forEach(function (j) { if (j > i && lab[i] != null && lab[i] === lab[j]) bad.push(U.en(D.E[i]) + ' and ' + U.en(D.E[j])); }); });
  var done = lab.every(function (x) { return x != null; });
  var cnt = [0, 0, 0, 0]; lab.forEach(function (x) { if (x != null) cnt[x]++; });
  var all = U.allCol('G');
  var same = done && !bad.length ? all.filter(function (cl) { var k = U.countsOf(cl, 4); return k.join() === cnt.join(); }).length : 0;
  c.innerHTML = bad.length ? 'Clash: ' + bad[0] + ' meet but share a colour (dotted). In $G$ these two vertices are linked.' :
   !done ? 'Tap an edge to give it colour 1, 2, 3 or 4 (tap again to change). Edges that meet at a vertex must get different colours. This is the same as colouring the vertices of $G$ properly. ' + lab.filter(function (x) { return x != null; }).length + ' of 12 coloured.' :
   'A proper colouring. Colour counts $(' + cnt.join(',') + ')$, so it contributes the monomial $' + monoTex(cnt) + '$ to $X_G$. Of all <b>' + U.num(all.length) + '</b> proper colourings with these four named colours, <b>' + U.num(same) + '</b> give exactly this monomial (counted in your browser just now). Its type, the counts sorted, is $(' + typeOf(cnt).join(',') + ')$.';
  H.math(c);
 }
 draw();
};

/* ---------- 14. normalising: the four edges at a fix the names of the colours ---------- */
VIZ.normal = function (el) {
 var aE = ['ab', 'da', 'au', 'av'];
 U.film(el, {
  w: 340, h: 250, dur: 16, label: 'Renaming colours so the edges at a read 1, 2, 3, 4',
  setup: function (svg) {
   var idx = aE.map(function (e) { return D.E.indexOf(e); });
   var base = U.allCol('G').filter(function (cl) { return cl[idx[0]] === 2 && cl[idx[1]] === 0 && cl[idx[2]] === 3 && cl[idx[3]] === 1; })[7];
   return { svg: svg, base: base, idx: idx };
  },
  draw: function (st, t) {
   var svg = st.svg; U.clear(svg);
   var base = st.base, idx = st.idx;
   var ren = {}; idx.forEach(function (i, k) { ren[base[i]] = k; });
   var after = base.map(function (x) { return ren[x]; });
   var f = t < 6 ? 0 : t < 10 ? U.phase(t, 6, 9) : 1;
   var lab = f < 0.5 ? base : after;
   colouredRoot(svg, D.E, lab.map(function (x, i) { return (t < 2 && idx.indexOf(i) < 0) ? null : x; }));
   idx.forEach(function (i) { var m = U.mid(D.E[i]); U.circ(svg, m[0], m[1], 12, 'none', INK, t > 2 && t < 6 ? 2 : 0); });
   if (t > 10) U.tx(svg, 170, 244, 'one of 4! = 24 colourings of this split', 11, '#5f6670', 600, 'middle');
  },
  caps: [[0, 'Vertex $a$ touches four edges: $ab,ad,au,av$. They all meet at $a$, so in any proper colouring they get <b>four different colours</b>.'], [2, 'Here is one proper colouring. The four edges at $a$ (circled) use all four colours, but in some jumbled order.'], [6, 'Rename the colours so that $ab$ gets $1$, $ad$ gets $2$, $au$ gets $3$ and $av$ gets $4$. The <b>split</b> of the edges into four groups does not change.'], [10, 'Every split of the edges into $4$ matchings can be named this way in exactly one way. So counting named-this-way colourings counts the splits themselves, each once.']]
 });
};

/* ---------- 15. the fourteen permutations p ---------- */
VIZ.perms = function (el) {
 var all = []; (function rec(a, rest) { if (!rest.length) { all.push(a); return; } rest.forEach(function (x, i) { rec(a.concat([x]), rest.slice(0, i).concat(rest.slice(i + 1))); }); })([], [1, 2, 3, 4]);
 var mode = 'all';
 seg(el, 'Show', [['all', 'All 24'], ['one', 'p₁ = 1'], ['two', 'p₂ = 2'], ['both', 'both'], ['left', 'The 14 left']], mode, function (v) { mode = v; draw(); });
 var box = h('div', { 'class': 's22-perms' }); el.appendChild(box);
 var c = U.legend(el, '');
 function draw() {
  box.innerHTML = all.map(function (p) {
   var b1 = p[0] === 1, b2 = p[1] === 2, cls = '';
   if (mode === 'one' && b1) cls = 'x1'; if (mode === 'two' && b2) cls = 'x2'; if (mode === 'both' && b1 && b2) cls = 'x3';
   if (mode === 'left') cls = (b1 || b2) ? 'gone' : 'keep';
   return '<span class="pp ' + cls + '">' + p.join('') + '</span>';
  }).join('');
  var t = { all: 'The $4!=24$ ways to give the labels $1,2,3,4$ to the edges $bc,cd,cx,cy$ at $c$, written as $p_1p_2p_3p_4$.', one: '$p_1=1$ would give $bc$ the same label as $ab$, but they meet at $b$. That rules out the $3!=6$ orders that start with $1$.', two: '$p_2=2$ would give $cd$ the same label as $ad$, but they meet at $d$. Another $6$ orders.', both: 'The $2$ orders $1234$ and $1243$ break both rules, so they were crossed out twice. Add them back once.', left: 'So $24-6-6+2=14$ orders are allowed. This “subtract, subtract, add back” is called inclusion–exclusion.' }[mode];
  c.innerHTML = t; H.math(c);
 }
 draw();
};

/* ---------- 16. explore the 224 labelled partitions and fill the table ---------- */
VIZ.explorer = function (el) {
 var perms = []; (function rec(a, rest) { if (!rest.length) { if (a[0] !== 1 && a[1] !== 2) perms.push(a); return; } rest.forEach(function (x, i) { rec(a.concat([x]), rest.slice(0, i).concat(rest.slice(i + 1))); }); })([], [1, 2, 3, 4]);
 var pi = 0, bits = 0;
 var top = U.row(el);
 var sel = h('select', { 'aria-label': 'Permutation p' }); perms.forEach(function (p, i) { var o = h('option', { value: String(i) }, 'p = ' + p.join('')); sel.appendChild(o); }); top.appendChild(sel);
 sel.onchange = function () { pi = +sel.value; draw(); };
 var svg = H.svgBox(el, 340, 230, 'One labelled partition of the edges of H into four matchings');
 var r2 = U.row(el);
 var choiceBox = h('div', { 'class': 's22-choices' }); r2.appendChild(choiceBox);
 var c = U.legend(el, '');
 var tab = h('div', {}); el.appendChild(tab);
 var r3 = U.row(el);
 var runBtn = U.btn(r3, 'Count all 224', function () { runAll(); }, true);
 var tally = null;
 function labelsFor(p, b) {
  var L = {}; ['ab', 'da', 'au', 'av'].forEach(function (e, k) { L[e] = k; });
  ['bc', 'cd', 'cx', 'cy'].forEach(function (e, k) { L[e] = p[k] - 1; });
  var rest = ['bl', 'dm', 'uv', 'xy'], opts = [];
  rest.forEach(function (e, k) {
   var o = [0, 1, 2, 3].filter(function (x) { return Object.keys(L).every(function (f) { return !(U.meets(e, f) && L[f] === x); }); });
   opts.push(o); L[e] = o[(b >> k) & 1];
  });
  return { lab: D.E.map(function (e) { return L[e]; }), opts: opts, rest: rest };
 }
 function typeKey(lab) { var cnt = U.countsOf(lab, 4); return typeOf(cnt).join(''); }
 function draw() {
  U.clear(svg);
  var R = labelsFor(perms[pi], bits);
  colouredRoot(svg, D.E, R.lab);
  choiceBox.innerHTML = '';
  R.rest.forEach(function (e, k) {
   var b = h('button', { type: 'button', 'class': 'btn' }, U.en(e) + ': ' + (R.opts[k][(bits >> k) & 1] + 1) + ' <small>(or ' + (R.opts[k][1 - ((bits >> k) & 1)] + 1) + ')</small>');
   b.onclick = function () { H.token(); bits ^= (1 << k); draw(); };
   choiceBox.appendChild(b);
  });
  var cnt = U.countsOf(R.lab, 4);
  c.innerHTML = 'With $p=' + perms[pi].join('') + '$, each of $b\\ell,dm,uv,xy$ has two allowed labels; tap one to switch. Group sizes $(' + cnt.join(',') + ')$, type $(' + typeOf(cnt).join(',') + ')$. This is choice ' + (bits + 1) + ' of $16$ for this $p$.';
  H.math(c);
  showTable();
 }
 function showTable() {
  var types = ['4422', '4332', '3333'];
  var rows = tally ? tally : null;
  var html = '<table class="tbl"><tr><th>$p$</th>' + types.map(function (t) { return '<th>$(' + t.split('').join(',') + ')$</th>'; }).join('') + '</tr>';
  if (rows) {
   rows.forEach(function (rr, i) { html += '<tr' + (i === pi ? ' class="hi"' : '') + '><td>' + perms[i].join('') + '</td>' + types.map(function (t) { return '<td>' + (rr[t] || 0) + '</td>'; }).join('') + '</tr>'; });
   var tot = {}; rows.forEach(function (rr) { types.forEach(function (t) { tot[t] = (tot[t] || 0) + (rr[t] || 0); }); });
   html += '<tr><td><b>total</b></td>' + types.map(function (t) { return '<td><b>' + (tot[t] || 0) + '</b></td>'; }).join('') + '</tr>';
  }
  html += '</table>';
  tab.innerHTML = rows ? '<div class="vscroll">' + html + '</div>' : '';
  H.math(tab);
 }
 async function runAll() {
  var tk = H.token();
  tally = perms.map(function () { return {}; });
  for (var i = 0; i < perms.length; i++) {
   for (var b = 0; b < 16; b++) {
    var R = labelsFor(perms[i], b), k = typeKey(R.lab);
    tally[i][k] = (tally[i][k] || 0) + 1;
   }
   pi = i; bits = 15; sel.value = String(i); draw();
   await H.sleep(260);
   if (!H.alive(tk, el)) return;
  }
  c.innerHTML = 'All $14\\times16=224$ labelled partitions counted. Only three types appear, and the totals $32,\\ 160,\\ 32$ match the paper’s table. $2134$ and $2143$ give $4,8,4$; every other $p$ gives $2,12,2$.';
  H.math(c);
 }
 draw();
};

/* ---------- 17. from unordered splits to monomial coefficients ---------- */
VIZ.mcoef = function (el) {
 var which = '4332';
 seg(el, 'Type', [['4422', '(4,4,2,2)'], ['4332', '(4,3,3,2)'], ['3333', '(3,3,3,3)']], which, function (v) { which = v; draw(); });
 var svg = H.svgBox(el, 340, 120, 'Ways to give colour names to the blocks of one split');
 var c = U.legend(el, '');
 function draw() {
  U.clear(svg);
  var lam = which.split('').map(Number), N = { '4422': 32, '4332': 160, '3333': 32 }[which];
  /* blocks as boxes; blocks of equal size can swap colours */
  var x = 20;
  lam.forEach(function (sz, i) {
   var w = sz * 18 + 10;
   s('rect', { x: x, y: 30, width: w, height: 30, rx: 8, fill: '#fff', stroke: U.COL[i], 'stroke-width': 2.4 }, svg);
   for (var k = 0; k < sz; k++) U.circ(svg, x + 14 + k * 18, 45, 5, U.COL[i]);
   U.tx(svg, x + w / 2, 80, 'colour ' + (i + 1), 11, U.COL[i], 700);
   x += w + 14;
  });
  var mult = {}; lam.forEach(function (v) { mult[v] = (mult[v] || 0) + 1; });
  var f = 1, parts = []; Object.keys(mult).forEach(function (k) { var m = mult[k], ff = 1; for (var i = 2; i <= m; i++) ff *= i; f *= ff; if (m > 1) parts.push(m + '!'); });
  U.tx(svg, 20, 110, 'blocks of the same size can swap colours: ' + (parts.length ? parts.join(' × ') + ' = ' + f + ' ways' : 'no swaps'), 12, INK, 600, 'start');
  c.innerHTML = 'There are $N_{' + which + '}=' + N + '$ unordered splits of this type. The coefficient of $m_{' + which + '}$ counts colourings in which colour $1$ is used $' + lam[0] + '$ times, colour $2$ is used $' + lam[1] + '$ times, and so on. Given a split, the block of size ' + lam[0] + ' must get colour 1, but blocks of <b>equal size</b> can trade colours. So $[m_{' + which + '}]=' + N + '\\times' + f + '=' + (N * f) + '$.';
  H.math(c);
 }
 draw();
};

/* ---------- 18. the dominance order on the shapes that matter ---------- */
VIZ.dominance = function (el) {
 var shapes = [[4, 4, 4], [4, 4, 3, 1], [4, 4, 2, 2], [4, 3, 3, 2], [3, 3, 3, 3]];
 var val = { '444': 0, '4431': 0, '4422': 128, '4332': 320, '3333': 768 };
 var pick = 4;
 var svg = H.svgBox(el, 340, 150, 'Five Young diagrams in dominance order');
 var c = U.legend(el, '');
 function draw() {
  U.clear(svg);
  shapes.forEach(function (p, i) {
   var x0 = 10 + i * 66, gg = U.g(svg); gg.style.cursor = 'pointer'; gg.setAttribute('tabindex', '0'); gg.setAttribute('role', 'button'); gg.setAttribute('aria-label', 'shape ' + p.join(','));
   p.forEach(function (len, r) { for (var k = 0; k < len; k++) s('rect', { x: x0 + k * 12, y: 20 + r * 12, width: 11, height: 11, rx: 2, fill: i === pick ? '#fde68a' : '#dbeafe', stroke: i === pick ? '#b45309' : '#2563eb', 'stroke-width': 1 }, gg); });
   U.tx(gg, x0 + 24, 90, '(' + p.join(',') + ')', 10.5, INK, 600);
   U.tx(gg, x0 + 24, 108, 'm = ' + val[p.join('')], 10.5, val[p.join('')] ? ACCENT : '#9ca3af', 700);
   if (i < 4) U.tx(svg, x0 + 58, 50, '▷', 14, '#9ca3af', 500);
   gg.onclick = function () { pick = i; draw(); }; gg.onkeydown = function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pick = i; draw(); } };
  });
  U.tx(svg, 330, 140, 'higher ◀  ·  ▶ lower', 11, '#5f6670', 500, 'end');
  var p = shapes[pick], sums = []; p.reduce(function (a, b) { sums.push(a + b); return a + b; }, 0);
  c.innerHTML = 'All five shapes have $12$ boxes in at most $4$ rows of at most $4$. Running totals of row lengths for $(' + p.join(',') + ')$: $' + sums.join(',\\ ') + '$. One shape <b>dominates</b> another when its running totals are never smaller; each shape here dominates every shape to its right. The coefficients $[m_\\lambda]X_G$ below each shape come from §2.2; the two highest are $0$.';
  H.math(c);
 }
 draw();
};

/* ---------- 19. the Kostka numbers, by listing tableaux ---------- */
VIZ.tableaux = function (el) {
 var pairs = [[[4, 4, 2, 2], [4, 3, 3, 2]], [[4, 4, 2, 2], [3, 3, 3, 3]], [[4, 3, 3, 2], [3, 3, 3, 3]]], pk = 1;
 seg(el, 'Kostka number', [[0, 'K(4422, 4332)'], [1, 'K(4422, 3333)'], [2, 'K(4332, 3333)']], pk, function (v) { pk = v; draw(); });
 var box = h('div', { 'class': 's22-tabx' }); el.appendChild(box);
 var c = U.legend(el, '');
 function ssyt(shape, content) {
  var out = [], T = shape.map(function (l) { return new Array(l).fill(0); });
  var cells = []; shape.forEach(function (l, r) { for (var k = 0; k < l; k++) cells.push([r, k]); });
  var left = content.slice();
  (function rec(i) {
   if (i === cells.length) { out.push(T.map(function (r) { return r.slice(); })); return; }
   var r = cells[i][0], k = cells[i][1];
   for (var v = 1; v <= content.length; v++) {
    if (!left[v - 1]) continue;
    if (k > 0 && T[r][k - 1] > v) continue;
    if (r > 0 && T[r - 1][k] >= v) continue;
    T[r][k] = v; left[v - 1]--; rec(i + 1); left[v - 1]++; T[r][k] = 0;
   }
  })(0);
  return out;
 }
 function draw() {
  var sh = pairs[pk][0], ct = pairs[pk][1], L = ssyt(sh, ct);
  box.innerHTML = L.map(function (T) { return '<table class="ytab">' + T.map(function (r) { return '<tr>' + r.map(function (v) { return '<td class="c' + v + '">' + v + '</td>'; }).join('') + '</tr>'; }).join('') + '</table>'; }).join('');
  var words = ['ones', 'twos', 'threes', 'fours'];
  c.innerHTML = 'Fill the shape $(' + sh.join(',') + ')$ with ' + ct.map(function (n, i) { return n + ' ' + words[i]; }).join(', ') + ', so that each row never goes down and each column goes strictly up. These are <b>semistandard tableaux</b>. Your browser found <b>' + L.length + '</b>, so $K_{(' + sh.join(',') + '),(' + ct.join(',') + ')}=' + L.length + '$.';
  H.math(c);
 }
 draw();
};
});
/* Stanley-22 reader pictures, part 4: the signs, the full expansion, the census, the second graph. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.S22 || {}, U = H.S22U;
function seg() { return U.seg.apply(null, arguments); }
var INK = '#111216', ORANGE = '#ea580c', ACCENT = '#2f3bff', TEAL = '#0f766e';

/* ---------- 20. triangular inversion as a film ---------- */
VIZ.inversion = function (el) {
 var Y0 = 150, SC = 0.16;
 U.film(el, {
  w: 340, h: 230, dur: 20, label: 'Peeling Schur functions off the monomial coefficients, from the top shape down',
  setup: function (svg) {
   var st = { bars: [], labs: [], vals: [] };
   U.ln(svg, 20, Y0, 330, Y0, INK, 1.3);
   ['(4,4,2,2)', '(4,3,3,2)', '(3,3,3,3)'].forEach(function (nm, i) {
    var x = 50 + i * 100;
    st.bars.push(s('rect', { x: x, y: Y0, width: 52, height: 0, rx: 4, fill: ACCENT }, svg));
    U.tx(svg, x + 26, 200, nm, 11, INK, 600);
    st.vals.push(U.tx(svg, x + 26, Y0 - 6, '', 13, INK, 700));
   });
   st.note = U.tx(svg, 330, 225, '', 11.5, '#5f6670', 600, 'end');
   return st;
  },
  draw: function (st, t) {
   var m = [128, 320, 768];
   var v = m.slice();
   var f1 = U.phase(t, 6, 8.5), f2 = U.phase(t, 10, 12.5), f3 = U.phase(t, 13.5, 16);
   v[1] = 320 - 128 * f1;
   v[2] = 768 - 256 * f2 - 576 * f3;
   var grow = U.phase(t, 0.5, 3);
   v.forEach(function (x, i) {
    x = x * (i === 0 ? grow : i === 1 ? grow : grow);
    var hgt = Math.abs(x) * SC, b = st.bars[i];
    b.setAttribute('y', x >= 0 ? Y0 - hgt : Y0); b.setAttribute('height', hgt);
    b.setAttribute('fill', x < 0 ? ORANGE : (i === 0 && t > 4) || (i === 1 && t > 9) ? TEAL : ACCENT);
    var lab = Math.round(x);
    st.vals[i].textContent = (lab < 0 ? '−' : '') + Math.abs(lab);
    st.vals[i].setAttribute('y', x >= 0 ? Y0 - hgt - 6 : Y0 + hgt + 16);
   });
   st.note.textContent = t < 4 ? 'monomial coefficients' : t < 9 ? 's(4,4,2,2) = 128' : t < 13 ? 's(4,3,3,2) = 320 − 1·128 = 192' : 's(3,3,3,3) = 768 − 2·128 − 3·192';
  },
  caps: [[0, 'Start with the monomial coefficients from §2.2: $128$, $320$ and $768$ (blue bars). Higher shapes all have coefficient $0$.'], [4, 'The highest shape left is $(4,4,2,2)$. Nothing above it can contribute, so $[s_{4422}]=128$ (green: settled).'], [6, 'Each copy of $s_{4422}$ contains $K_{4422,4332}=1$ copy of $m_{4332}$. Remove it: $320-128=192=[s_{4332}]$.'], [10, 'Now $(3,3,3,3)$. Each $s_{4422}$ contains $2$ copies of $m_{3333}$: remove $2\\times128=256$.'], [13.5, 'Each $s_{4332}$ contains $3$ copies: remove $3\\times192=576$. The bar goes <b>below zero</b>.'], [16.5, '$768-256-576=-64$. A count of colourings has turned into a negative Schur coefficient. The conjecture is false.']]
 });
};

/* ---------- 21. the same number by the Vandermonde (bialternant) route ---------- */
VIZ.vandermonde = function (el) {
 var which = 'G';
 seg(el, 'Graph', [['G', 'G (this paper)'], ['Gp', 'G′']], which, function (v) { which = v; draw(); });
 var box = h('div', {}); el.appendChild(box);
 var c = U.legend(el, '');
 function draw() {
  var cols = U.allCol(which), N = {};
  cols.forEach(function (cl) { var k = U.countsOf(cl, 4).join(','); N[k] = (N[k] || 0) + 1; });
  var perms = []; (function rec(a, rest) { if (!rest.length) { perms.push(a); return; } rest.forEach(function (x, i) { rec(a.concat([x]), rest.slice(0, i).concat(rest.slice(i + 1))); }); })([], [3, 2, 1, 0]);
  var total = 0, rows = '';
  perms.forEach(function (p) {
   var inv = 0; for (var i = 0; i < 4; i++) for (var j = i + 1; j < 4; j++) if (p[i] < p[j]) inv++;
   var sign = inv % 2 ? -1 : 1, need = [6 - p[0], 5 - p[1], 4 - p[2], 3 - p[3]];
   var n = need.some(function (x) { return x < 0; }) ? 0 : (N[need.join(',')] || 0);
   total += sign * n;
   rows += '<tr' + (n ? ' class="hi"' : '') + '><td>' + p.join(' ') + '</td><td>' + (sign > 0 ? '+' : '−') + '</td><td>' + need.join(' ') + '</td><td>' + (n ? (sign > 0 ? '+' : '−') + U.num(n) : '0') + '</td></tr>';
  });
  box.innerHTML = '<div class="vscroll"><table class="tbl"><tr><th>powers from $\\Delta$</th><th>sign</th><th>colour counts</th><th>contribution</th></tr>' + rows + '<tr><td colspan="3"><b>total</b></td><td><b>' + U.num(total) + '</b></td></tr></table></div>';
  c.innerHTML = 'A second way to the same number, used in this site’s note and Lean proof. Multiply the four-colour version of $X_' + (which === 'G' ? 'G' : '{G\'}') + '$ by $\\Delta=\\prod_{i&lt;j}(x_i-x_j)$, which has $24$ signed terms, and read off the coefficient of $x_1^6x_2^5x_3^4x_4^3$. Each row needs colourings with the colour counts shown; your browser counted all ' + U.num(cols.length) + ' proper four-colourings to fill the last column. Only the highlighted rows are nonzero, and they add up to <b>' + U.num(total) + '</b>.';
  H.math(box); H.math(c);
 }
 draw();
};

/* ---------- 22. all 77 Schur coefficients ---------- */
VIZ.fullexp = function (el) {
 var which = 'sG';
 seg(el, 'Graph', [['sG', 'G'], ['sGp', 'G′']], which, function (v) { which = v; draw(); });
 var svg = H.svgBox(el, 380, 215, 'Bar chart of all 77 Schur coefficients');
 svg.setAttribute('viewBox','-34 -5 380 215');
 var c = U.legend(el, '');
 var pick = null;
 function f(v) { return (v < 0 ? -1 : 1) * Math.log10(1 + Math.abs(v)); }
 function draw() {
  U.clear(svg);
  var vals = D[which], n = vals.length, Y0 = 140, sc = 22, bw = 300 / n;
  U.ln(svg, 20, Y0, 322, Y0, INK, 1.2);
  [[1, '10'], [3, '1,000'], [5, '100,000']].forEach(function (t) { U.ln(svg, 18, Y0 - t[0] * sc, 322, Y0 - t[0] * sc, '#e4e4de', 1); U.tx(svg, 16, Y0 - t[0] * sc + 4, t[1], 9, '#5f6670', 500, 'end'); });
  vals.forEach(function (v, i) {
   var x = 21 + i * bw, y = f(v) * sc;
   var r = s('rect', { x: x, y: v >= 0 ? Y0 - y : Y0, width: Math.max(1.2, bw - 1), height: Math.max(v ? 1.5 : 0.8, Math.abs(y)), fill: v < 0 ? ORANGE : v ? ACCENT : '#d1d5db' }, svg);
   r.style.cursor = 'pointer';
   r.onmouseenter = r.onclick = function () { pick = i; show(); };
  });
  var neg = vals.map(function (v, i) { return v < 0 ? i : -1; }).filter(function (i) { return i >= 0; })[0];
  var xn = 21 + neg * bw + bw / 2;
  U.ln(svg, xn, Y0 + f(vals[neg]) * -sc + 4, xn, 186, ORANGE, 1.2);
  U.tx(svg, xn, 197, '(3,3,3,3): ' + U.num(vals[neg]), 11, ORANGE, 700);
  U.tx(svg, 22, 14, '(12)', 9.5, '#5f6670', 500, 'start'); U.tx(svg, 322, 14, '(1,1,…,1)', 9.5, '#5f6670', 500, 'end');
  pick = neg; show();
 }
 function show() {
  var vals = D[which], p = D.parts[pick], nz = vals.filter(function (v) { return v; }).length;
  c.innerHTML = 'All $77$ partitions of $12$, from $(12)$ on the left to $(1,\\dots,1)$ on the right (a log scale, so tall bars are huge numbers). ' + nz + ' coefficients are nonzero and exactly one is negative. Tapped: $[s_{(' + p.join(',') + ')}]X_' + (which === 'sG' ? 'G' : '{G\'}') + '=' + (vals[pick] < 0 ? '-' : '') + Math.abs(vals[pick]).toLocaleString('en-AU').replace(/,/g, '{,}') + '$. Computed for this page in exact integers.';
  H.math(c);
 }
 draw();
};

/* ---------- 23. the census ---------- */
VIZ.census = function (el) {
 var svg = H.svgBox(el, 340, 210, 'Counts of connected and claw-free graphs by number of vertices, on a log scale');
 var c = U.legend(el, '');
 var rows = D.census, ours = D.ours;
 var L = function (v) { return Math.log10(v); }, X0 = 52, SC = 23;
 [0, 3, 6, 9, 12].forEach(function (k) { var x = X0 + k * SC; U.ln(svg, x, 14, x, 180, '#e4e4de', 1); U.tx(svg, x, 194, k ? '10' + ['', '', '', '³', '', '', '⁶', '', '', '⁹', '', '', '¹²'][k] : '1', 10, '#5f6670', 500); });
 rows.forEach(function (r, i) {
  var y = 22 + i * 32;
  U.tx(svg, 44, y + 13, r[0] + ' v', 11, INK, 600, 'end');
  s('rect', { x: X0, y: y, width: L(r[1]) * SC, height: 11, rx: 3, fill: '#d1d5db' }, svg);
  s('rect', { x: X0, y: y + 13, width: L(r[2]) * SC, height: 11, rx: 3, fill: ACCENT }, svg);
  if (r[3]) { U.circ(svg, X0 + L(r[2]) * SC + 10, y + 18, 6, ORANGE); U.tx(svg, X0 + L(r[2]) * SC + 20, y + 22, '2 fail', 11, ORANGE, 700, 'start'); }
  var key = r[0].replace('≤ ', '');
  var mine = key === '8' ? [2, 3, 4, 5, 6, 7, 8].reduce(function (a, k) { return a + ours[k]; }, 1) : ours[key];
  if (mine) U.tx(svg, X0 + L(r[2]) * SC + 6, y + 23, '✓', 12, TEAL, 800, 'start');
 });
 U.tx(svg, 330, 206, 'grey: connected graphs · blue: claw-free · ✓ recounted here', 10, '#5f6670', 500, 'end');
 c.innerHTML = 'The paper’s census on a log scale: each grid line is a factor of $1000$. Claw-free graphs are a tiny share of all graphs: about $1$ in $95{,}000$ at $12$ vertices. The green ticks mark the rows this site recounted with its own program: $1{,}145$ graphs up to $8$ vertices, $4{,}494$ on $9$ and $26{,}389$ on $10$, all Schur-positive, as the paper says.';
 H.math(c);
};

/* ---------- 24. the second counterexample G′ ---------- */
VIZ.gprime = function (el) {
 var which = 'G';
 seg(el, 'Root graph', [['G', 'H (gives G)'], ['Gp', 'H′ (gives G′)']], which, function (v) { which = v; draw(); });
 var svg = H.svgBox(el, 340, 230, 'The root graphs of the two counterexamples');
 var c = U.legend(el, '');
 function draw() {
  U.clear(svg);
  var E = which === 'G' ? D.E : D.Ep;
  var pm = which === 'Gp' ? ['bl', 'cm', 'da', 'uv', 'xy'] : ['bl', 'dm', 'uv', 'xy'];
  E.forEach(function (e) {
   var p = D.HV[e[0]], q = D.HV[e[1]], moved = (e === 'cd' || e === 'cm');
   U.ln(svg, p[0], p[1], q[0], q[1], moved ? ORANGE : pm.indexOf(e) >= 0 ? ACCENT : '#9ca3af', moved ? 4 : pm.indexOf(e) >= 0 ? 5 : 2.4);
  });
  Object.keys(D.HV).forEach(function (v) { var p = D.HV[v]; U.circ(svg, p[0], p[1], 11, '#fff', INK, 1.6); U.tx(svg, p[0], p[1] + 4.5, U.vn(v), 13); });
  c.innerHTML = which === 'G' ? 'The root graph $H$ of Theorem 1. Orange: the edge $cd$. Blue: a largest matching, $4$ edges. Line graph: $22$ links, $[s_{(3,3,3,3)}]X_G=-64$.' :
   'Move one end of $cd$ from $d$ to $m$ (orange). The square becomes a five-cycle $a\\,b\\,c\\,m\\,d$. Its line graph is $G′$, with $21$ links, and $[s_{(3,3,3,3)}]X_{G′}=-40$ (checked here). Now a <b>perfect</b> matching exists (blue, $5$ edges), so colour classes of size $5$ can appear and a hand count would need more cases. The paper works out $-64$ for $G$ by hand and reports $-40$ for $G′$ from its computer census.';
  H.math(c);
 }
 draw();
};
});
