/* Pictures and games for the two Miura-ori readers (read/other-01.html and read/other-02.html).
   Drawn by this site. Every number is computed live in the browser, or read from miura-data.js,
   which was computed exactly by this site's own programs. */
(window.READER_VIZ = window.READER_VIZ || []).push(function (VIZ, H) {
'use strict';
var h = H.h, s = H.s, D = window.MIURA || { E: {}, S: {}, brute: [] };
var INK = '#111216', GREY = '#c9c9c2', SOFT = '#efefe9', ACCENT = '#2f3bff', ORANGE = '#ea580c', BLUE = '#2563eb', GREEN = '#16a34a', GOLD = '#ca8a04';

/* ---------- helpers ---------- */
function clear(g) { while (g.firstChild) g.removeChild(g.firstChild); }
function row(el) { var r = h('div', { 'class': 'mi-row' }); el.appendChild(r); return r; }
function btn(el, label, fn, primary) { var b = h('button', { type: 'button', 'class': 'btn' + (primary ? ' primary' : '') }, label); b.onclick = fn; el.appendChild(b); return b; }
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
function slider(el, label, min, max, val, oninput) {
 var wrap = h('label', { 'class': 'mi-slider' }, '<span>' + label + '</span>');
 var r = h('input', { type: 'range', min: String(min), max: String(max), step: '1', value: String(val) });
 var out = h('b', {}, String(val));
 r.oninput = function () { out.textContent = r.value; oninput(+r.value); };
 wrap.appendChild(r); wrap.appendChild(out); el.appendChild(wrap);
 return { input: r, set: function (v) { r.value = v; out.textContent = String(v); } };
}
function cap(el, html) { var p = h('p', { 'class': 'vcap' }, html); el.appendChild(p); H.math(p); return p; }
function setCap(p, html) { p.innerHTML = html; H.math(p); }
function num(v) { return (v < 0 ? '−' : '') + Math.abs(v).toLocaleString('en-AU'); }
function txt(parent, x, y, str, size, fill, weight, anchor) {
 var t = s('text', { x: x, y: y, 'font-size': size || 13, fill: fill || INK, 'font-weight': weight || 600, 'text-anchor': anchor || 'middle', 'font-family': 'Inter,system-ui,sans-serif' }, parent);
 t.textContent = str; return t;
}
function nbrs(m, n, i, j) { var o = []; if (i > 0) o.push([i - 1, j]); if (i < m - 1) o.push([i + 1, j]); if (j > 0) o.push([i, j - 1]); if (j < n - 1) o.push([i, j + 1]); return o; }
function copyGrid(g) { return g.map(function (r) { return r.slice(); }); }
function kind(g, i, j) { /* 'min', 'max' or '' */
 var m = g.length, n = g[0].length, v = g[i][j], up = 0, dn = 0;
 nbrs(m, n, i, j).forEach(function (c) { if (g[c[0]][c[1]] > v) up++; else dn++; });
 return dn === 0 ? 'min' : up === 0 ? 'max' : '';
}
function extrema(g) { var mi = [], ma = []; for (var i = 0; i < g.length; i++) for (var j = 0; j < g[0].length; j++) { var k = kind(g, i, j); if (k === 'min') mi.push([i, j]); else if (k === 'max') ma.push([i, j]); } return { min: mi, max: ma }; }
function stair(m, n, sign) { var g = []; for (var i = 0; i < m; i++) { g.push([]); for (var j = 0; j < n; j++) g[i].push((sign || 1) * (i + j)); } return g; }
function dispOf(vals) { /* median dispersion of a list of integers */
 var v = vals.slice().sort(function (a, b) { return a - b; }), K = v[Math.floor((v.length - 1) / 2)], t = 0;
 v.forEach(function (x) { t += Math.abs(x - K); }); return { d: t, K: K };
}
function distance(g1, g2) { /* flip distance = disp((g2-g1)/2), Gupta's formula */
 var phi = []; for (var i = 0; i < g1.length; i++) for (var j = 0; j < g1[0].length; j++) phi.push((g2[i][j] - g1[i][j]) / 2);
 var base = phi[0] - Math.round(phi[0]); /* both have the same parity class when shifted */
 return dispOf(phi.map(function (x) { return Math.round(x - base); })).d;
}
function norm(g) { /* normalise so the corner is 0 (patterns are equal up to adding a constant) */ var c = g[0][0]; return g.map(function (r) { return r.map(function (x) { return x - c; }); }); }
function keyOf(g) { return norm(g).map(function (r) { return r.join(','); }).join(';'); }
function Dclosed(m, n) { var r = Math.min(m, n), sx = Math.max(m, n), e = (m + n) % 2; return r * (3 * sx * sx + r * r - 4 + 3 * e) / 12; }
function Ddirect(m, n) { var v = []; for (var i = 1; i <= m; i++) for (var j = 1; j <= n; j++) v.push(i + j); return dispOf(v).d; }
function wN(s, N) { return Math.min(s, N - s); }
function simplicial(m, n) { var c = []; for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) c.push([i, j]); c.sort(function (a, b) { return (a[0] + a[1]) - (b[0] + b[1]) || a[0] - b[0]; }); return c; }
function closedNb(m, n, cells) { var S = {}; cells.forEach(function (c) { S[c[0] + ',' + c[1]] = 1; nbrs(m, n, c[0], c[1]).forEach(function (d) { S[d[0] + ',' + d[1]] = 1; }); }); return S; }
function Fs(m, n) { var o = simplicial(m, n), F = []; for (var k = 0; k <= m * n; k++) F.push(Object.keys(closedNb(m, n, o.slice(0, k))).length); return F; }
function lam(m, n, i, j) { var ds = Math.floor((m + n - 1) / 2); return i + j <= ds ? i : m - i; }

/* a grid of square cells drawn in SVG. opts: size, gap, onclick(i,j), label(i,j) */
function grid(el, m, n, opts) {
 opts = opts || {};
 var sz = opts.size || Math.min(44, Math.floor(330 / Math.max(n, m * 0.8))), pad = 6;
 var W = n * sz + 2 * pad, Hh = m * sz + 2 * pad + (opts.extra || 0);
 var svg = H.svgBox(el, W, Hh, opts.label || 'Grid');
 svg.classList.add('mi-grid');
 var cells = [], labels = [];
 for (var i = 0; i < m; i++) {
  cells.push([]); labels.push([]);
  for (var j = 0; j < n; j++) (function (i, j) {
   var r = s('rect', { x: pad + j * sz, y: pad + i * sz, width: sz, height: sz, fill: '#fff', stroke: '#9ca3af', 'stroke-width': 1.2 }, svg);
   var t = txt(svg, pad + j * sz + sz / 2, pad + i * sz + sz / 2 + sz * 0.17, '', Math.round(sz * 0.42), INK, 600);
   if (opts.onclick) { r.style.cursor = t.style.cursor = 'pointer'; r.onclick = t.onclick = function () { opts.onclick(i, j); }; }
   cells[i].push(r); labels[i].push(t);
  })(i, j);
 }
 return { svg: svg, cells: cells, labels: labels, sz: sz, pad: pad, W: W, H: Hh };
}

/* ---------- 0. the site's own films ---------- */
function film(id, label) {
 return function (el) {
  var v = h('video', { controls: '', preload: 'none', playsinline: '', poster: '../problems/videos/' + id + '-solution.jpg', src: '../problems/videos/' + id + '-solution.mp4', 'aria-label': label });
  el.appendChild(v);
  cap(el, 'This site’s one-minute film about the solution. It plays only when you press play. The paper below tells the same story step by step.');
 };
}
VIZ.filmO1 = film('other-01', 'Other-01 solution, a silent film by this site');
VIZ.filmO2 = film('other-02', 'Other-02 solution, a silent film by this site');

/* ---------- 1. the Miura-ori pattern and its numbers ---------- */
VIZ.miura = function (el) {
 var g = [[0, 1, 0, 1], [1, 2, 1, 0], [0, 1, 2, 1]], m = 3, n = 4, show = true;
 var W = 360, Hh = 230, svg = H.svgBox(el, W, Hh, 'A 3 by 4 Miura-ori crease pattern with a number on every tile');
 var r = row(el);
 seg(r, 'Show the numbers', [[true, 'Numbers on'], [false, 'Numbers off']], true, function (v) { show = v; draw(); });
 btn(r, 'Start again', function () { g = [[0, 1, 0, 1], [1, 2, 1, 0], [0, 1, 2, 1]]; draw(); });
 var c = cap(el, '');
 var Wd = 76, Hd = 62, S = 22, ox = 18, oy = 22;
 function P(rr, cc) { return [ox + cc * Wd + (rr % 2) * S, oy + rr * Hd]; }
 function draw() {
  clear(svg);
  var ex = extrema(g);
  function isEx(i, j) { return ex.min.concat(ex.max).some(function (q) { return q[0] === i && q[1] === j; }); }
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) (function (i, j) {
   var a = P(i, j), b = P(i, j + 1), cc = P(i + 1, j + 1), d = P(i + 1, j);
   var k = kind(g, i, j);
   var poly = s('polygon', { points: [a, b, cc, d].map(function (p) { return p.join(','); }).join(' '), fill: k === 'max' ? '#ffedd5' : k === 'min' ? '#dbeafe' : '#f7f7f3', stroke: 'none' }, svg);
   poly.style.cursor = 'pointer';
   poly.onclick = function () { flip(i, j); };
   if (show) { var t = txt(svg, (a[0] + cc[0]) / 2, (a[1] + cc[1]) / 2 + 6, String(g[i][j]), 18, INK, 700); t.style.cursor = 'pointer'; t.onclick = poly.onclick; }
  })(i, j);
  /* Orange is a mountain, blue a valley. Creases between two rows: orange when the number goes up on the way down.
     Creases inside a row: orange when it goes up to the right in the second row, and the other way round in the
     first and third, because the slant of the tiles turns over in every row. Then every corner folds flat:
     research/tools/check_folds.js tests all patterns. */
  for (i = 0; i < m; i++) for (j = 0; j < n - 1; j++) { var p1 = P(i, j + 1), p2 = P(i + 1, j + 1); s('line', { x1: p1[0], y1: p1[1], x2: p2[0], y2: p2[1], stroke: (g[i][j + 1] > g[i][j]) === (i % 2 === 1) ? ORANGE : BLUE, 'stroke-width': 3.2, 'stroke-linecap': 'round' }, svg); }
  for (i = 0; i < m - 1; i++) for (j = 0; j < n; j++) { var q1 = P(i + 1, j), q2 = P(i + 1, j + 1); s('line', { x1: q1[0], y1: q1[1], x2: q2[0], y2: q2[1], stroke: g[i + 1][j] > g[i][j] ? ORANGE : BLUE, 'stroke-width': 3.2, 'stroke-linecap': 'round' }, svg); }
  var pts = []; for (j = 0; j <= n; j++) pts.push(P(0, j)); for (i = 1; i <= m; i++) pts.push(P(i, n)); for (j = n - 1; j >= 0; j--) pts.push(P(m, j)); for (i = m - 1; i >= 1; i--) pts.push(P(i, 0));
  s('polygon', { points: pts.map(function (p) { return p.join(','); }).join(' '), fill: 'none', stroke: INK, 'stroke-width': 2 }, svg);
  setCap(c, '<b>Tap a shaded tile to flip it.</b> Orange creases are mountain folds and blue ones valley folds. Every inside corner has three of one kind and one of the other, so it folds flat. To read them from the numbers: a crease between two rows is orange where the number goes up on the way down. A crease inside the middle row is orange where the number goes up to the right, and in the top and bottom rows it is the other way round. Orange tiles are peaks, blue tiles are dips: only they can flip. This pattern has <b>' + (ex.min.length + ex.max.length) + '</b> possible flips.');
 }
 function flip(i, j) {
  var k = kind(g, i, j);
  if (!k) { setCap(c, 'That tile has neighbours both above and below it, so it cannot flip. Try an orange or blue tile.'); return; }
  g[i][j] += k === 'min' ? 2 : -2; draw();
 }
 draw();
};

/* ---------- 2. a race between two far-apart patterns ---------- */
VIZ.race = function (el) {
 var m = 3, n = 3, g, target, moves;
 var top = row(el);
 seg(top, 'Grid size', [['2x2', '2 × 2'], ['2x3', '2 × 3'], ['3x3', '3 × 3'], ['3x4', '3 × 4']], '3x3', function (v) { m = +v[0]; n = +v[2]; reset(); });
 var box = h('div', { 'class': 'mi-two' }); el.appendChild(box);
 var left = h('div'), right = h('div'); box.appendChild(left); box.appendChild(right);
 var c = cap(el, ''), G, T;
 function reset() {
  g = stair(m, n, 1); target = stair(m, n, -1); moves = 0;
  clear(left); clear(right);
  left.appendChild(h('p', { 'class': 'mi-lab' }, 'Your pattern (tap peaks and dips)'));
  right.appendChild(h('p', { 'class': 'mi-lab' }, 'Target: the opposite staircase'));
  G = grid(left, m, n, { size: 46, onclick: tap, label: 'Your pattern' });
  T = grid(right, m, n, { size: 46, label: 'Target pattern' });
  draw();
 }
 function paint(Gr, gg, active) {
  var ex = extrema(gg);
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) {
   var k = kind(gg, i, j);
   Gr.cells[i][j].setAttribute('fill', !active ? '#f7f7f3' : k === 'max' ? '#ffedd5' : k === 'min' ? '#dbeafe' : '#fff');
   Gr.labels[i][j].textContent = String(gg[i][j]);
  }
  return ex;
 }
 function draw() {
  paint(G, g, true); paint(T, target, false);
  var left = distance(g, target), best = Dclosed(m, n);
  if (left === 0) setCap(c, '<b>You reached the target in ' + moves + ' flips.</b> ' + (moves === best ? 'That is the fewest possible: the formula gives ' + best + '.' : 'The fewest possible is ' + best + '. Try again with the same idea: always flip towards the target.'));
  else setCap(c, 'Flips so far: <b>' + moves + '</b>. Flips still needed at least: <b>' + left + '</b> (computed live with Gupta’s spread score). Start to finish needs ' + best + ' flips, which is the formula $\\tfrac{r}{12}(3s^2+r^2-4+3\\varepsilon)$ for this grid.');
 }
 function tap(i, j) { var k = kind(g, i, j); if (!k) return; g[i][j] += k === 'min' ? 2 : -2; moves++; draw(); }
 reset();
};

/* ---------- 3. the flip graph, in layers by distance ---------- */
function allHeights(m, n) {
 var out = [], g = []; for (var i = 0; i < m; i++) g.push(new Array(n).fill(0));
 (function rec(k) {
  if (k === m * n) { out.push(copyGrid(g)); return; }
  var i = Math.floor(k / n), j = k % n, c = null;
  [[i - 1, j], [i, j - 1]].forEach(function (p) { if (p[0] >= 0 && p[1] >= 0) { var v = g[p[0]][p[1]], st = [v - 1, v + 1]; c = c ? c.filter(function (x) { return st.indexOf(x) >= 0; }) : st; } });
  (c || [0]).forEach(function (v) { g[i][j] = v; rec(k + 1); });
 })(0);
 return out;
}
function flipGraph(m, n) {
 var V = allHeights(m, n), idx = {}, adj = [];
 V.forEach(function (g, k) { idx[keyOf(g)] = k; });
 V.forEach(function (g, k) {
  var a = [];
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var t = kind(g, i, j); if (t) { var q = copyGrid(g); q[i][j] += t === 'min' ? 2 : -2; a.push(idx[keyOf(q)]); } }
  adj.push(a);
 });
 return { V: V, adj: adj };
}
function bfs(adj, s0) { var d = adj.map(function () { return -1; }), q = [s0]; d[s0] = 0; for (var h0 = 0; h0 < q.length; h0++) { var u = q[h0]; adj[u].forEach(function (w) { if (d[w] < 0) { d[w] = d[u] + 1; q.push(w); } }); } return d; }
VIZ.flipgraph = function (el) {
 var m = 2, n = 3, FG, start = 0;
 var top = row(el);
 seg(top, 'Grid size', [['2x2', '2 × 2'], ['2x3', '2 × 3'], ['3x3', '3 × 3']], '2x3', function (v) { m = +v[0]; n = +v[2]; build(); });
 var svg = H.svgBox(el, 360, 250, 'The flip graph drawn in layers by distance from one pattern');
 var mini = h('div', { 'class': 'mi-mini' }); el.appendChild(mini);
 var c = cap(el, '');
 function build() { FG = flipGraph(m, n); start = 0; draw(); }
 function draw() {
  clear(svg);
  var d = bfs(FG.adj, start), L = Math.max.apply(null, d), layers = [];
  for (var k = 0; k <= L; k++) layers.push([]);
  d.forEach(function (x, v) { layers[x].push(v); });
  var pos = {}, W = 360, Hh = 250, dx = (W - 40) / Math.max(1, L);
  layers.forEach(function (ly, k) { ly.forEach(function (v, t) { pos[v] = [20 + k * dx, 20 + (Hh - 50) * (ly.length === 1 ? 0.5 : t / (ly.length - 1))]; }); });
  FG.adj.forEach(function (a, u) { a.forEach(function (w) { if (w > u) s('line', { x1: pos[u][0], y1: pos[u][1], x2: pos[w][0], y2: pos[w][1], stroke: '#cbd5e1', 'stroke-width': 1 }, svg); }); });
  FG.V.forEach(function (g, v) {
   var dot = s('circle', { cx: pos[v][0], cy: pos[v][1], r: FG.V.length > 30 ? 4 : 7, fill: v === start ? ACCENT : d[v] === L ? ORANGE : '#64748b', stroke: '#fff', 'stroke-width': 1 }, svg);
   dot.style.cursor = 'pointer';
   dot.onmouseenter = dot.onfocus = function () { showMini(g, d[v]); };
   dot.onclick = function () { start = v; draw(); showMini(g, 0); };
  });
  for (var k2 = 0; k2 <= L; k2++) txt(svg, 20 + k2 * dx, Hh - 8, String(k2), 11, '#64748b', 600);
  setCap(c, 'All <b>' + FG.V.length + '</b> patterns of the ' + m + ' × ' + n + ' grid, as dots. Lines are single flips. Each column holds the patterns at that many flips from the blue one; the orange ones are farthest, <b>' + L + '</b> flips away. Tap a dot to start from it. The largest such distance over all starts is the diameter: <b>' + Dclosed(m, n) + '</b> here, as the formula says.');
  showMini(FG.V[start], 0);
 }
 function showMini(g, dist) {
  mini.innerHTML = '';
  var G = grid(mini, m, n, { size: 30, label: 'The pattern under the pointer' });
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var mn0 = Math.min.apply(null, [].concat.apply([], g)); G.labels[i][j].textContent = String(g[i][j] - mn0); var k = kind(g, i, j); G.cells[i][j].setAttribute('fill', k === 'max' ? '#ffedd5' : k === 'min' ? '#dbeafe' : '#fff'); }
  mini.appendChild(h('span', { 'class': 'mi-lab' }, dist + ' flips from the blue dot'));
 }
 build();
};

/* ---------- 4. the spread score (median dispersion) ---------- */
VIZ.disp = function (el) {
 var m = 3, n = 4, phi = stair(m, n, 1), K = 2;
 var top = row(el);
 seg(top, 'Example', [['stair', 'Staircase i + j'], ['bumpy', 'A bumpy one']], 'stair', function (v) {
  phi = v === 'stair' ? stair(m, n, 1) : [[0, 1, 0, 1], [1, 2, 1, 0], [2, 1, 0, 1]]; draw();
 });
 var G = grid(el, m, n, { size: 48, label: 'Values of phi' });
 var r2 = row(el);
 var sl = slider(r2, 'Middle value K', -1, 6, K, function (v) { K = v; draw(); });
 var bars = H.svgBox(el, 360, 120, 'Bar chart of the total distance for each K');
 var c = cap(el, '');
 function total(k) { var t = 0; phi.forEach(function (r) { r.forEach(function (x) { t += Math.abs(x - k); }); }); return t; }
 function draw() {
  var vals = [].concat.apply([], phi), best = dispOf(vals);
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var d = Math.abs(phi[i][j] - K); G.labels[i][j].textContent = String(phi[i][j]); G.cells[i][j].setAttribute('fill', d === 0 ? '#dcfce7' : 'rgba(234,88,12,' + Math.min(0.6, 0.15 * d) + ')'); }
  clear(bars);
  var ks = [], mx = 0; for (var k = -1; k <= 6; k++) { ks.push(k); mx = Math.max(mx, total(k)); }
  ks.forEach(function (k, t) {
   var v = total(k), bh = 80 * v / mx, x = 20 + t * 42;
   s('rect', { x: x, y: 95 - bh, width: 30, height: bh, fill: k === K ? ACCENT : v === best.d ? GREEN : '#cbd5e1', rx: 3 }, bars);
   txt(bars, x + 15, 112, 'K=' + k, 10, '#64748b', 600); txt(bars, x + 15, 90 - bh, String(v), 11, INK, 700);
  });
  setCap(c, 'Shade = how far each value is from $K=' + K + '$. Total: <b>' + total(K) + '</b>. The smallest total, <b>' + best.d + '</b>, comes when $K$ is a middle value (a median). That smallest total is the spread score $\\operatorname{disp}(\\phi)$.');
 }
 draw();
};

/* ---------- 5. level sets and why they must grow ---------- */
VIZ.levels = function (el) {
 var m = 4, n = 5, phi = [[0, 1, 1, 2, 3], [1, 1, 2, 3, 3], [1, 2, 3, 3, 4], [2, 3, 3, 4, 5]], L = 1;
 var G = grid(el, m, n, { size: 46, label: 'A function that is nondecreasing in both directions' });
 var r = row(el); slider(r, 'Level ℓ', 0, 4, L, function (v) { L = v; draw(); });
 var c = cap(el, '');
 function draw() {
  var inS = 0, inN = 0, inNext = 0, N = m * n;
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) {
   var v = phi[i][j], low = v <= L, nb = !low && nbrs(m, n, i, j).some(function (q) { return phi[q[0]][q[1]] <= L; });
   G.labels[i][j].textContent = String(v);
   G.cells[i][j].setAttribute('fill', low ? '#bfdbfe' : nb ? '#fed7aa' : '#fff');
   if (low) inS++; if (low || nb) inN++; if (v <= L + 1) inNext++;
  }
  setCap(c, 'Blue: the cells with value at most ℓ, so $c_\\ell=' + inS + '$. Orange: their next-door neighbours. Every orange cell has value exactly ℓ + 1 (neighbours differ by 1), so blue and orange together ($' + inN + '$ cells) fit inside $\\{\\phi\\le\\ell+1\\}$, which has $c_{\\ell+1}=' + inNext + '$ cells. The score of this level is $w_N(c_\\ell)=\\min(' + inS + ',' + (N - inS) + ')=' + wN(inS, N) + '$.');
 }
 draw();
};

/* ---------- 6. ranks, the simplicial order and J(s) ---------- */
VIZ.ranks = function (el) {
 var m = 5, n = 4, sv = 7, G, sl;
 var r1 = row(el);
 slider(r1, 'm (rows)', 2, 7, m, function (v) { m = Math.max(v, n); build(); });
 slider(r1, 'n (columns)', 2, 6, n, function (v) { n = Math.min(v, m); build(); });
 var host = h('div'); el.appendChild(host);
 var r2 = row(el), c = cap(el, '');
 function build() {
  clear(host); clear(r2);
  G = grid(host, m, n, { size: 40, label: 'The grid with its cells numbered in simplicial order' });
  sv = Math.min(sv, m * n - 1);
  sl = slider(r2, 'Size s', 1, m * n - 1, sv, function (v) { sv = v; draw(); });
  draw();
 }
 function draw() {
  var o = simplicial(m, n), N = m * n, inI = {}, S = closedNb(m, n, o.slice(0, sv));
  o.slice(0, sv).forEach(function (q) { inI[q[0] + ',' + q[1]] = 1; });
  o.forEach(function (q, t) {
   var key = q[0] + ',' + q[1];
   G.labels[q[0]][q[1]].textContent = String(t + 1);
   G.cells[q[0]][q[1]].setAttribute('fill', inI[key] ? '#bfdbfe' : S[key] ? '#fed7aa' : (q[0] + q[1]) % 2 ? '#fafaf7' : '#f1f1ec');
  });
  var B = 0, d = 0; while (B + rankLen(d) <= sv) { B += rankLen(d); d++; }
  var k = sv - B, J = Object.keys(S).length - sv, L = rankLen(d), pred = (k > 0 && d < n - 1) ? L + 1 : L;
  setCap(c, 'Cells are numbered in Gupta’s simplicial order: rank $d=i+j$ first, then row $i$. Blue: $I(' + sv + ')$. Orange: $J(' + sv + ')$, the new neighbours. Here $s=B_{' + (d - 1) + '}+k$ with $d=' + d + '$, $k=' + k + '$, and $|J(s)|=' + J + '$; formula (5) predicts $' + pred + '$. The orange cells sit exactly in positions $s+1$ to $F(s)=' + (sv + J) + '$, so $N[I(s)]$ is again a beginning of the order.');
  function rankLen(dd) { var c0 = 0; for (var i = 0; i < m; i++) { var j = dd - i; if (j >= 0 && j < n) c0++; } return c0; }
 }
 build();
};

/* ---------- 7. order ideals: try to beat the staircase ---------- */
VIZ.ideal = function (el) {
 var m = 5, n = 5, a = [3, 2, 2, 0, 0];
 var host = h('div'); el.appendChild(host);
 var G = grid(host, m, n, { size: 42, onclick: tap, label: 'An order ideal: tap a cell to change a column height' });
 var host2 = h('div', { 'class': 'mi-two' }); el.appendChild(host2);
 var r = row(el); btn(r, 'Clear', function () { a = a.map(function () { return 0; }); draw(); }); btn(r, 'Make a block', function () { a = [2, 2, 2, 0, 0]; draw(); }); btn(r, 'Make a staircase', function () { a = [3, 2, 1, 0, 0]; draw(); });
 var c = cap(el, '');
 function tap(i, j) {
  var hgt = i + 1; if (a[j] === hgt) hgt = i; /* tap the top cell again to lower it */
  a[j] = hgt; for (var k = 0; k < j; k++) a[k] = Math.max(a[k], hgt); for (k = j + 1; k < n; k++) a[k] = Math.min(a[k], hgt);
  draw();
 }
 function psi(x, y) { return x > y ? x - y : (x === y && x > 0 && x < m) ? 1 : 0; }
 function draw() {
  var cells = []; for (var j = 0; j < n; j++) for (var i = 0; i < a[j]; i++) cells.push([i, j]);
  var S = closedNb(m, n, cells), size = cells.length, shadow = Object.keys(S).length - size;
  for (var i = 0; i < m; i++) for (j = 0; j < n; j++) {
   var key = i + ',' + j, inA = i < a[j];
   G.cells[i][j].setAttribute('fill', inA ? '#bfdbfe' : S[key] ? '#fed7aa' : '#fff');
   G.labels[i][j].textContent = '';
  }
  var terms = [(a[0] > 0 && a[0] < m) ? 1 : 0]; for (j = 1; j < n; j++) terms.push(psi(a[j - 1], a[j]));
  var F = Fs(m, n), best = F[size] - size;
  setCap(c, 'Rows go down, columns across; tap a cell to set its column’s height. Heights $(' + a.join(',') + ')$, $|A|=' + size + '$. Shadow (orange): $|\\nabla A|=' + shadow + '$, and the shadow formula (7) gives $' + terms.join('+') + '=' + terms.reduce(function (x, y) { return x + y; }, 0) + '$. The staircase of the same size has shadow <b>' + best + '</b>. ' + (shadow > best ? 'Yours is bigger, as Proposition 3.3 says it must be.' : 'Yours ties with it. Proposition 3.3 says nothing can do better.'));
 }
 draw();
};

/* ---------- 8. the weights lambda and the rank prices ---------- */
VIZ.weights = function (el) {
 var m = 5, n = 4;
 var r1 = row(el);
 slider(r1, 'm (rows)', 2, 8, m, function (v) { m = Math.max(v, n); build(); });
 slider(r1, 'n (columns)', 2, 7, n, function (v) { n = Math.min(v, m); build(); });
 var host = h('div'); el.appendChild(host);
 var tab = h('div', { 'class': 'mi-tab' }); el.appendChild(tab);
 var c = cap(el, '');
 function build() {
  clear(host);
  var G = grid(host, m, n, { size: 38, label: 'The weight of every cell' }), ds = Math.floor((m + n - 1) / 2), tot = 0, N = m * n;
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var v = lam(m, n, i, j); tot += v; G.labels[i][j].textContent = String(v); G.cells[i][j].setAttribute('fill', i + j <= ds ? '#dbeafe' : '#fef3c7'); }
  var B = 0, rowsH = '<table><tr><th>rank d</th><th>weights on it</th><th>w(B<sub>d−1</sub>)</th></tr>';
  for (var d = 0; d <= m + n - 2; d++) {
   var sum = 0, L = 0; for (i = 0; i < m; i++) { j = d - i; if (j >= 0 && j < n) { sum += lam(m, n, i, j); L++; } }
   if (d >= 1) rowsH += '<tr><td>' + d + (d === ds ? ' (centre)' : '') + '</td><td>' + sum + '</td><td>' + wN(B, N) + '</td></tr>';
   B += L;
  }
  tab.innerHTML = rowsH + '</table>';
  setCap(c, 'Blue cells (rank at most $d_*=' + ds + '$) weigh $i$, their row number counted from 0. Yellow cells weigh $m-i$. Each rank’s weights add up to $w_N(B_{d-1})$, as Lemma 4.1 says, and all weights together make <b>' + tot + '</b> $=D(' + m + ',' + n + ')$, the staircase’s spread score.');
 }
 build();
};

/* ---------- 9. the step price ---------- */
VIZ.step = function (el) {
 var m = 5, n = 4, sv = 9, G;
 var r1 = row(el);
 slider(r1, 'm', 2, 7, m, function (v) { m = Math.max(v, n); build(); });
 slider(r1, 'n', 2, 6, n, function (v) { n = Math.min(v, m); build(); });
 var host = h('div'); el.appendChild(host);
 var r2 = row(el), c = cap(el, '');
 function build() { clear(host); clear(r2); G = grid(host, m, n, { size: 40, label: 'The cells of J(s) with their weights' }); sv = Math.min(sv, m * n - 1); slider(r2, 'Size s', 1, m * n - 1, sv, function (v) { sv = v; draw(); }); draw(); }
 function draw() {
  var o = simplicial(m, n), N = m * n, F = Fs(m, n), J = o.slice(sv, F[sv]), inI = {}, inJ = {}, price = 0;
  o.slice(0, sv).forEach(function (q) { inI[q[0] + ',' + q[1]] = 1; });
  J.forEach(function (q) { inJ[q[0] + ',' + q[1]] = 1; price += lam(m, n, q[0], q[1]); });
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var key = i + ',' + j; G.cells[i][j].setAttribute('fill', inI[key] ? '#bfdbfe' : inJ[key] ? '#fed7aa' : '#fff'); G.labels[i][j].textContent = inJ[key] ? String(lam(m, n, i, j)) : ''; }
  var w = wN(sv, N), ds = Math.floor((m + n - 1) / 2), B = 0, d = 0;
  for (; d <= m + n - 2; d++) { var L = 0; for (i = 0; i < m; i++) { j = d - i; if (j >= 0 && j < n) L++; } if (B + L > sv) break; B += L; }
  setCap(c, 'Orange: the new cells $J(' + sv + ')$, with their weights. Their total $\\lambda(J(s))=' + price + '$ is at least the step’s score $w_N(s)=' + w + '$' + (price === w ? ', exactly equal here' : ', strictly bigger here, because the first missing rank is the centre rank $d_*=' + ds + '$') + '. That is Proposition 4.2.');
 }
 build();
};

/* ---------- 10. build a slow chain ---------- */
VIZ.chain = function (el) {
 var m = 4, n = 4, N = 16, F, chain = [];
 var top = row(el);
 seg(top, 'Grid', [['4x4', '4 × 4'], ['5x3', '5 × 3'], ['6x4', '6 × 4']], '4x4', function (v) { m = +v[0]; n = +v[2]; reset(); });
 var svg = H.svgBox(el, 360, 120, 'Positions 1 to N minus 1 in the simplicial order');
 var r = row(el);
 btn(r, 'Show the staircase chain', function () { var B = 0, o = []; for (var d = 0; d < m + n - 2; d++) { for (var i = 0; i < m; i++) { var j = d - i; if (j >= 0 && j < n) B++; } o.push(B); } chain = o; draw(); }, true);
 btn(r, 'Clear', function () { chain = []; draw(); });
 var c = cap(el, '');
 function reset() { N = m * n; F = Fs(m, n); chain = []; draw(); }
 function allowed(v) { if (!chain.length) return true; var last = chain[chain.length - 1]; return v >= F[last]; }
 function draw() {
  clear(svg);
  var W = 340 / (N - 1), cols = ['#bfdbfe', '#fed7aa', '#bbf7d0', '#fde68a', '#ddd6fe', '#fecdd3', '#a5f3fc', '#e9d5ff'];
  chain.forEach(function (cv, t) { s('rect', { x: 10 + cv * W - W / 2, y: 20, width: (F[cv] - cv) * W, height: 26, fill: cols[t % cols.length], rx: 3 }, svg); });
  for (var v = 1; v < N; v++) (function (v) {
   var on = chain.indexOf(v) >= 0, ok = allowed(v) && !on;
   var r0 = s('circle', { cx: 10 + (v - 1) * W, cy: 70, r: Math.min(8, W / 2.4), fill: on ? ACCENT : ok ? '#fff' : SOFT, stroke: ok || on ? INK : GREY, 'stroke-width': 1.2 }, svg);
   if (ok) { r0.style.cursor = 'pointer'; r0.onclick = function () { chain.push(v); draw(); }; }
   if (N <= 25 || v % 2 === 0) txt(svg, 10 + (v - 1) * W, 95, String(v), 10, '#64748b', 600);
  })(v);
  var score = chain.reduce(function (t, cv) { return t + wN(cv, N); }, 0), Dm = Dclosed(m, n);
  setCap(c, 'Tap numbers left to right to build a $\\nu$-chain: after $c$, the next step must be at least $F(c)$, so greyed numbers are not allowed. Coloured bars are the forced sets $J(c_j)$: they never overlap. Chain: $' + (chain.join(', ') || '\\text{empty}') + '$, score $\\sum w_N(c_j)=' + score + '$. The best possible is $D(' + m + ',' + n + ')=' + Dm + '$' + (score === Dm ? ' and you have reached it!' : '.'));
 }
 reset();
};

/* ---------- 11. the formula ---------- */
VIZ.formula = function (el) {
 var m = 6, n = 4;
 var r1 = row(el);
 slider(r1, 'm', 1, 30, m, function (v) { m = v; draw(); });
 slider(r1, 'n', 1, 30, n, function (v) { n = v; draw(); });
 var c = cap(el, '');
 var t = h('div', { 'class': 'mi-tab' }); el.appendChild(t);
 var rows = '<table><tr><th>grid</th><th>patterns</th><th>diameter by full search</th><th>formula</th></tr>';
 D.brute.forEach(function (b) { rows += '<tr><td>' + b[0] + ' × ' + b[1] + '</td><td>' + num(b[2]) + '</td><td>' + b[3] + '</td><td>' + Dclosed(b[0], b[1]) + (b[3] === Dclosed(b[0], b[1]) ? ' ✓' : ' ✗') + '</td></tr>'; });
 t.innerHTML = rows + '</table>';
 function draw() {
  var r = Math.min(m, n), sx = Math.max(m, n), e = (m + n) % 2;
  setCap(c, 'For $' + m + '\\times' + n + '$: $r=' + r + '$, $s=' + sx + '$, $\\varepsilon=' + e + '$, so $\\tfrac{' + r + '}{12}(3\\cdot' + sx + '^2+' + r + '^2-4+3\\cdot' + e + ')=' + Dclosed(m, n) + '$. Adding up $|(i+j)-K|$ directly at the best $K$ gives $' + Ddirect(m, n) + '$.' + (Math.min(m, n) < 2 ? ' (With one row the grid is a path, which is outside the theorem, but Proposition 5.3 still covers it.)' : '') + ' The table below is this site’s full computer search of the real flip graphs.');
 }
 draw();
};

/* ---------- 12. peaks and dips, with minima and maxima counted ---------- */
VIZ.extrema = function (el) {
 var start = [[4, 3, 2, 1, 0], [3, 2, 1, 2, 1], [2, 1, 2, 1, 2], [1, 0, 1, 2, 3]], g = copyGrid(start), m = 4, n = 5;
 var G = grid(el, m, n, { size: 48, onclick: tap, label: 'A 4 by 5 pattern' });
 var r = row(el); btn(r, 'Start again', function () { g = copyGrid(start); draw(); });
 var c = cap(el, '');
 function tap(i, j) { var k = kind(g, i, j); if (!k) return; g[i][j] += k === 'min' ? 2 : -2; draw(); }
 function draw() {
  var ex = extrema(g);
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var k = kind(g, i, j); G.labels[i][j].textContent = String(g[i][j]); G.cells[i][j].setAttribute('fill', k === 'max' ? '#fed7aa' : k === 'min' ? '#bfdbfe' : '#fff'); }
  setCap(c, 'Blue tiles are dips (strict minima), orange tiles are peaks (strict maxima). This pattern has $a=' + ex.min.length + '$ minima and $b=' + ex.max.length + '$ maxima, so its degree in the flip graph is $d=a+b=' + (ex.min.length + ex.max.length) + '$. Tap a peak or dip to flip it and watch the counts change.');
 }
 draw();
};

/* ---------- 13. colours mod 3 and heights ---------- */
VIZ.colours = function (el) {
 var g = [[0, 1, 2, 1], [1, 2, 3, 2], [0, 1, 2, 3]], m = 3, n = 4, showH = true;
 var COLS = ['#93c5fd', '#fca5a5', '#86efac'];
 var r = row(el); seg(r, 'Show', [[true, 'Heights'], [false, 'Colours only']], true, function (v) { showH = v; draw(); });
 var G = grid(el, m, n, { size: 52, label: 'Heights and their colours mod 3' });
 var c = cap(el, '');
 function draw() {
  for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var col = ((g[i][j] % 3) + 3) % 3; G.cells[i][j].setAttribute('fill', COLS[col]); G.labels[i][j].textContent = showH ? String(g[i][j]) : ['A', 'B', 'C'][col]; }
  setCap(c, 'Colour each tile by its height mod 3 (A = 0, B = 1, C = 2). Touching tiles always get different colours, so this is a proper 3-colouring. Going back is easy too: a step from colour $c$ to $c+1$ (mod 3) means the height goes up by 1, and a step to $c-1$ means it goes down. So a tile is a minimum exactly when all its neighbours have colour $c+1$, and a maximum when they all have colour $c-1$. The top-left tile here is a minimum.');
 }
 draw();
};

/* ---------- 14. counts E_d(m,n) from this site's computation ---------- */
function E(m, n, d) { var k = Math.min(m, n) + ',' + Math.max(m, n); var v = D.E[k] || D.E[m + ',' + n]; return v ? v[d] : null; }
var P8 = [[0, 6, 1], [6, 0, 1], [0, 5, -3], [5, 0, -3], [4, 1, 540], [1, 4, 540], [3, 2, 840], [2, 3, 840], [0, 4, 475], [4, 0, 475], [3, 1, 5460], [1, 3, 5460], [2, 2, 37800], [0, 3, -20985], [3, 0, -20985], [2, 1, -166800], [1, 2, -166800], [0, 2, -166436], [2, 0, -166436], [1, 1, -709320], [0, 1, 4512708], [1, 0, 4512708], [0, 0, -10221840]];
/* 180 * p8(m, n) as integer coefficients [i, j, c] for m^i n^j (from the paper's formula (9)) */
function p8(m, n) { var t = 0n, M = BigInt(m), Nn = BigInt(n); P8.forEach(function (q) { t += BigInt(q[2]) * M ** BigInt(q[0]) * Nn ** BigInt(q[1]); }); return t % 180n === 0n ? Number(t / 180n) : Number(t) / 180; }
VIZ.edtable = function (el) {
 var d = 8, first = 7;
 var r = row(el); seg(r, 'Number of flips d', [2, 3, 4, 5, 6, 7, 8], 8, function (v) { d = v; draw(); });
 var columns = row(el);
 columns.appendChild(h('span', {}, 'Columns n'));
 seg(columns, 'Columns n', [[2,'2–4'],[5,'5–6'],[7,'7–10'],[11,'11–14']], first, function (v) { first = v; draw(); });
 var t = h('div', { 'class': 'mi-tab mi-wide' }); el.appendChild(t);
 var c = cap(el, '');
 function draw() {
  var last = first === 2 ? 4 : first === 5 ? 6 : first + 3;
  var hi = Math.max(d - 1, 2), out = '<table><tr><th>m \\ n</th>';
  for (var n = first; n <= last; n++) out += '<th>' + n + '</th>';
  out += '</tr>';
  for (var m = 2; m <= 12; m++) {
   out += '<tr><th>' + m + '</th>';
   for (n = first; n <= last; n++) { var v = E(m, n, d), inHi = m >= hi && n >= hi, ok = d === 8 && inHi && p8(m, n) === v; out += '<td class="' + (inHi ? 'hi' : '') + (ok ? ' ok' : '') + '">' + num(v) + '</td>'; }
   out += '</tr>';
  }
  t.innerHTML = out + '</table>';
  setCap(c, 'Exact counts $E_' + d + '(m,n)$ of patterns with exactly ' + d + ' flips, computed by this site’s own transfer program. Shaded: the high region $m,n\\ge' + hi + '$ where Gupta proved the count is one polynomial.' + (d === 8 ? ' Green: the cells where Gupta’s formula $\\hat p_8$ gives exactly the same number, which is every shaded cell. Just outside the region the formula and the count part ways.' : '') + (d === 2 ? ' There are always exactly 4.' : d === 3 ? ' Check the formula $4(m+n-4)$.' : ''));
 }
 draw();
};

/* ---------- 15. the four splits of d = 8 ---------- */
function binom(x, k) { if (x < k) return 0; var r = 1; for (var i = 1; i <= k; i++) r = r * (x - k + i) / i; return Math.round(r); }
VIZ.split = function (el) {
 var m = 7, n = 9;
 var r1 = row(el);
 slider(r1, 'm', 2, 12, m, function (v) { m = v; draw(); });
 slider(r1, 'n', 2, 14, n, function (v) { n = v; draw(); });
 var svg = H.svgBox(el, 360, 170, 'The four kinds of 8-flip pattern');
 var c = cap(el, '');
 function draw() {
  clear(svg);
  var a = Math.min(m, n), b = Math.max(m, n), S = D.S[a + ',' + b];
  if (!S) { setCap(c, 'No data for this size.'); return; }
  var single = 4 * binom(m - 2, 6) + 4 * binom(n - 2, 6), Rs = [S[0], S[1], S[2], S[3] - single], wts = [2, 2, 2, 1];
  var names = ['1 min, 7 max', '2 min, 6 max', '3 min, 5 max', '4 min, 4 max'], mx = Math.max(1, Math.max.apply(null, S.map(function (x, i) { return x * wts[i]; })));
  S.forEach(function (x, i) {
   var bh = 110 * wts[i] * x / mx, rh = 110 * wts[i] * Rs[i] / mx, X = 20 + i * 85;
   s('rect', { x: X, y: 130 - bh, width: 60, height: bh, fill: '#fde68a', rx: 3 }, svg);
   s('rect', { x: X, y: 130 - rh, width: 60, height: rh, fill: i === 3 ? '#16a34a' : '#22c55e', rx: 3, opacity: 0.85 }, svg);
   txt(svg, X + 30, 146, names[i], 10, INK, 600); txt(svg, X + 30, 160, (wts[i] === 2 ? '× 2 (and mirror)' : '× 1'), 9, '#64748b', 600);
   txt(svg, X + 30, 124 - bh, num(wts[i] * x), 10, INK, 700);
  });
  var tot = 2 * S[0] + 2 * S[1] + 2 * S[2] + S[3];
  setCap(c, '$E_8(' + m + ',' + n + ')=2N_{(1,7)}+2N_{(2,6)}+2N_{(3,5)}+N_{(4,4)}=' + num(tot) + '$, which matches the table: $' + num(E(m, n, 8)) + '$. Yellow is the full count of each kind; green is the remainder $R$, what is left after taking away the single-side patterns (only the balanced kind has them, $4\\binom{m-2}6+4\\binom{n-2}6=' + num(single) + '$ here). Every remainder is $\\ge0$.');
 }
 draw();
};

/* ---------- 16. building a grid column by column ---------- */
VIZ.transfer = function (el) {
 var m = 3, cols = [], pairs = 0;
 (function rec(c) { if (c.length === m) { cols.push(c.slice()); return; } for (var x = 0; x < 3; x++) if (!c.length || c[c.length - 1] !== x) { c.push(x); rec(c); c.pop(); } })([]);
 cols.forEach(function (a) { cols.forEach(function (b) { if (a.every(function (x, i) { return x !== b[i]; })) pairs++; }); });
 var COLS = ['#93c5fd', '#fca5a5', '#86efac'];
 var svg = H.svgBox(el, 360, 120, 'The 12 columns of height 3');
 cols.forEach(function (c, k) { c.forEach(function (x, i) { s('rect', { x: 8 + k * 29, y: 10 + i * 22, width: 22, height: 20, fill: COLS[x], stroke: '#fff' }, svg); }); });
 txt(svg, 180, 105, '12 columns · ' + pairs + ' allowed side-by-side pairs', 13, INK, 600);
 var r = row(el), nn = 4, out = h('div', { 'class': 'mi-tab' }); el.appendChild(out);
 slider(r, 'Number of columns n', 2, 8, nn, function (v) { nn = v; draw(); });
 var c = cap(el, '');
 function draw() {
  var line = '<table><tr><th>d</th>'; for (var d = 2; d <= 8; d++) line += '<th>' + d + '</th>'; line += '</tr><tr><th>$E_d(3,' + nn + ')$</th>';
  for (d = 2; d <= 8; d++) line += '<td>' + num(E(3, nn, d)) + '</td>';
  out.innerHTML = line + '</tr></table>'; H.math(out);
  setCap(c, 'A column is a proper 3-colouring of a path of length $m$: for $m=3$ there are $3\\cdot2\\cdot2=12$. The transfer method walks across the grid one column at a time, remembering the last two columns, because whether a cell is a peak or dip depends on its left and right neighbours. Each step adds the extrema of the middle column. The counts above for a $3\\times' + nn + '$ grid come from exactly this kind of program on this site.');
 }
 draw();
};

/* ---------- 17. seven values pin down a degree-6 polynomial ---------- */
VIZ.uniq = function (el) {
 var mrow = 7;
 var r = row(el); seg(r, 'Row m', [7, 8, 9, 10, 11, 12], 7, function (v) { mrow = v; draw(); });
 var svg = H.svgBox(el, 360, 200, 'Seven points and the degree-6 curve through them');
 var c = cap(el, '');
 function lag(xs, ys, x) { var t = 0; for (var i = 0; i < xs.length; i++) { var p = ys[i]; for (var j = 0; j < xs.length; j++) if (j !== i) p *= (x - xs[j]) / (xs[i] - xs[j]); t += p; } return t; }
 function draw() {
  clear(svg);
  var xs = [7, 8, 9, 10, 11, 12, 13], ys = xs.map(function (n) { return E(mrow, n, 8); }), y14 = E(mrow, 14, 8), pred = lag(xs, ys, 14);
  var X = function (n) { return 20 + (n - 6.5) * 42; }, top = Math.max(y14, pred) * 1.05, Y = function (v) { return 180 - 160 * v / top; };
  var d = ''; for (var x = 6.6; x <= 14.2; x += 0.05) d += (d ? 'L' : 'M') + X(x).toFixed(1) + ' ' + Y(lag(xs, ys, x)).toFixed(1);
  s('path', { d: d, fill: 'none', stroke: ACCENT, 'stroke-width': 2 }, svg);
  xs.forEach(function (n, i) { s('circle', { cx: X(n), cy: Y(ys[i]), r: 5, fill: INK }, svg); txt(svg, X(n), 196, String(n), 10, '#64748b', 600); });
  s('circle', { cx: X(14), cy: Y(y14), r: 7, fill: 'none', stroke: ORANGE, 'stroke-width': 2.5 }, svg); txt(svg, X(14), 196, '14', 10, ORANGE, 700);
  setCap(c, 'Black dots: the exact counts $E_8(' + mrow + ',n)$ for $n=7,\\dots,13$. Exactly one curve of degree at most 6 passes through seven points (blue). It predicts $' + num(Math.round(pred)) + '$ at $n=14$; the real count there is $' + num(y14) + '$ (orange ring). This is the idea of Lemma 5.1, used along six rows at once.');
 }
 draw();
};

/* ---------- 18. the degree-6 parts cancel ---------- */
VIZ.cancel = function (el) {
 var m = 9, n = 11;
 var r1 = row(el);
 slider(r1, 'm', 7, 12, m, function (v) { m = v; draw(); });
 slider(r1, 'n', 7, 14, n, function (v) { n = v; draw(); });
 var c = cap(el, '');
 function draw() {
  var e = E(m, n, 8), sgl = 4 * binom(m - 2, 6) + 4 * binom(n - 2, 6), A = e - sgl;
  var lead5 = (m + n) / 15 * (2 * Math.pow(m, 4) + 43 * Math.pow(m, 3) * n + 27 * m * m * n * n + 43 * m * Math.pow(n, 3) + 2 * Math.pow(n, 4));
  setCap(c, '$E_8(' + m + ',' + n + ')=' + num(e) + '$ (exact count), and $\\hat p_8(' + m + ',' + n + ')=' + num(p8(m, n)) + '$. Single-side part: $4\\binom{' + (m - 2) + '}6+4\\binom{' + (n - 2) + '}6=' + num(sgl) + '$. What is left: $A_8=' + num(A) + '$. The $m^6$ and $n^6$ terms cancel because $4/6!=1/180$; the biggest part left is the degree-5 piece $\\tfrac{m+n}{15}(2m^4+43m^3n+27m^2n^2+43mn^3+2n^4)\\approx' + num(Math.round(lead5)) + '$ here.');
 }
 draw();
};

/* ---------- 19. growth along a ray ---------- */
VIZ.growth = function (el) {
 var svg = H.svgBox(el, 360, 200, 'Growth of the counts on log scales');
 var c = cap(el, '');
 var X = function (t) { return 30 + (Math.log(t) - Math.log(7)) / (Math.log(12) - Math.log(7)) * 300; };
 var lo = Math.log(1e4), hi = Math.log(1e7), Y = function (v) { return 180 - (Math.log(v) - lo) / (hi - lo) * 160; };
 var e = '', a = '';
 for (var t = 7; t <= 12; t++) { var ev = E(t, t, 8), av = ev - 8 * binom(t - 2, 6); e += (e ? 'L' : 'M') + X(t) + ' ' + Y(ev); a += (a ? 'L' : 'M') + X(t) + ' ' + Y(av); s('circle', { cx: X(t), cy: Y(ev), r: 3.5, fill: ACCENT }, svg); s('circle', { cx: X(t), cy: Y(av), r: 3.5, fill: GREEN }, svg); txt(svg, X(t), 196, t + '×' + t, 9, '#64748b', 600); }
 s('path', { d: e, fill: 'none', stroke: ACCENT, 'stroke-width': 2 }, svg); s('path', { d: a, fill: 'none', stroke: GREEN, 'stroke-width': 2 }, svg);
 txt(svg, 330, Y(E(12, 12, 8)) - 8, 'E₈', 12, ACCENT, 700, 'end'); txt(svg, 330, Y(E(12, 12, 8) - 8 * binom(10, 6)) + 16, 'A₈', 12, GREEN, 700, 'end');
 cap(el, 'Both scales are logarithmic, so a polynomial of degree $k$ looks like a line of slope about $k$ far out. A nonnegative polynomial that never grows faster than $(m+n)^k$ cannot have degree more than $k$: that is Lemma 7.2. Along the diagonal $m=n$ these counts are still growing into their final slopes (6 for $E_8$, 5 for $A_8$).');
};

/* ---------- 20. sixth differences of the thin strips ---------- */
VIZ.diffs = function (el) {
 var m = 2;
 var r = row(el); seg(r, 'Rows m', [2, 3, 4, 5, 6], 2, function (v) { m = v; draw(); });
 var out = h('div', { 'class': 'mi-diff' }); el.appendChild(out);
 var c = cap(el, '');
 function draw() {
  var v = []; for (var n = 7; n <= 13; n++) v.push(E(m, n, 8) - 4 * binom(m - 2, 6) - 4 * binom(n - 2, 6));
  var html = '', k = 0;
  while (v.length) { html += '<div><b>' + (k ? 'Δ' + '<sup>' + k + '</sup>' : 'A<sub>8</sub>') + '</b>' + v.map(function (x) { return '<span' + (v.length === 1 ? ' class="zero"' : '') + '>' + num(x) + '</span>'; }).join('') + '</div>'; if (v.length === 1) break; v = v.slice(1).map(function (x, i) { return x - v[i]; }); k++; }
  out.innerHTML = html;
  setCap(c, 'The first row gives $A_8(' + m + ',n)$ for $n=7,\\dots,13$, from this site’s counts (they match Table 2). Each row below is the differences of the row above. After six rounds only $0$ is left, which is what happens exactly when the values come from a polynomial of degree at most 5.');
 }
 draw();
};

/* ---------- 21. the parameter count ---------- */
VIZ.params = function (el) {
 var g = [[4, 3, 2, 1, 0], [3, 2, 1, 2, 1], [2, 1, 2, 1, 2], [1, 0, 1, 2, 3]], m = 4, n = 5;
 var G = grid(el, m, n, { size: 46, label: 'A pattern with 4 minima and 4 maxima' });
 var ex = extrema(g);
 for (var i = 0; i < m; i++) for (var j = 0; j < n; j++) { var k = kind(g, i, j); G.labels[i][j].textContent = String(g[i][j]); G.cells[i][j].setAttribute('fill', k === 'max' ? '#fed7aa' : k === 'min' ? '#bfdbfe' : '#fff'); }
 cap(el, 'This pattern has $k=4$ minima (blue). Gupta’s envelope construction rebuilds the whole pattern from the positions of the smaller class of extrema ($2k=8$ coordinates: a row and a column for each) and $k-1=3$ relative offsets: $8+3=11=3\\lfloor 8/2\\rfloor-1$ numbers. Each coordinate has at most $m$ or $n$ choices and each offset at most about $2(m+n)$, so there are at most about $(m+n)^{11}$ patterns.');
 void ex;
};

/* ---------- 22. what this site checked ---------- */
VIZ.checks01 = function (el) {
 el.appendChild(h('div', { 'class': 'mi-tab mi-checks' }, '<table><tr><th>check</th><th>range</th><th>result</th></tr>' +
  '<tr><td>Full search of the real flip graph: diameter = formula</td><td>2×2 to 2×8, 3×3 to 3×6, 4×4, 4×5</td><td>✓ all 13</td></tr>' +
  '<tr><td>Flip distance = spread score, for every pair</td><td>up to 3×5, 4×4, 2×6</td><td>✓</td></tr>' +
  '<tr><td>Proposition 3.3 over all order ideals</td><td>152,362 ideals, m ≤ 10, n ≤ 8</td><td>✓</td></tr>' +
  '<tr><td>Lemmas 2.1, 3.1, 3.2, 4.1, (6)</td><td>2 ≤ n ≤ m ≤ 8</td><td>✓</td></tr>' +
  '<tr><td>Proposition 4.2 and best chain = formula</td><td>2 ≤ n ≤ m ≤ 40</td><td>✓</td></tr>' +
  '<tr><td>Closed form = direct dispersion; Remark 5.4</td><td>1 ≤ m, n ≤ 40; n &lt; 60</td><td>✓</td></tr>' +
  '<tr><td>Section 6 counts 2,268,801 and 1,770</td><td>as stated</td><td>✓</td></tr></table>'));
 cap(el, 'This site’s own programs (Python and C), written separately from the paper’s script. Checks are not proofs, but every one agrees with the paper.');
};
VIZ.checks02 = function (el) {
 el.appendChild(h('div', { 'class': 'mi-tab mi-checks' }, '<table><tr><th>check</th><th>range</th><th>result</th></tr>' +
  '<tr><td>Own transfer counts = brute-force degrees</td><td>2×2 to 4×5</td><td>✓</td></tr>' +
  '<tr><td>Table 1 (42 values) and the n = 14 hold-out</td><td>m = 7..12</td><td>✓</td></tr>' +
  '<tr><td>Formula (9) equals every count</td><td>7 ≤ m ≤ 12, 7 ≤ n ≤ 14</td><td>✓</td></tr>' +
  '<tr><td>Table 2 (35 values), sixth differences 0</td><td>m = 2..6</td><td>✓</td></tr>' +
  '<tr><td>Degree-5 part and Appendix A expansion</td><td>exact algebra</td><td>✓</td></tr>' +
  '<tr><td>Split counts: (1), R ≥ 0, row polynomials</td><td>m ≤ 12, n ≤ 14</td><td>✓</td></tr>' +
  '<tr><td>Each R(a,b) fits a degree-5 polynomial</td><td>48 high-region grids</td><td>✓</td></tr></table>'));
 cap(el, 'This site’s own programs, written separately from the paper’s verifier. The last two rows go further than the paper’s tables: they track minima and maxima separately and test each remainder directly.');
};
});
