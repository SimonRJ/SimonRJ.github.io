/* Interactive paper reader.
   The paper is plain HTML in the page; every element with data-r="id" is a region.
   Explanations come from window.PAPER.x[id] (assets/papers/<paper>.js).
   Hover shows a box, a click or tap selects the innermost region, a second tap
   zooms out to the region around it. Pictures in VIZ play only when pressed. */
(function () {
'use strict';
var P = window.PAPER, X = P.x;
var doc = document, $ = function (s, r) { return (r || doc).querySelector(s); };
var $$ = function (s, r) { return Array.prototype.slice.call((r || doc).querySelectorAll(s)); };
var reduce = window.matchMedia && matchMedia('(prefers-reduced-motion: reduce)').matches;
var SVGNS = 'http://www.w3.org/2000/svg';

function esc(s) { return String(s).replace(/[&<>"']/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]; }); }
function math(node) {
 if (window.renderMathInElement) window.renderMathInElement(node, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }], throwOnError: false });
}
function tex(s) { return window.katex ? window.katex.renderToString(s, { throwOnError: false }) : esc(s); }
function h(tag, attrs, html) {
 var e = doc.createElement(tag);
 if (attrs) for (var k in attrs) e.setAttribute(k, attrs[k]);
 if (html != null) e.innerHTML = html;
 return e;
}
function s(tag, attrs, parent) {
 var e = doc.createElementNS(SVGNS, tag);
 for (var k in attrs) e.setAttribute(k, attrs[k]);
 if (parent) parent.appendChild(e);
 return e;
}
function store(k, v) { try { if (v === undefined) return JSON.parse(localStorage.getItem(k) || 'null'); localStorage.setItem(k, JSON.stringify(v)); } catch (e) { return null; } }

/* ---------- regions ---------- */
if (!doc.getElementById('transcript')) math(doc.getElementById('paper'));
window.formulaGuide?.prepare(P);
var regions = $$('[data-r]');
var byId = {};
regions.forEach(function (el) {
 var id = el.getAttribute('data-r'), x = X[id];
 byId[id] = el;
 if (x) el.setAttribute('data-kind', x.kind);
 el.setAttribute('tabindex', '0');
 if (!el.hasAttribute('aria-label')) el.setAttribute('aria-label', (x ? x.kind + ': ' : '') + el.textContent.replace(/\s+/g, ' ').trim().slice(0, 80));
});
function parentOf(el) {
 if (P.original) return byId[X[idOf(el)].parent] || null;
 var p = el.parentElement && el.parentElement.closest('[data-r]'); return p || null; }
function childrenOf(el) { return childMap.get(el) || []; }
function idOf(el) { return el.getAttribute('data-r'); }
var childMap = new Map();
regions.forEach(function (r) {
 var parent = parentOf(r);
 if (!childMap.has(parent)) childMap.set(parent, []);
 childMap.get(parent).push(r);
});
// In a long full text the walk goes passage by passage. Sentences and formulas stay clickable.
var walk = regions.filter(function (r) { return !(P.pictures ? /^(ref|formula|sentence)\d/ : /^ref\d/).test(idOf(r)) && X[idOf(r)]; });

var visited = {};
(store('reader-' + P.id) || []).forEach(function (k) { visited[k] = 1; });
var current = null, hov = null;

function progress() {
 var n = 0; walk.forEach(function (r) { if (visited[idOf(r)]) n++; });
 $('#pbar').style.width = (100 * n / walk.length).toFixed(1) + '%';
 $('#ptext').textContent = n + ' of ' + walk.length + ' parts explored';
}

// WebKit limits history changes during rapid keyboard navigation. Always
// update the selected step immediately and coalesce only the URL writes.
var hashTimer, lastHashWrite = -Infinity;
function rememberHash(id) {
 clearTimeout(hashTimer);
 if (location.hash.slice(1) === id) return;
 function commit() {
  if (!current || idOf(current) !== id) return;
  try { history.replaceState(null, '', '#' + id); }
  catch (err) { if (err.name !== 'SecurityError') throw err; }
  lastHashWrite = performance.now();
 }
 var delay = 350 - (performance.now() - lastHashWrite);
 if (delay > 0) hashTimer = setTimeout(commit, delay);
 else commit();
}

var preview = null;
function showPreview(el) {
 if (window.formulaGuide?.is(current) && !doc.body.classList.contains('sheet-min')) return;
 if (!el || preview === el || el === current && !preview) return;
 if (preview) preview.classList.remove('hov');
 preview = el; el.classList.add('hov');
 render(el,true);
}
/* After a jump the page moves under a still pointer. Keep the chosen note until the reader moves the pointer or scrolls. */
function hoverOn(t) {
 var r = t.closest('[data-r]');
 if (P.original || r === hov) return;
 if (hov) hov.classList.remove('hov');
 hov = r; if (r) { r.classList.add('hov'); if (!narrow() && matchMedia('(hover:hover)').matches) showPreview(r); }
}
var hold = null, at = { x: 0, y: 0 };
doc.addEventListener('mousemove', function (e) {
 at = { x: e.clientX, y: e.clientY };
 if (!hold || Math.hypot(at.x - hold.x, at.y - hold.y) < 8) return;
 var el = hold.over; hold = null;
 if (el && el === e.target) hoverOn(el);
});
doc.addEventListener('wheel', function () { hold = null; }, { passive: true });
function select(el, scroll) {
 if (scroll) hold = { x: at.x, y: at.y, over: null };
 if (preview) preview.classList.remove('hov');
 preview = null;
 if (!el) return;
 if (current) current.classList.remove('sel');
 current = el; el.classList.add('sel');
 var id = idOf(el);
 visited[id] = 1; store('reader-' + P.id, Object.keys(visited)); progress();
 render(el);
 if (scroll && P.focusRegion) P.focusRegion(id);
 else if (scroll && !sheet.hidden) {
  var r = el.getBoundingClientRect(), vh = innerHeight * (narrow() ? 0.45 : 1);
  if (r.top < 70 || r.bottom > vh) el.scrollIntoView({ block: narrow() || r.height > vh * .8 ? 'start' : 'center', behavior: reduce ? 'auto' : 'smooth' });
 }
 $$('#roadmap button').forEach(function (b) { b.setAttribute('aria-current', within(el, b.dataset.go) ? 'step' : 'false'); });
 rememberHash(id);
}
function within(el, id) {
 if (P.original) return idOf(el) === id || X[idOf(el)].parent === id;
 var t = byId[id]; return t && (t === el || t.contains(el)); }
function narrow() { return innerWidth < (window.paperNarrowBelow || 960); }

/* ---------- the panel ---------- */
/* Only a picture made for this very part is shown beside its explanation. */
var shown = null;
function picture(x) { return x.viz && VIZ[x.viz] ? { key: x.viz, at: x.at } : null; }
function mountPicture(slot, show) {
 // Keep a running animation when the pointer moves to a part with the same picture.
 if (!shown || shown.key !== show.key || shown.at !== show.at) {
  var box = doc.createElement('div'), v = doc.createElement('div');
  v.className = 'viz'; v.id = 'viz'; box.className = 'p-show'; box.append(v); slot.replaceWith(box);
  shown = { key: show.key, at: show.at, box: box };
  VIZ[show.key](v, show.at); math(v); window.visualGuide?.decorate(v, show.key);
 } else slot.replaceWith(shown.box);
 shown.box.querySelectorAll('.p-cap').forEach(function (n) { n.remove(); });
 var info = (P.pics || {})[show.key];
 if (info) { var c = doc.createElement('p'); c.className = 'p-cap'; c.innerHTML = info.lab ? info.say : '<b>' + info.head + (/[.?!]$/.test(info.head) ? '' : '.') + '</b> ' + info.say; shown.box.append(c); math(c); }
}
var panel = $('#panelIn');
function render(el, isPreview) {
 window.visualGuide?.beforeRender();
 var id = idOf(el), x = X[id] || { kind: 'Part', head: 'This part', say: 'No note yet.' };
 var chain = [], p = parentOf(el);
 while (p) { chain.unshift(p); p = parentOf(p); }
 var i = walk.indexOf(el);
 var out = '<div class="p-top"><nav class="p-crumbs" aria-label="Where this part sits">' +
  chain.map(function (c) { return '<button type="button" data-go="' + idOf(c) + '">' + esc((X[idOf(c)] || {}).kind || '') + '</button><span aria-hidden="true">›</span>'; }).join('') +
  '<span class="kchip k-' + kindClass(x.kind) + '">' + esc(x.kind) + '</span></nav>' +
  '<button type="button" class="p-min" id="pmin" aria-label="Hide explanation">Hide</button></div>' +
  '<h2 class="p-head">' + x.head + '</h2>' +
  '<div class="p-say">' + x.say + '</div>';
 if (x.sym && x.sym.length) out += '<div class="p-sym"><h3>The symbols</h3><dl>' + x.sym.map(function (s) { return '<div><dt>' + tex(s[0]) + '</dt><dd>' + s[1] + '</dd></div>'; }).join('') + '</dl></div>';
 var show = picture(x);
 if (show) out += '<div id="pshow"></div>';
 if (x.work) out += '<div class="p-work" id="pwork"></div>';
 if (x.detail) out += '<div class="p-detail"><h3>In plain terms</h3>' + x.detail + '</div>';
 if (x.deep) out += '<div class="p-deep"><h3>In more depth</h3><p>' + x.deep + '</p></div>';
 if (x.why) out += '<div class="p-why"><h3>Why it is here</h3><p>' + x.why + '</p></div>';
 if (x.check) out += '<div class="p-check" id="pcheck"></div>';
 if (x.flow && (x.flow.from || x.flow.to)) out += '<div class="p-flow"><h3>The thread of the argument</h3><ol>' +
  [['from', 'Just before'], ['here', 'You are here'], ['to', 'This leads to']].map(function (w) {
   var id = x.flow[w[0]]; if (w[0] === 'here') return '<li class="now"><span>' + w[1] + '</span><b>' + x.head + '</b></li>';
   return id && X[id] ? '<li><span>' + w[1] + '</span><button type="button" data-go="' + id + '">' + X[id].head + '</button></li>' : ''; }).join('') + '</ol></div>';
 if (x.note) out += '<div class="p-note">' + x.note + '</div>';
 out += '<div class="p-nav">' +
  '<button type="button" class="btn" data-step="-1"' + (i === 0 || i < 0 && !P.pictures ? ' disabled' : '') + '>Previous</button>' +
  (chain.length ? '<button type="button" class="btn" data-go="' + idOf(chain[chain.length - 1]) + '">Zoom out</button>' : '') +
  '<button type="button" class="btn primary" data-step="1"' + (i >= walk.length - 1 ? ' disabled' : '') + '>Next part</button></div>';
 panel.innerHTML = out;
 math(panel);
 if (!isPreview && window.formulaGuide?.is(el)) {
  try { window.formulaGuide.mount(el,panel,x,P,math); }
  catch (error) { console.error('Formula walkthrough',error); }
 }
 if (show) mountPicture($('#pshow'), show);
 if (x.work) worked($('#pwork'), x.work);
 if (x.check) checkYourself($('#pcheck'), x.check);
 doc.body.classList.add('has-sel');
 doc.body.classList.remove('sheet-min');
 if (typeof P.selected === 'function') P.selected(id, i, walk.length, !!isPreview);
 $('#panel').scrollTop = 0;
}
/* Between two states of a picture, shapes glide to their new places and new ones fade in. */
var MOVES = { rect: ['x', 'y', 'width', 'height'], circle: ['cx', 'cy', 'r'], line: ['x1', 'y1', 'x2', 'y2'], text: ['x', 'y'], polygon: ['points'] };
window.smoothSvg = function (svg, before, time) {
 var now = Array.prototype.slice.call(svg.children), run = svg.run = (svg.run || 0) + 1;
 if (reduce || !before.length || now.length > 420 || before.length > 420) return;
 function look(n) { return n.tagName + (n.tagName === 'text' ? n.textContent : '') + '|' + n.getAttribute('fill') + '|' + n.getAttribute('stroke'); }
 function nums(n) { return MOVES[n.tagName].map(function (a) { return n.getAttribute(a) || '0'; }).join(' ').split(/[ ,]+/).map(Number); }
 var pool = {}, jobs = [], fresh = [];
 before.forEach(function (n) { if (MOVES[n.tagName]) (pool[look(n)] = pool[look(n)] || []).push(n.goal || nums(n)); });
 now.forEach(function (n) {
  if (!MOVES[n.tagName]) return;
  var a = (pool[look(n)] || []).shift(), b = nums(n);
  if (!a || a.length !== b.length) fresh.push(n);
  else if (a.some(function (v, i) { return Math.abs(v - b[i]) > .5; })) { n.goal = b; jobs.push([n, a, b]); }
 });
 function put(n, v) {
  if (n.tagName === 'polygon') { var p = []; for (var i = 0; i < v.length; i += 2) p.push(v[i].toFixed(1) + ',' + v[i + 1].toFixed(1)); n.setAttribute('points', p.join(' ')); }
  else MOVES[n.tagName].forEach(function (a, i) { n.setAttribute(a, v[i]); });
 }
 fresh.forEach(function (n) { if (n.animate) n.animate([{ opacity: 0 }, { opacity: 1 }], { duration: (time || 420), easing: 'ease-out' }); });
 if (!jobs.length) return;
 var t0 = performance.now(), T = time || 420;
 jobs.forEach(function (j) { put(j[0], j[1]); });
 (function step(t) {
  if (svg.run !== run) return;
  var u = Math.min(1, Math.max(0, (t - t0) / T)), e = 1 - Math.pow(1 - u, 3);
  jobs.forEach(function (j) { put(j[0], j[1].map(function (v, i) { return v + (j[2][i] - v) * e; })); });
  if (u < 1) requestAnimationFrame(step);
 })(t0);
};
/* A small calculation that appears line by line, and a question to try. Both come from the notes of the paper. */
var workTimer;
function worked(box, lines) {
 clearTimeout(workTimer);
 var at = 0, going = false;
 box.innerHTML = '<h3>Work it out, step by step</h3><ol></ol><div class="p-row"><button type="button" class="btn" data-w="next">Next step</button><button type="button" class="btn" data-w="play">Play</button><span aria-live="polite"></span></div>';
 var ol = $('ol', box), next = $('[data-w=next]', box), play = $('[data-w=play]', box);
 function add() {
  var l = lines[at++], li = h('li', at === lines.length ? { 'class': 'end' } : null, '<div class="w-tex">' + l[0] + '</div>' + (l[1] ? '<div class="w-why">' + l[1] + '</div>' : ''));
  ol.append(li); math(li);
  if (!reduce && li.animate && at > 1) li.animate([{ opacity: 0, transform: 'translateY(-6px)' }, { opacity: 1, transform: 'none' }], { duration: 420, easing: 'ease-out' });
  buttons();
 }
 function buttons() {
  next.textContent = at < lines.length ? 'Next step' : 'Start again';
  play.textContent = going ? 'Pause' : 'Play'; play.hidden = at >= lines.length;
  $('.p-row span', box).textContent = 'Step ' + at + ' of ' + lines.length;
 }
 function stop() { going = false; clearTimeout(workTimer); buttons(); }
 function run() { if (!going || !doc.body.contains(box)) return; add(); if (at >= lines.length) stop(); else workTimer = setTimeout(run, 1900); }
 next.onclick = function () { stop(); if (at >= lines.length) { ol.innerHTML = ''; at = 0; } add(); };
 play.onclick = function () { if (going) stop(); else { going = true; run(); } };
 add();
}
function checkYourself(box, q) {
 var opts = q[1].map(function (t, i) { return [t, !i]; }), n = q[0].length % opts.length;
 opts = opts.slice(n).concat(opts.slice(0, n));
 box.innerHTML = '<h3>Check yourself</h3><p>' + q[0] + '</p><div class="p-opts">' + opts.map(function (o, i) { return '<button type="button" data-i="' + i + '">' + o[0] + '</button>'; }).join('') + '</div><p class="p-ans" aria-live="polite"></p>';
 math(box);
 $$('button', box).forEach(function (b) { b.onclick = function () {
  var right = opts[+b.dataset.i][1];
  $$('button', box).forEach(function (c) { c.classList.remove('yes', 'no'); });
  b.classList.add(right ? 'yes' : 'no');
  var a = $('.p-ans', box); a.innerHTML = right ? '<b>Right.</b> ' + q[2] : '<b>Not this one.</b> Look at the explanation above and try again.'; math(a);
 }; });
}
function stripTags(s) { return s.replace(/<[^>]+>/g, ''); }
function kindClass(k) {
 k = (k || '').toLowerCase();
 if (/definition/.test(k)) return 'def';
 if (/theorem|conjecture|lemma|proposition|criterion/.test(k)) return 'thm';
 if (/proof/.test(k)) return 'proof';
 if (/example|known/.test(k)) return 'ex';
 if (/formula/.test(k)) return 'eq';
 if (/construction|observation|counting/.test(k)) return 'key';
 if (/remark/.test(k)) return 'rem';
 return 'ctx';
}
function intro() {
 if (P.intro) { panel.innerHTML = P.intro; math(panel); return; }
 panel.innerHTML = '<h2 class="p-head">How to read this paper</h2>' +
  '<div class="p-say"><p><b>Hover or tap</b> any sentence, formula or block on the page. A box appears round it, and this panel explains it in plain words.</p>' +
  '<p><b>Tap the same part again</b> to zoom out to the paragraph, proof or section around it. Some boxes are one symbol-packed formula; others are a whole proof.</p>' +
  '<p><b>Walk me through it</b> steps through every part in order. The arrow keys do the same.</p>' +
  '<p>Pictures with a <b>Play</b> button only move when you press it.</p></div>' +
  '<div class="p-why"><h3>How a paper is built</h3><p>Nearly every maths paper uses the same building blocks. This one has them all:</p></div>' +
  '<div class="anat">' + [['def', 'Definition', 'fixes exactly what a word means'], ['ex', 'Example', 'tests the definitions on a small case'], ['thm', 'Conjecture / Theorem', 'the precise claim'], ['proof', 'Proof', 'the argument that the claim is true'], ['rem', 'Remark', 'a comment or limitation'], ['ctx', 'Context', 'history, motivation, references']].map(function (a) { return '<div><span class="kchip k-' + a[0] + '">' + a[1] + '</span><span>' + a[2] + '</span></div>'; }).join('') + '</div>';
}

/* ---------- events on the paper ---------- */
var sheet = $('#paper');
if (P.original) {
 P.attach({select: function (id, scroll) {select(byId[id], scroll);},
  preview: function (id) { showPreview(byId[id]); },
  activate: function(id) {
   var el=byId[id];
   if (el && current===el && (!preview || preview===el) && parentOf(el)) el=parentOf(el);
   if (el) select(el,false);
  }
 });
} else {
sheet.addEventListener('mouseover', function (e) {
 if (hold) hold.over = e.target; else hoverOn(e.target);
});
sheet.addEventListener('mouseleave', function () { if (hov) hov.classList.remove('hov'); hov = null; });
sheet.addEventListener('click', function (e) {
 if (e.target.closest('a')) return;
 var r = e.target.closest('[data-r]');
 if (!r) return;
 if (r === current && (!preview || preview === r) && parentOf(r)) r = parentOf(r);
 else if (current && current.contains(r) && current !== r) { /* inner part of the selected block: go in */ }
 select(r, false);
});
}
sheet.addEventListener('readerjump',e=>select(e.target,false));
sheet.addEventListener('keydown', function (e) {
 if ((e.key === 'Enter' || e.key === ' ') && e.target.hasAttribute('data-r')) { e.preventDefault(); select(e.target === current && parentOf(e.target) ? parentOf(e.target) : e.target, false); }
});
doc.addEventListener('click', function (e) {
 var b = e.target.closest('[data-go],[data-step]');
 if (!b || sheet.contains(b)) return;
 if (b.dataset.go) { select(byId[b.dataset.go], true); if (b.closest('.gloss')) toggleGloss(false); }
 else step(+b.dataset.step);
 if (b.id === 'pmin') return;
});
doc.addEventListener('click', function (e) { if (e.target.id === 'pmin') doc.body.classList.toggle('sheet-min'); });
function step(d) {
 var i = preview || current ? walk.indexOf(preview || current) : -1;
 if (i < 0 && current) { i = walk.indexOf(regions.filter(function (r) { return walk.indexOf(r) >= 0 && (r.compareDocumentPosition(current) & 4); }).pop() || walk[0]); }
 var n = Math.max(0, Math.min(walk.length - 1, i + d));
 select(walk[n], true);
}
doc.addEventListener('keydown', function (e) {
 var t = e.target.tagName;
 if (t === 'INPUT' || t === 'TEXTAREA' || t === 'SELECT' || e.metaKey || e.ctrlKey || e.altKey) return;
 if (e.key === 'ArrowRight' || e.key === 'j') { e.preventDefault(); step(1); }
 else if (e.key === 'ArrowLeft' || e.key === 'k') { e.preventDefault(); step(-1); }
 else if (e.key === 'Escape' && preview && current) select(current,false);
 else if (e.key === 'Escape' && current && parentOf(current)) select(parentOf(current), true);
});
$('#start').addEventListener('click', function () { select(walk[0], true); });
$('#labels').addEventListener('click', function () {
 var on = doc.body.classList.toggle('labels');
 this.setAttribute('aria-pressed', on ? 'true' : 'false');
});
function toggleGloss(on) {
 var g = $('#gloss'), b = $('#glossBtn');
 if (on === undefined) on = g.hidden;
 g.hidden = !on; b.setAttribute('aria-expanded', on ? 'true' : 'false');
}
$('#glossBtn').addEventListener('click', function () { toggleGloss(); });

/* roadmap and glossary */
$('#roadmap').innerHTML = P.roadmap.map(function (r, i) { return '<button type="button" data-go="' + r[0] + '"><b>' + (i + 1) + '</b><span>' + esc(r[1]) + '</span><small>' + esc(r[2]) + '</small></button>'; }).join('');
math($('#roadmap'));
$('#glossList').innerHTML = '<h2>Symbols in this paper</h2><dl>' + P.glossary.map(function (g) {
 return '<div><dt>' + tex(g[0]) + '</dt><dd>' + g[1] + ' <button type="button" class="see" data-go="' + g[2] + '">See it</button></dd></div>';
}).join('') + '</dl>';
math($('#glossList'));

/* ---------- picture helpers ---------- */
function svgBox(el, w, hgt, label) {
 var svg = s('svg', { viewBox: '0 0 ' + w + ' ' + hgt, role: 'img', 'aria-label': label });
 el.appendChild(svg); return svg;
}
function line(svg, x1, y1, x2, y2, cls) { return s('line', { x1: x1, y1: y1, x2: x2, y2: y2, 'class': cls || '' }, svg); }
function text(svg, x, y, str, cls, anchor) { var t = s('text', { x: x, y: y, 'class': cls || '', 'text-anchor': anchor || 'middle' }, svg); return label(t, str); }
/* A drawn label: d_l gets a small low l, and e^(−x) a small raised −x. */
function label(t, str) {
 t.textContent = '';
 var low = 0;
 String(str == null ? '' : str).split(/([_^])(?:\(((?:[^()]|\([^()]*\))*)\)|([−-]?[A-Za-z0-9]+))/).forEach(function (part, i, all) {
  var k = i % 4;
  if (k === 1 || !part) return;
  if (!k) { if (low) s('tspan', { dy: -low }, t).textContent = part; else t.append(part); low = 0; return; }
  var next = all[i - (k === 2 ? 1 : 2)] === '_' ? 3 : -5;
  s('tspan', { dy: next - low, 'font-size': '75%' }, t).textContent = part; low = next;
 });
 return t;
}
function playButton(label) { return h('button', { type: 'button', 'class': 'btn play' }, '<svg width="14" height="14" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4v16l13-8z" fill="currentColor"/></svg>' + (label || 'Play')); }
function sleep(ms) { return new Promise(function (r) { setTimeout(r, reduce ? 0 : ms); }); }
var runToken = 0; /* cancels an animation when the panel changes */
function token() { return ++runToken; }
function alive(t, el) { return t === runToken && doc.body.contains(el); }
function cap(el, html) { var p = h('p', { 'class': 'vcap' }, html); el.appendChild(p); return p; }

/* polynomial helpers: coefficients low to high */
function pval(c, x) { var v = 0; for (var i = c.length - 1; i >= 0; i--) v = v * x + c[i]; return v; }
function roots(c) { /* Durand-Kerner for small degree, real coefficients */
 var n = c.length - 1, a = c.map(function (v) { return v / c[n]; }), z = [], i, k;
 for (i = 0; i < n; i++) z.push([Math.cos(2 * Math.PI * i / n + 0.4) * 1.3, Math.sin(2 * Math.PI * i / n + 0.4) * 1.3]);
 function ev(x) { var re = 0, im = 0; for (var j = n; j >= 0; j--) { var r2 = re * x[0] - im * x[1] + (j === n ? 1 : a[j]); im = re * x[1] + im * x[0]; re = r2; } return [re, im]; }
 for (k = 0; k < 300; k++) {
  for (i = 0; i < n; i++) {
   var num = ev(z[i]), den = [1, 0];
   for (var j = 0; j < n; j++) if (j !== i) { var d = [z[i][0] - z[j][0], z[i][1] - z[j][1]]; den = [den[0] * d[0] - den[1] * d[1], den[0] * d[1] + den[1] * d[0]]; }
   var q = den[0] * den[0] + den[1] * den[1] || 1e-30;
   z[i] = [z[i][0] - (num[0] * den[0] + num[1] * den[1]) / q, z[i][1] - (num[1] * den[0] - num[0] * den[1]) / q];
  }
 }
 return z;
}
function binom(n, k) { if (k < 0 || k > n) return 0; var r = 1; for (var i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); }
function Fval(x) { var t = 1, sum = 1; for (var k = 1; k < 80; k++) { t *= x / (k * k); sum += t; if (Math.abs(t) < 1e-17 * Math.max(1, Math.abs(sum)) && k > 10) break; } return sum; }
function fmt(v, d) { return (v < 0 ? '−' : '') + Math.abs(v).toFixed(d); }

/* a small plotting frame: x range, y range, in a w×h svg */
function frame(svg, w, hgt, xr, yr, pad) {
 pad = pad || 28;
 var X = function (x) { return pad + (x - xr[0]) / (xr[1] - xr[0]) * (w - 2 * pad); };
 var Y = function (y) { return hgt - pad + 4 - (y - yr[0]) / (yr[1] - yr[0]) * (hgt - 2 * pad); };
 return { X: X, Y: Y };
}
function pathOf(fn, F, xr, yr, steps) {
 var d = '', pen = false;
 for (var i = 0; i <= steps; i++) {
  var x = xr[0] + (xr[1] - xr[0]) * i / steps, y = fn(x);
  if (!isFinite(y)) { pen = false; continue; }
  var yc = Math.max(yr[0] - 0.5, Math.min(yr[1] + 0.5, y));
  d += (pen ? 'L' : 'M') + F.X(x).toFixed(1) + ' ' + F.Y(yc).toFixed(1);
  pen = true;
 }
 return d;
}
function signZeros(fn, xr, steps) { /* real zeros by sign change, excluding the end points */
 var out = [], px = xr[0], pv = fn(px);
 for (var i = 1; i < steps; i++) {
  var x = xr[0] + (xr[1] - xr[0]) * i / steps, v = fn(x);
  if (pv === 0 || (pv < 0) !== (v < 0)) { var a = px, b = x, fa = pv; for (var k = 0; k < 40; k++) { var m = (a + b) / 2, fm = fn(m); if ((fa < 0) === (fm < 0)) { a = m; fa = fm; } else b = m; } out.push((a + b) / 2); }
  px = x; pv = v;
 }
 return out;
}

/* ---------- pictures ---------- */
var VIZ = {};

/* Hasse diagrams: tap a dot to see what must come before and after it */
VIZ.hasse = function (el) {
 var posets = {
  'P₂,₂': { nodes: { 1: [70, 150], 2: [70, 60], 3: [170, 150], 4: [170, 60] }, edges: [[1, 2], [3, 4], [3, 2]] },
  'P₃,₄': { nodes: { 1: [80, 170], 2: [80, 115], 3: [80, 60], 4: [190, 190], 5: [190, 140], 6: [190, 90], 7: [190, 40] }, edges: [[1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [4, 3]] }
 };
 var name = 'P₂,₂', pick = null;
 var seg = h('div', { 'class': 'seg', role: 'group', 'aria-label': 'Which poset' });
 Object.keys(posets).forEach(function (k) { var b = h('button', { type: 'button', 'aria-pressed': k === name ? 'true' : 'false' }, k); b.onclick = function () { name = k; pick = null; $$('button', seg).forEach(function (x) { x.setAttribute('aria-pressed', x === b ? 'true' : 'false'); }); draw(); }; seg.appendChild(b); });
 el.appendChild(seg);
 var holder = h('div'); el.appendChild(holder);
 var c = cap(el, '');
 function rel(pp) { /* transitive closure: below[x] = set of y with y ≺ x */
  var below = {}; Object.keys(pp.nodes).forEach(function (k) { below[k] = {}; });
  var changed = true;
  pp.edges.forEach(function (e) { below[e[1]][e[0]] = 1; });
  while (changed) { changed = false; Object.keys(below).forEach(function (x) { Object.keys(below[x]).forEach(function (y) { Object.keys(below[y]).forEach(function (z) { if (!below[x][z]) { below[x][z] = 1; changed = true; } }); }); }); }
  return below;
 }
 function draw() {
  holder.innerHTML = '';
  var pp = posets[name], below = rel(pp), svg = svgBox(holder, 260, 220, 'Hasse diagram of ' + name);
  pp.edges.forEach(function (e) { var a = pp.nodes[e[0]], b = pp.nodes[e[1]]; line(svg, a[0], a[1], b[0], b[1], 'edge' + ((e[0] === 3 && e[1] === 2 && name === 'P₂,₂') || (e[0] === 4 && e[1] === 3 && name !== 'P₂,₂') ? ' extra' : '')); });
  Object.keys(pp.nodes).forEach(function (k) {
   var p = pp.nodes[k], cls = 'node';
   if (pick) { if (k === pick) cls += ' on'; else if (below[pick][k]) cls += ' before'; else if (below[k][pick]) cls += ' after'; }
   var g = s('g', { 'class': cls, tabindex: '0', role: 'button', 'aria-label': 'Element ' + k }, svg);
   s('circle', { cx: p[0], cy: p[1], r: 15 }, g); text(g, p[0], p[1] + 5, k);
   g.addEventListener('click', function () { pick = k; draw(); });
   g.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); pick = k; draw(); } });
  });
  if (!pick) c.innerHTML = 'Lines go <b>upwards</b> from “before” to “after”. The orange line is the one extra rule. Tap a dot.';
  else {
   var bef = Object.keys(below[pick]).sort(), aft = Object.keys(pp.nodes).filter(function (k) { return below[k][pick]; }).sort();
   c.innerHTML = 'Before <b>' + pick + '</b> you must do: ' + (bef.length ? bef.join(', ') : 'nothing') + '. It must come before: ' + (aft.length ? aft.join(', ') : 'nothing') + '.';
  }
 }
 draw();
};

/* list orders, mark descents, cross out rule breakers, tally */
function orders(el, list, rules, label) {
 var box = h('div', { 'class': 'orders' }); el.appendChild(box);
 var tally = h('p', { 'class': 'tally' }); el.appendChild(tally);
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = playButton(); bar.appendChild(play);
 var rows = list.map(function (p) {
  var broken = rules.filter(function (r) { return p.indexOf(r[0]) > p.indexOf(r[1]); });
  var row = h('div', { 'class': 'order' + (broken.length ? ' broken' : '') });
  var d = 0, html = '';
  p.forEach(function (v, i) {
   html += '<span class="num">' + v + '</span>';
   if (i < p.length - 1) { var down = p[i] > p[i + 1]; if (down) d++; html += '<span class="gap' + (down ? ' down' : '') + '" aria-hidden="true">' + (down ? '↘' : '') + '</span>'; }
  });
  html += broken.length ? '<span class="why">breaks ' + broken[0][0] + ' ≺ ' + broken[0][1] + '</span>' : '<span class="dc">' + d + (d === 1 ? ' descent' : ' descents') + '</span>';
  row.innerHTML = html; row.dataset.d = d; row.dataset.ok = broken.length ? '0' : '1';
  box.appendChild(row); return row;
 });
 function sum(upTo) {
  var cnt = {};
  rows.slice(0, upTo).forEach(function (r) { if (r.dataset.ok === '1') cnt[r.dataset.d] = (cnt[r.dataset.d] || 0) + 1; });
  var terms = Object.keys(cnt).sort().map(function (k) { var n = cnt[k]; k = +k; return (k === 0 ? n : (n === 1 ? '' : n) + (k === 1 ? 't' : 't^' + k)); });
  tally.innerHTML = terms.length ? '$' + label + '=' + terms.join('+') + '$' : '';
  math(tally);
 }
 sum(rows.length);
 play.onclick = async function () {
  var t = token();
  rows.forEach(function (r) { r.classList.add('dim'); });
  tally.innerHTML = '';
  for (var i = 0; i < rows.length; i++) {
   await sleep(650); if (!alive(t, el)) return;
   rows[i].classList.remove('dim'); rows[i].classList.add('flash');
   sum(i + 1);
  }
 };
}
VIZ.shuffles22 = function (el) {
 cap(el, 'All six ways to interleave the chains $1\\prec2$ and $3\\prec4$. The rule $3\\prec2$ removes one. Arrows mark descents.');
 orders(el, [[1, 2, 3, 4], [1, 3, 2, 4], [1, 3, 4, 2], [3, 1, 2, 4], [3, 1, 4, 2], [3, 4, 1, 2]], [[3, 2]], 'W(P_{2,2},t)');
};
VIZ.eulerian3 = function (el) {
 cap(el, 'With no rules, all six orders of $1,2,3$ count.');
 orders(el, [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]], [], 'W');
};

/* tap a number to swap it with its right-hand neighbour */
VIZ.descent = function (el) {
 var p = [3, 1, 4, 2, 5];
 var row = h('div', { 'class': 'order big' }); el.appendChild(row);
 var c = cap(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var mix = h('button', { type: 'button', 'class': 'btn' }, 'Shuffle'); bar.appendChild(mix);
 function draw() {
  var d = 0; row.innerHTML = '';
  p.forEach(function (v, i) {
   var b = h('button', { type: 'button', 'class': 'num', 'aria-label': 'Swap ' + v + ' with the next number' }, String(v));
   b.onclick = function () { if (i < p.length - 1) { var t = p[i]; p[i] = p[i + 1]; p[i + 1] = t; draw(); } };
   row.appendChild(b);
   if (i < p.length - 1) { var down = p[i] > p[i + 1]; if (down) d++; row.appendChild(h('span', { 'class': 'gap' + (down ? ' down' : ''), 'aria-hidden': 'true' }, down ? '↘' : '')); }
  });
  c.innerHTML = 'des $=' + d + '$. Tap a number to swap it with the one after it.';
  math(c);
 }
 mix.onclick = function () { for (var i = p.length - 1; i > 0; i--) { var j = Math.floor(Math.random() * (i + 1)), t = p[i]; p[i] = p[j]; p[j] = t; } draw(); };
 draw();
};

/* descent tops and bottoms build a shuffle */
VIZ.tops = function (el) {
 var m = 3, n = 4, B = { 1: 1 }, T = { 6: 1 };
 cap(el, 'Deck one is $1,2,3$ and deck two is $4,5,6,7$. Pick which cards are descent <b>bottoms</b> (deck one) and <b>tops</b> (deck two).');
 var pick = h('div', { 'class': 'decks' }); el.appendChild(pick);
 var out = h('div', { 'class': 'order big' }); el.appendChild(out);
 var c = cap(el, '');
 var poly = h('p', { 'class': 'tally' }); el.appendChild(poly);
 function chips(lo, hi, set, label) {
  var row = h('div', { 'class': 'deck' }, '<span class="dl">' + label + '</span>');
  for (var v = lo; v <= hi; v++) (function (v) {
   var b = h('button', { type: 'button', 'class': 'chip' + (v > m ? ' d2' : ' d1'), 'aria-pressed': set[v] ? 'true' : 'false' }, String(v));
   b.onclick = function () { if (set[v]) delete set[v]; else set[v] = 1; draw(); };
   row.appendChild(b);
  })(v);
  return row;
 }
 function draw() {
  pick.innerHTML = '';
  pick.appendChild(chips(1, m, B, 'Bottoms'));
  pick.appendChild(chips(m + 1, m + n, T, 'Tops'));
  var b = Object.keys(B).map(Number).sort(function (x, y) { return x - y; }), t = Object.keys(T).map(Number).sort(function (x, y) { return x - y; }), k = b.length;
  out.innerHTML = '';
  if (b.length !== t.length) { c.innerHTML = 'Pick the same number of tops and bottoms: every step down uses one of each.'; poly.innerHTML = ''; return; }
  var seq = [], a = 1, d2 = m + 1;
  for (var i = 0; i < k; i++) { while (a < b[i]) seq.push(a++); while (d2 <= t[i]) seq.push(d2++); }
  while (a <= m) seq.push(a++); while (d2 <= m + n) seq.push(d2++);
  seq.forEach(function (v, i) {
   var cls = 'num ' + (v > m ? 'd2' : 'd1') + (T[v] ? ' top' : '') + (B[v] ? ' bot' : '');
   out.appendChild(h('span', { 'class': cls }, String(v)));
   if (i < seq.length - 1) { var down = seq[i] > seq[i + 1]; out.appendChild(h('span', { 'class': 'gap' + (down ? ' down' : ''), 'aria-hidden': 'true' }, down ? '↘' : '')); }
  });
  c.innerHTML = 'This is the <b>only</b> shuffle with exactly these tops and bottoms. With $k=' + k + '$ there are $\\binom{3}{' + k + '}\\binom{4}{' + k + '}=' + binom(3, k) + '\\times' + binom(4, k) + '=' + binom(3, k) * binom(4, k) + '$ shuffles with ' + k + (k === 1 ? ' descent.' : ' descents.') + (k === 0 ? ' It is the identity, the one order Brändén’s extra rule removes.' : '');
  var terms = [0, 1, 2, 3].map(function (j) { var v = binom(3, j) * binom(4, j), str = j === 0 ? '' + v : v + (j === 1 ? 't' : 't^' + j); return j === k ? '\\boxed{' + str + '}' : str; });
  poly.innerHTML = '$W(\\mathbf{3}\\sqcup\\mathbf{4},t)=' + terms.join('+') + '$';
  math(c); math(poly);
 }
 draw();
};

/* lower a wiggly graph and watch two zeros leave the line */
VIZ.lower = function (el) {
 var base = [3.2, 5.6, 2.8, 0.4]; /* 0.4(t+1)(t+2)(t+4) */
 var w = 300, hh = 190, xr = [-5, 0.6], yr = [-2.4, 2.4];
 var wrap = h('div', { 'class': 'two' }); el.appendChild(wrap);
 var g1 = h('div'), g2 = h('div'); wrap.appendChild(g1); wrap.appendChild(g2);
 var svg = svgBox(g1, w, hh, 'Graph of a cubic lowered by c'), F = frame(svg, w, hh, xr, yr, 22);
 line(svg, F.X(xr[0]), F.Y(0), F.X(xr[1]), F.Y(0), 'axis');
 text(svg, F.X(xr[1]) - 2, F.Y(0) - 6, 't', 'lab', 'end');
 var curve = s('path', { 'class': 'curve' }, svg), dots = s('g', {}, svg);
 var svg2 = svgBox(g2, 160, hh, 'The three zeros in the complex plane'), G = frame(svg2, 160, hh, [-5, 0.5], [-1.6, 1.6], 18);
 line(svg2, G.X(-5), G.Y(0), G.X(0.5), G.Y(0), 'axis'); line(svg2, G.X(0), G.Y(-1.6), G.X(0), G.Y(1.6), 'axis faint');
 text(svg2, 80, 14, 'complex plane', 'lab'); text(svg2, G.X(0.4), G.Y(0) - 5, 'real', 'lab small', 'end'); text(svg2, G.X(0) - 4, G.Y(1.24), 'imaginary', 'lab small', 'end');
 var cdots = s('g', {}, svg2);
 var ctl = h('label', { 'class': 'slider' }, '<span>Lower by <b id="cv">0.00</b></span>');
 var rng = h('input', { type: 'range', min: '0', max: '1.6', step: '0.01', value: '0', 'aria-label': 'How far to lower the graph' });
 ctl.appendChild(rng); el.appendChild(ctl);
 var c = cap(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = playButton('Lower it by 1'); bar.appendChild(play);
 function draw(cv) {
  var co = base.slice(); co[0] -= cv;
  curve.setAttribute('d', pathOf(function (x) { return pval(co, x); }, F, xr, yr, 240));
  var z = roots(co); dots.innerHTML = ''; cdots.innerHTML = '';
  var real = 0, cx = null;
  z.forEach(function (r) {
   var isR = Math.abs(r[1]) < 1e-6;
   if (isR) { real++; s('circle', { cx: F.X(r[0]), cy: F.Y(0), r: 5, 'class': 'zero' }, dots); }
   else cx = r;
   s('circle', { cx: G.X(r[0]), cy: G.Y(Math.max(-1.5, Math.min(1.5, r[1]))), r: 5, 'class': isR ? 'zero' : 'zero cx' }, cdots);
  });
  $('#cv', el).textContent = cv.toFixed(2);
  c.innerHTML = real === 3 ? 'Three real zeros: the graph crosses the line three times.' :
   'Only one real zero. The hump sank below the line, and two zeros left as a complex pair, about $' + fmt(cx[0], 2) + '\\pm' + Math.abs(cx[1]).toFixed(2) + 'i$.';
  math(c);
 }
 rng.oninput = function () { token(); draw(+rng.value); };
 play.onclick = async function () {
  var t = token();
  for (var i = 0; i <= 50; i++) { if (!alive(t, el)) return; var v = i / 50; rng.value = v; draw(v); await sleep(40); }
 };
 draw(0);
};

/* the Bessel-type function F on the negative numbers */
VIZ.bessel = function (el) {
 var w = 340, hh = 200, xr = [-40, 0], yr = [-1.25, 1.25];
 var svg = svgBox(el, w, hh, 'Graph of F(t) for t from minus 40 to 0'), F = frame(svg, w, hh, xr, yr, 24);
 [-1, 1].forEach(function (y) { line(svg, F.X(xr[0]), F.Y(y), F.X(xr[1]), F.Y(y), 'band'); text(svg, F.X(xr[0]) - 4, F.Y(y) + 4, String(y).replace('-', '−'), 'lab small', 'end'); });
 line(svg, F.X(xr[0]), F.Y(0), F.X(xr[1]), F.Y(0), 'axis');
 [-40, -30, -20, -10, 0].forEach(function (x) { text(svg, F.X(x), F.Y(-1.25) + 14, String(x).replace('-', '−'), 'lab small'); });
 var curve = s('path', { 'class': 'curve', d: pathOf(Fval, F, xr, yr, 400) }, svg);
 var zs = s('g', { 'class': 'zs' }, svg);
 [-1.4458, -7.6178, -18.7217, -34.7601].forEach(function (z) { s('circle', { cx: F.X(z), cy: F.Y(0), r: 4.5, 'class': 'zero' }, zs); });
 text(svg, F.X(-12.3), F.Y(0.30) - 8, 'hump 0.30', 'lab small');
 cap(el, 'This is $F(t)$ for negative $t$, a stretched copy of $J_0$. It crosses zero again and again (dots), and after $t=0$ it never gets back to $1$ or down to $-1$ (dashed lines).');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = playButton(); bar.appendChild(play);
 play.onclick = async function () {
  var t = token(), L = curve.getTotalLength ? curve.getTotalLength() : 1000;
  zs.style.opacity = 0; curve.style.transition = 'none'; curve.style.strokeDasharray = L; curve.style.strokeDashoffset = L;
  curve.getBoundingClientRect();
  curve.style.transition = reduce ? 'none' : 'stroke-dashoffset 2.4s ease'; curve.style.strokeDashoffset = 0;
  await sleep(2400); if (!alive(t, el)) return; zs.style.opacity = 1;
 };
};

/* zoomed two-chain polynomials settle onto F, then get lowered by 1 */
VIZ.limit = function (el) {
 var w = 340, hh = 210, xr = [-40, 0], yr = [-1.6, 1.6], k = 11, lowered = false;
 var svg = svgBox(el, w, hh, 'Zoomed W-polynomials and their limit F'), F = frame(svg, w, hh, xr, yr, 24);
 [-1, 1].forEach(function (y) { line(svg, F.X(xr[0]), F.Y(y), F.X(xr[1]), F.Y(y), 'band'); text(svg, F.X(xr[0]) - 4, F.Y(y) + 4, String(y).replace('-', '−'), 'lab small', 'end'); });
 line(svg, F.X(xr[0]), F.Y(0), F.X(xr[1]), F.Y(0), 'axis');
 s('path', { 'class': 'curve ghost', d: pathOf(Fval, F, xr, yr, 300) }, svg);
 var cur = s('path', { 'class': 'curve' }, svg), dots = s('g', {}, svg);
 var lg = h('p', { 'class': 'legend' }, '<span class="sw ghost"></span>limit $F$ <span class="sw main"></span><span id="lname"></span>'); el.appendChild(lg);
 var ctl = h('label', { 'class': 'slider' }, '<span>Chain length $m=n=$ <b id="kv"></b></span>');
 var rng = h('input', { type: 'range', min: '2', max: '30', step: '1', value: String(k), 'aria-label': 'Chain length' });
 ctl.appendChild(rng); el.appendChild(ctl);
 var c = cap(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = playButton(); bar.appendChild(play);
 var tog = h('button', { type: 'button', 'class': 'btn', 'aria-pressed': 'false' }, 'Subtract 1'); bar.appendChild(tog);
 function g(x) { var sum = 0, kk = k * k; for (var j = k; j >= 0; j--) sum = sum * (x / kk) + binom(k, j) * binom(k, j); return sum - (lowered ? 1 : 0); }
 function draw() {
  cur.setAttribute('d', pathOf(g, F, xr, yr, 500));
  cur.setAttribute('class', 'curve' + (lowered ? ' low' : ''));
  var z = signZeros(g, [xr[0], -0.05], 800); dots.innerHTML = '';
  z.forEach(function (x) { s('circle', { cx: F.X(x), cy: F.Y(0), r: 4.5, 'class': 'zero' + (lowered ? ' cx' : '') }, dots); });
  $('#kv', el).textContent = k;
  $('#lname', el).innerHTML = lowered ? tex('f_{' + k + ',' + k + '}') + ' (lowered by 1)' : tex('f_{' + k + ',' + k + '}+1') + ' (two chains, zoomed)';
  c.innerHTML = lowered ? 'After subtracting $1$ the curve crosses zero <b>' + z.length + '</b> time' + (z.length === 1 ? '' : 's') + ' in this window. ' + (z.length === 0 ? 'The humps cannot reach the line any more, so those zeros are no longer real.' : 'For short chains the curve is still far from $F$, so some humps stay tall.') :
   'In this window the zoomed polynomial crosses zero <b>' + z.length + '</b> times. ' + (k >= 11 ? 'It hugs $F$ closely, and its humps stay between $-1$ and $1$.' : 'Make the chains longer and it settles onto $F$.');
  math(c); math(lg);
 }
 rng.oninput = function () { token(); k = +rng.value; draw(); };
 tog.onclick = function () { token(); lowered = !lowered; tog.setAttribute('aria-pressed', lowered ? 'true' : 'false'); draw(); };
 play.onclick = async function () {
  var t = token(); lowered = false; tog.setAttribute('aria-pressed', 'false');
  for (k = 2; k <= 30; k++) { if (!alive(t, el)) return; rng.value = k; draw(); await sleep(k < 12 ? 380 : 140); }
  await sleep(700); if (!alive(t, el)) return;
  lowered = true; tog.setAttribute('aria-pressed', 'true'); draw();
 };
 draw();
};

/* zeros of W(P_{k,k},t), zoomed by k², as k grows */
VIZ.motion = function (el) {
 var data = P.motion || [], w = 340, hh = 200, xr = [-45, 1], yr = [-5, 5], idx = 9;
 var svg = svgBox(el, w, hh, 'Zeros of the W-polynomial in the complex plane'), F = frame(svg, w, hh, xr, yr, 22);
 line(svg, F.X(xr[0]), F.Y(0), F.X(xr[1]), F.Y(0), 'axis'); line(svg, F.X(0), F.Y(yr[0]), F.X(0), F.Y(yr[1]), 'axis faint');
 [-40, -30, -20, -10].forEach(function (x) { text(svg, F.X(x), F.Y(0) + 16, String(x).replace('-', '−'), 'lab small'); });
 [-1.4458, -7.6178, -18.7217, -34.7601].forEach(function (z) { line(svg, F.X(z), F.Y(0) - 7, F.X(z), F.Y(0) + 7, 'tick'); });
 text(svg, F.X(-44), F.Y(4.2), 'imaginary', 'lab small', 'start');
 var dots = s('g', {}, svg);
 var ctl = h('label', { 'class': 'slider' }, '<span>Chain length $m=n=$ <b id="mk"></b></span>');
 var rng = h('input', { type: 'range', min: '0', max: String(data.length - 1), step: '1', value: String(idx), 'aria-label': 'Chain length' });
 ctl.appendChild(rng); el.appendChild(ctl);
 var c = cap(el, '');
 var bar = h('div', { 'class': 'vbar' }); el.appendChild(bar);
 var play = playButton(); bar.appendChild(play);
 function draw() {
  var d = data[idx]; if (!d) return;
  dots.innerHTML = '';
  var off = 0, cx = [];
  d.P.forEach(function (z) {
   if (z[0] < xr[0]) { off++; return; }
   var isR = Math.abs(z[1]) < 1e-6; if (!isR) cx.push(z);
   s('circle', { cx: F.X(z[0]), cy: F.Y(z[1]), r: 5, 'class': isR ? 'zero' : 'zero cx' }, dots);
  });
  $('#mk', el).textContent = d.k;
  var top = cx.filter(function (z) { return z[1] > 0; })[0];
  c.innerHTML = (top ? '<b>Two zeros have left the real line</b>, at about $' + fmt(top[0], 2) + '\\pm' + top[1].toFixed(2) + 'i$ in the zoomed picture, which is $' + fmt(top[0] / (d.k * d.k), 5) + '\\pm' + (top[1] / (d.k * d.k)).toFixed(5) + 'i$ before zooming.' : 'All zeros are real.') +
   ' ' + (off ? off + ' more zeros lie further left, all real.' : '') + ' Grey ticks mark the zeros of $F$.';
  math(c);
 }
 rng.oninput = function () { token(); idx = +rng.value; draw(); };
 play.onclick = async function () {
  var t = token();
  for (idx = 0; idx < data.length; idx++) { if (!alive(t, el)) return; rng.value = idx; draw(); await sleep(idx === 9 ? 1400 : 600); }
  idx = data.length - 1;
 };
 math(ctl);
 draw();
};

/* where the conjecture fails, for chain lengths up to 30 */
VIZ.grid = function (el) {
 var g = P.grid || [], n = g.length;
 cap(el, 'Each square is one poset $P_{m,n}$. Orange squares have non-real zeros. Tap a square.');
 var box = h('div', { 'class': 'grid', role: 'grid', 'aria-label': 'Number of non-real zeros for m and n from 1 to ' + n });
 box.style.gridTemplateColumns = 'repeat(' + n + ',minmax(0,1fr))';
 el.appendChild(box);
 var c = cap(el, '');
 function show(m, k) {
  var v = g[m - 1][k - 1];
  c.innerHTML = '$P_{' + m + ',' + k + '}$: degree ' + Math.min(m, k) + ', ' + (v ? '<b>' + v + ' non-real zeros</b>.' : 'all zeros real.');
  math(c);
 }
 for (var i = 1; i <= n; i++) for (var j = 1; j <= n; j++) (function (i, j) {
  var v = g[i - 1][j - 1], b = h('button', { type: 'button', 'class': 'cell v' + Math.min(v, 4) + (i === 11 && j === 11 ? ' mark' : ''), 'aria-label': 'm ' + i + ', n ' + j + ': ' + v + ' non-real zeros' });
  b.onmouseenter = b.onfocus = b.onclick = function () { show(i, j); };
  box.appendChild(b);
 })(i, j);
 cap(el, 'Rows are $m$, columns are $n$, both from 1 to ' + n + '. The outlined square is $P_{11,11}$. $P_{36,6}$ sits just off the right edge: with a chain of 6, length 36 is the first that fails. Computed for this page.');
 show(11, 11);
};

/* ---------- pictures supplied by the paper's own files ----------
   A paper can add pictures with window.READER_VIZ = [function (VIZ, H) { VIZ.name = function (el) {...}; }].
   H holds the drawing helpers above, so each paper's pictures look the same. */
var H = { h: h, s: s, esc: esc, math: math, tex: tex, svgBox: svgBox, line: line, text: text, label: label, playButton: playButton,
 sleep: sleep, token: token, alive: alive, cap: cap, frame: frame, pathOf: pathOf, fmt: fmt, binom: binom,
 reduce: reduce, P: P, VIZ: VIZ, select: function (id) { if (byId[id]) select(byId[id], true); }, show: function (el) { select(el, true); } };
(window.READER_VIZ || []).forEach(function (fn) { try { fn(VIZ, H); } catch (e) { if (window.console) console.error(e); } });

/* ---------- pictures beside the text ---------- */
if(window.inlinePictures) try { window.inlinePictures(H, X, regions, VIZ); } catch (e) { console.error(e); }

/* ---------- start ---------- */
window.visualGuide?.init(H, function (id, name) {
 const target = byId[id] || byId[P.visualAliases?.[id]] ||
   regions.find(r=>X[idOf(r)]?.viz===name) || byId.front;
 if (!target) return;
 const key=idOf(target), saved=X[key];
 try { X[key]=X[id]; select(target,false); }
 finally { X[key]=saved; }
}, function () {
 const target=preview||current;
 if(target){target.focus({preventScroll:true});target.scrollIntoView({block:'start',behavior:reduce?'auto':'smooth'})}
});
progress();
var start = location.hash.slice(1);
if (start && byId[start]) select(byId[start], true); else intro();
window.addEventListener('hashchange', function () { var id = location.hash.slice(1); if (byId[id] && byId[id] !== current) select(byId[id], true); });
})();

/* Measure once per batch of newly typeset expressions. A table is fitted
   as a unit so column baselines and equation numbers stay aligned. */
(function(){
 'use strict';
 // Narrow editions of wide numerical tables. Move the actual cells, including
 // their interactive targets. Repeat only a stub column when one is needed.
 const paper=document.getElementById('paper');
 const formats={
  'other-02':{8:[4,1],7:[3,1],9:[4,1]},
  'other-05':{8:[4,0]},
  'other-10':{15:[7,1]},
  'other-17':{8:[3,1]},
  'other-19':{9:[4,1]}
 };
 const config=formats[window.PAPER.id];
 if(config){
  const layouts=[];
  for(const table of paper.querySelectorAll('table:not(.ltx_eqn_table)')){
   const rows=Array.from(table.rows), n=rows[0]?.cells.length;
   if(!config[n]||rows.some(r=>r.cells.length!==n))continue;
   const [size,stub]=config[n];
   const step=n===12 && rows.length===26?3:size;
   const cells=rows.map(r=>Array.from(r.cells));
   let parts=[];
   layouts.push(narrow=>{
    if(narrow===!!parts.length)return;
    if(!narrow){
     rows.forEach((row,i)=>row.append(...cells[i].slice(step+stub)));
     parts.forEach(t=>t.remove());parts=[];
     return;
    }
    for(let start=step+stub;start<n;start+=step){
     const next=table.cloneNode(false);
     next.removeAttribute('id');next.style.zoom='';
     const head=next.createTHead(),body=next.createTBody();
     rows.forEach((row,i)=>{
      const tr=(row.parentElement===table.tHead?head:body).insertRow();
      if(stub){
       const label=cells[i][0].cloneNode(true);
       for(const el of [label,...label.querySelectorAll('[data-r],[id],[tabindex]')]){
        for(const attr of ['id','data-r','tabindex','data-tex'])el.removeAttribute(attr);
        el.classList.remove('r');
       }
       tr.append(label);
      }
      tr.append(...cells[i].slice(start,start+step));
     });
     (parts.at(-1)||table).after(next);parts.push(next);
    }
   });
  }
  if(layouts.length){
   const update=()=>layouts.forEach(layout=>layout(paper.clientWidth<560));
   update();
   if(window.ResizeObserver)new ResizeObserver(update).observe(paper);
   else window.addEventListener('resize',update);
  }
 }
 const selector='table,.katex-html>.base,math:not(.katex math)';
 for(const root of document.querySelectorAll('#paper,#panelIn')){
  let frame, width, full=false;
  const pending=new Set();
  function schedule(node){
   if(node===root)full=true;
   else if(node.nodeType===1)pending.add(node.closest('table')||node);
   if(!frame)frame=requestAnimationFrame(fit);
  }
  function fit(){
   frame=0;
   const boxes=new Set();
   for(const node of full?[root]:pending){
    if(!node.isConnected)continue;
    if(node.matches(selector))boxes.add(node);
    else for(const box of node.querySelectorAll(selector))boxes.add(box);
   }
   pending.clear();full=false;
   const rooms=new Map(), changes=[];
   for(const box of boxes){
    if(box.parentElement.closest('table,svg,.katex-html .base,.fw-equation,.published .wide'))continue;
    let parent=box.parentElement;
    while(parent!==root && !parent.clientWidth)parent=parent.parentElement;
    if(!rooms.has(parent)){
     const style=getComputedStyle(parent);
     rooms.set(parent,parent.clientWidth-parseFloat(style.paddingLeft)-parseFloat(style.paddingRight)-4);
    }
    const room=rooms.get(parent);
    if(room<=0)continue;
    const natural=Math.max(box.scrollWidth,box.getBoundingClientRect().width/(parseFloat(box.style.zoom)||1));
    const margin=box.matches('.ltx_eqn_table')?925:985;
    const zoom=natural>room?String(Math.floor(margin*room/natural)/1000):'';
    if(zoom!==box.style.zoom)changes.push([box,zoom]);
   }
   for(const [box,z] of changes)box.style.zoom=z;
   // Fractional font sizes and table min-content widths can round up.
   function refine(batch,remaining){
    if(!batch.length||!remaining)return;
    requestAnimationFrame(()=>{
    const corrections=[];
    for(const [box,z] of batch){
     if(!z||!root.contains(box)||Number(box.style.zoom)!==Number(z))continue;
     let p=box.parentElement;
     while(p!==root&&!p.clientWidth)p=p.parentElement;
     const room=rooms.get(p), actual=box.getBoundingClientRect().width;
     if(actual>room)corrections.push([box,z*.98*room/actual]);
    }
    for(const [box,z] of corrections)box.style.zoom=z;
    refine(corrections.map(([box])=>[box,box.style.zoom]),remaining-1);
    });
   }
   refine(changes,4);
  }
  new MutationObserver(list=>{
   for(const change of list)for(const node of change.addedNodes)schedule(node);
  }).observe(root,{subtree:true,childList:true});
  if(window.ResizeObserver)new ResizeObserver(([entry])=>{
   if(entry.contentRect.width!==width){width=entry.contentRect.width;schedule(root)}
  }).observe(root);
  else window.addEventListener('resize',()=>schedule(root));
  document.fonts?.addEventListener('loadingdone',()=>schedule(root));
  schedule(root);
 }
})();
