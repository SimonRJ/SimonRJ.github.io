// Things to play with on the overview page: Young's lattice and one activity from each of four solutions.
// The visitor moves between them with the arrows or dots. Nothing changes by itself while the page is open.
// A different one comes first each day. research/tools/check_play.py checks the mathematics used here.
(() => {
'use strict';
const mod = (a, p) => (a % p + p) % p;
const minus = v => String(v).replace('-', '−');

/* ---------- mathematics, without any drawing ---------- */
function partitions(n, m = n) {
  if (!n) return [[]];
  const all = [];
  for (let k = Math.min(n, m); k; k--) for (const rest of partitions(n - k, k)) all.push([k, ...rest]);
  return all;
}
// Murnaghan–Nakayama rule: slide one bead k places down and look at how many beads it passes.
function character(shape, mu) {
  if (!mu.length) return 1;
  const [k, ...rest] = mu, L = shape.length, beads = shape.map((v, i) => v + L - 1 - i);
  let total = 0;
  for (const x of beads) {
    if (x < k || beads.includes(x - k)) continue;
    const passed = beads.filter(y => y > x - k && y < x).length;
    const next = beads.map(y => y === x ? x - k : y).sort((a, b) => b - a).map((v, i) => v - (L - 1 - i)).filter(v => v);
    total += (passed % 2 ? -1 : 1) * character(next, rest);
  }
  return total;
}
const around = (h, i, j) => [[i - 1, j], [i + 1, j], [i, j - 1], [i, j + 1]].filter(([a, b]) => h[a]?.[b] !== undefined);
// A tile can flip when its number is above all its neighbours (−2) or below them all (+2).
function flipStep(h, i, j) {
  const d = new Set(around(h, i, j).map(([a, b]) => h[a][b] - h[i][j]));
  return d.size === 1 ? 2 * [...d][0] : 0;
}
const goalHeight = (i, j) => i + j;
// Gupta's distance formula: half the differences to the goal, measured from the best single number.
function flipsLeft(h) {
  const gap = h.flatMap((row, i) => row.map((v, j) => (goalHeight(i, j) - v) / 2));
  const base = gap[0], q = gap.map(v => v - base).sort((a, b) => a - b), mid = q[q.length >> 1];
  return q.reduce((s, v) => s + Math.abs(v - mid), 0);
}
// Card k takes one dot from each of three rows. Its dots are the digits of k in base 3.
const dots = k => [Math.floor(k / 9), Math.floor(k / 3) % 3, k % 3];
const sunflower = (a, b, c) => [0, 1, 2].every(r => new Set([a, b, c].map(k => dots(k)[r])).size !== 2);
const clocks = {5: {n: 9, start: 4, fewest: 12}, 7: {n: 12, start: 2, fewest: 24}};

/* ---------- small helpers ---------- */
const NS = 'http://www.w3.org/2000/svg';
function node(tag, attrs = {}, parent, text) {
  const el = document.createElement(tag);
  for (const k in attrs) el.setAttribute(k, attrs[k]);
  if (text !== undefined) el.textContent = text;
  parent?.append(el);
  return el;
}
function draw(tag, attrs, parent, text) {
  const el = document.createElementNS(NS, tag);
  for (const k in attrs) el.setAttribute(k, attrs[k]);
  if (text !== undefined) el.textContent = text;
  parent.append(el);
  return el;
}
function tappable(el, label, action) {
  el.setAttribute('role', 'button'); el.setAttribute('tabindex', '0'); el.setAttribute('aria-label', label);
  el.classList.add('tap');
  el.addEventListener('click', action);
  el.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); action(e); } });
}
// Pictures are drawn afresh after each move, so keep the keyboard on the same square.
function redraw(svg, paint) {
  const at = svg.contains(document.activeElement) ? document.activeElement.getAttribute('data-key') : null;
  svg.replaceChildren(); paint();
  if (at !== null) (svg.querySelector('[data-key="' + at + '"][tabindex]') || svg.querySelector('[tabindex]'))?.focus({preventScroll: true});
}
function stage(panel, label) {
  const box = node('div', {class: 'graph'}, panel);
  return draw('svg', {viewBox: '0 0 580 400', role: 'group', 'aria-label': label}, box);
}
function foot(panel, tip) {
  node('p', {class: 'play-tip'}, panel, tip);
  const say = node('p', {class: 'play-say', 'aria-live': 'polite'}, panel);
  const row = node('div', {class: 'play-row'}, panel);
  return {
    say(text, won) { say.textContent = text; say.classList.toggle('won', !!won); },
    button(text, action, label) { const b = node('button', {type: 'button'}, row, text); if (label) b.setAttribute('aria-label', label); b.onclick = action; return b; },
    choose(name, options, value, action) {
      const group = node('div', {class: 'play-pick', role: 'group', 'aria-label': name}, row);
      for (const [v, text] of options) {
        const b = node('button', {type: 'button', 'aria-pressed': String(v === value)}, group, text);
        b.onclick = () => { for (const c of group.children) c.setAttribute('aria-pressed', String(c === b)); action(v); };
      }
    },
    source(href, text) { node('a', {href}, row, text + ' →'); }
  };
}

/* ---------- Young's lattice (drawn by lattice.js) ---------- */
function lattice(panel) {
  const fig = window.youngLattice(), caption = fig.querySelector('figcaption');
  panel.append(fig.querySelector('.graph'));
  node('p', {class: 'play-tip'}, panel, 'Tap a shape. The gold lines show one way to build it from a single square, adding a square each time.');
  const say = node('p', {class: 'play-say'}, panel), row = node('div', {class: 'play-row'}, panel);
  say.append('You chose ', caption.querySelector('.lambda'));
  row.append(caption.querySelector('.diagram-buttons'));
}

/* ---------- OPAC-001: slide squares round a corner to visit every hour ---------- */
function rankClock(panel) {
  const svg = stage(panel, 'Squares along a row and down a column, with a clock between them');
  const ui = foot(panel, 'Drag squares round the corner. Score = squares in the top row − number of rows. Reach hours 1, 2, 3 … in order, then get back to your first shape.');
  let p = 5, a, got, moved, stops, done, held = false;
  const hour = () => mod(2 * a + 1 - clocks[p].n, p);
  function reset() { a = clocks[p].start; got = 0; moved = 0; stops = [a]; done = false; paint(); tell(); }
  function tell(landed) {
    const {n, fewest, start} = clocks[p], row = a + 1, rows = n - a, score = 'Score ' + row + ' − ' + rows + ' = ' + minus(row - rows) + ', so hour ' + hour() + '. ';
    if (done) return ui.say('Home again after ' + moved + ' moves of one square! ' + (moved === fewest ? 'That is the fewest possible.' : 'It can be done in ' + fewest + '.'), true);
    if (got === p - 1) return ui.say(score + (hour() === 0 && a !== start ? 'Right hour, but not the shape you began with.' : 'Now go back to the first shape, ' + (start + 1) + ' across.'));
    ui.say(score + (landed ? 'Got it! ' : '') + 'Next: hour ' + (got + 1) + '. Squares moved: ' + moved + '.');
  }
  // One square at a time, so the nearest right shape is never skipped. Returns true on reaching a wanted hour.
  function step(d) {
    if (done || a + d < 0 || a + d >= clocks[p].n) return false;
    a += d; moved++;
    if (got < p - 1 ? hour() === got + 1 : a === clocks[p].start) { got++; stops.push(a); done = got === p; return true; }
    return false;
  }
  function go(target) {
    let landed = false;
    while (a !== target && !landed && !done) landed = step(Math.sign(target - a));
    paint(); tell(landed); return landed;
  }
  function paint() {
    const {n} = clocks[p], z = 360 / n, x0 = 20, y0 = 20, cx = 340, cy = 232, R = 116;
    svg.replaceChildren();
    const cell = (i, j, kind) => draw('rect', {x: x0 + j * z + 1.5, y: y0 + i * z + 1.5, width: z - 3, height: z - 3, rx: 3, class: kind}, svg);
    for (let k = a + 1; k < n; k++) cell(0, k, 'ghost');
    for (let k = n - a; k < n; k++) cell(k, 0, 'ghost');
    cell(0, 0, 'deep');
    for (let k = 1; k <= a; k++) cell(0, k, k === a ? 'gold' : 'mint');
    for (let k = 1; k < n - a; k++) cell(k, 0, k === n - a - 1 ? 'gold' : 'mint');
    draw('circle', {cx, cy, r: R, class: 'dial'}, svg);
    const at = (h, r) => [cx + r * Math.sin(2 * Math.PI * h / p), cy - r * Math.cos(2 * Math.PI * h / p)];
    const [hx, hy] = at(hour(), R - 34);
    draw('line', {x1: cx, y1: cy, x2: hx, y2: hy, class: 'hand'}, svg); draw('circle', {cx, cy, r: 7, class: 'deep'}, svg);
    for (let h = 0; h < p; h++) {
      const [x, y] = at(h, R), visited = done || h <= got && h < p, want = !done && h === (got + 1) % p;
      draw('circle', {cx: x, cy: y, r: 25, class: visited && !want ? 'deep' : want ? 'want' : 'plain'}, svg);
      draw('text', {x, y: y + 8, class: visited && !want ? 'light' : ''}, svg, h);
    }
  }
  function target(e) {
    const b = svg.getBoundingClientRect(), x = (e.clientX - b.left) * 580 / b.width - 20, y = (e.clientY - b.top) * 400 / b.height - 20, {n} = clocks[p], z = 360 / n;
    const reach = Math.max(z, 44) + 12;
    if (!held && !(y < reach && y > -20 || x < reach && x > -20)) return null;
    const k = Math.min(n - 1, Math.max(0, Math.floor((x > y ? x : y) / z)));
    return x > y ? k : n - 1 - k;
  }
  svg.addEventListener('pointerdown', e => {
    const t = target(e); if (t === null || done) return;
    held = true; try { svg.setPointerCapture(e.pointerId); } catch {}
    if (go(t)) held = false;
  });
  svg.addEventListener('pointermove', e => { if (held) { if (go(target(e))) held = false; } else svg.style.cursor = target(e) === null ? '' : 'grab'; });
  for (const type of ['pointerup', 'pointercancel']) svg.addEventListener(type, () => { held = false; });
  // Keep a phone from scrolling the page while squares are being dragged.
  for (const type of ['touchstart', 'touchmove']) svg.addEventListener(type, e => { if (held || type === 'touchstart' && target(e.touches[0]) !== null) e.preventDefault(); }, {passive: false});
  ui.button('↓', () => go(Math.max(0, a - 1)), 'Move one square down into the column');
  ui.button('→', () => go(Math.min(clocks[p].n - 1, a + 1)), 'Move one square up into the row');
  ui.choose('Clock', [[5, '5 hours'], [7, '7 hours']], p, v => { p = v; reset(); });
  ui.button('Restart', reset);
  ui.source('/problems/opac-001.html', 'OPAC-001 solution');
  reset();
}

/* ---------- OPAC-038: hunt for minus signs in the character table ---------- */
function minusSigns(panel) {
  const svg = stage(panel, 'A shape made of squares, and the numbers in its row of the character table');
  const ui = foot(panel, 'Tap a gold square, then a dashed spot, to move it. Every shape gives a row of numbers. Can another shape match the minus signs of a single column?');
  let n = 7, shape, lifted, table;
  const count = s => table.filter(m => character(s, m) < 0).length;
  const name = s => s.join(' + ');
  function reset() { shape = {4: [2, 2], 5: [3, 2], 7: [4, 3]}[n]; lifted = false; table = partitions(n); show(); }
  function show() { redraw(svg, paint); tell(); }
  function tell() {
    if (lifted) return ui.say('Now pick a dashed spot for the square.');
    const best = count(Array(n).fill(1)), c = count(shape), of = c + ' minus signs out of ' + table.length;
    if (shape.length === n) ui.say('The single column: ' + of + '. Now match it with a different shape.');
    else if (c === best) ui.say(name(shape) + ' ties with the single column: ' + of + '! For ' + n + ' squares no shape has more.', true);
    else ui.say(name(shape) + ': ' + of + '. The single column has ' + best + '.');
  }
  function paint() {
    const z = Math.min(44, 280 / n), x0 = 18, y0 = 14;
    const cell = (i, j, kind) => draw('rect', {x: x0 + j * z + 1.5, y: y0 + i * z + 1.5, width: z - 3, height: z - 3, rx: 3, class: kind, 'data-key': i + '-' + j}, svg);
    shape.forEach((v, i) => { for (let j = 0; j < v; j++) {
      const corner = !lifted && j === v - 1 && (shape[i + 1] || 0) < v, el = cell(i, j, corner ? 'gold' : 'mint');
      if (corner) tappable(el, 'Pick up the last square of row ' + (i + 1), () => { shape = shape.map((w, r) => r === i ? w - 1 : w).filter(w => w); lifted = true; show(); });
    } });
    if (lifted) for (let i = 0; i <= shape.length; i++) if (!i || (shape[i] || 0) < shape[i - 1])
      tappable(cell(i, shape[i] || 0, 'spot'), 'Put it at the end of row ' + (i + 1), () => { shape = [...shape]; shape[i] = (shape[i] || 0) + 1; lifted = false; show(); });
    const w = 64, across = 4, values = lifted ? table.map(() => null) : table.map(m => character(shape, m));
    values.forEach((v, k) => {
      const x = 312 + k % across * w, y = 14 + Math.floor(k / across) * w;
      draw('rect', {x, y, width: w - 6, height: w - 6, rx: 6, class: v === null ? 'ghost' : v < 0 ? 'neg' : v ? 'pos' : 'plain'}, svg);
      if (v !== null) draw('text', {x: x + w / 2 - 3, y: y + w / 2 + 5, class: v < 0 ? 'strong' : ''}, svg, minus(v));
    });
    const X = f => 20 + 540 * f, share = lifted ? 0 : count(shape) / table.length, column = count(Array(n).fill(1)) / table.length;
    draw('rect', {x: X(0), y: 336, width: 540, height: 18, rx: 4, class: 'plain'}, svg);
    draw('rect', {x: X(0), y: 336, width: 540 * share, height: 18, rx: 4, class: 'neg'}, svg);
    for (const [f, text, side] of [[column, 'single column', 'end'], [.56, 'giant shapes: 56%', 'start']]) {
      draw('line', {x1: X(f), x2: X(f), y1: 328, y2: 366, class: 'mark'}, svg);
      draw('text', {x: X(f) + (side === 'end' ? 4 : -4), y: 388, class: 'small', style: 'text-anchor:' + side}, svg, text);
    }
  }
  ui.choose('Squares', [[4, '4'], [5, '5'], [7, '7 squares']], n, v => { n = v; reset(); });
  ui.button('Restart', reset);
  ui.source('/problems/opac-038.html', 'OPAC-038 solution');
  reset();
}

/* ---------- Other-01: turn a Miura fold inside out, one tile at a time ---------- */
function paperFolds(panel) {
  const svg = stage(panel, 'A folded sheet of slanted tiles. Solid creases are mountains and dashed creases are valleys');
  const ui = foot(panel, 'Tap a shaded tile to flip it: its mountain folds (solid) and valley folds (dashed) swap. Turn every gold crease green to swap the whole sheet.');
  let m = 3, n = 3, h, flips, fewest;
  const first = (i, j) => -(i + j);
  function reset() { h = Array.from({length: m}, (_, i) => Array.from({length: n}, (_, j) => first(i, j))); flips = 0; fewest = flipsLeft(h); show(); tell(); }
  function show() { redraw(svg, paint); }
  function tell(stuck) {
    const left = flipsLeft(h);
    if (stuck) return ui.say('That tile is locked by its neighbours. Try a shaded one.');
    if (!left) return ui.say('Inside out in ' + flips + ' flips! ' + (flips === fewest ? 'That is the fewest possible. No two folds of this sheet are further apart.' : 'It can be done in ' + fewest + '.'), true);
    ui.say('Flips used: ' + flips + '. Fewest still needed: ' + left + '.');
  }
  function paint() {
    const S = 34, W = Math.min(150, (550 - S) / n), H = Math.min(120, 372 / m), ox = (580 - n * W - S) / 2, oy = (400 - m * H) / 2;
    const P = (i, j) => [ox + j * W + i % 2 * S, oy + i * H], pts = (...q) => q.map(v => v.map(c => c.toFixed(1)).join(',')).join(' ');
    h.forEach((row, i) => row.forEach((v, j) => {
      const d = flipStep(h, i, j), el = draw('polygon', {points: pts(P(i, j), P(i, j + 1), P(i + 1, j + 1), P(i + 1, j)), class: 'tile ' + (d ? 'can' : (i + j) % 2 ? 'dim' : 'pale'), 'data-key': i + '-' + j}, svg);
      tappable(el, 'Tile ' + (j + 1) + ' of row ' + (i + 1) + (d ? ', can flip' : ', locked'), () => { if (d) { h[i][j] += d; flips++; } show(); tell(!d); });
    }));
    // In even rows the side creases read the other way round. This gives a real mountain and valley pattern.
    const crease = (p, q, now, was) => draw('line', {x1: p[0], y1: p[1], x2: q[0], y2: q[1], class: 'crease' + (now > 0 ? '' : ' valley') + (now === was ? '' : ' done')}, svg);
    for (let i = 0; i < m; i++) for (let j = 0; j < n - 1; j++) { const s = i % 2 ? 1 : -1; crease(P(i, j + 1), P(i + 1, j + 1), s * (h[i][j + 1] - h[i][j]), -s); }
    for (let i = 0; i < m - 1; i++) for (let j = 0; j < n; j++) crease(P(i + 1, j), P(i + 1, j + 1), h[i + 1][j] - h[i][j], -1);
    const edge = [];
    for (let i = 0; i <= m; i++) edge.push(P(i, 0));
    for (let i = m; i >= 0; i--) edge.push(P(i, n));
    draw('polygon', {points: pts(...edge), class: 'rim'}, svg);
  }
  ui.choose('Sheet', [['23', '2 × 3'], ['33', '3 × 3'], ['34', '3 × 4 tiles']], '33', v => { m = +v[0]; n = +v[1]; reset(); });
  ui.button('Restart', reset);
  ui.source('/problems/other-01.html', 'Other-01 solution');
  reset();
}

/* ---------- Other-13: collect cards without making a sunflower ---------- */
function sunflowers(panel) {
  const svg = stage(panel, '27 cards. Each card is a set of three dots, one from each row of a three by three grid');
  const ui = foot(panel, 'Each card is a set of three dots. Collect as many as you can. The trap is a sunflower: three cards where every pair shares the same dots, or no dots at all.');
  let kept = new Set(), trio = [];
  const clash = k => { const c = [...kept]; for (let i = 0; i < c.length; i++) for (let j = i + 1; j < c.length; j++) if (sunflower(c[i], c[j], k)) return [c[i], c[j], k]; return null; };
  function reset() { kept = new Set(); trio = []; redraw(svg, paint); tell(); }
  function tell() {
    const n = kept.size, cards = n + (n === 1 ? ' card' : ' cards');
    if (trio.length) {
      const [a, b, c] = trio.map(dots), core = [0, 1, 2].filter(r => a[r] === b[r] && b[r] === c[r]).length;
      return ui.say('Sunflower! ' + (core ? 'Each pair of these three shares the same ' + (core === 1 ? 'dot' : core + ' dots') + ' and nothing else.' : 'These three share no dots at all, and that counts too.') + ' The last card stays out.');
    }
    if (n === 9) return ui.say('9 cards and no sunflower! That is the most anyone can collect here.', true);
    const full = n && ![...Array(27).keys()].some(k => !kept.has(k) && !clash(k));
    ui.say(cards + '. ' + (full ? 'No other card fits. Tap one of yours to put it back. ' : '') + (n === 8 ? 'Using only two dots in every row gives 8 too. Can you beat it?' : 'The most possible is 9.'));
  }
  function choose(k) {
    trio = [];
    if (!kept.delete(k)) { const bad = clash(k); if (bad) trio = bad; else kept.add(k); }
    redraw(svg, paint); tell();
  }
  function paint() {
    const w = 60, t = 124;
    for (let k = 0; k < 27; k++) {
      const [a, b, c] = dots(k), x = 8 + (a * 3 + c) * (w + 1.5) + a * 6, y = 10 + b * (t + 5), mine = kept.has(k), bad = trio.includes(k);
      const g = draw('g', {class: 'card' + (mine ? ' mine' : '') + (bad ? ' bad' : ''), 'data-key': k}, svg);
      draw('rect', {x, y, width: w - 3, height: t - 4, rx: 8}, g);
      dots(k).forEach((d, r) => { for (let j = 0; j < 3; j++) draw('circle', {cx: x + 11.5 + j * 17, cy: y + 26 + r * 34, r: j === d ? 8 : 2.5, class: j === d ? 'on' : 'off'}, g); });
      tappable(g, 'Card with dots ' + dots(k).map(d => ['left', 'middle', 'right'][d]).join(', ') + (mine ? ', collected' : ''), () => choose(k));
      g.setAttribute('aria-pressed', String(mine));
    }
  }
  ui.button('Restart', reset);
  ui.source('/problems/other-13.html', 'Other-13 solution');
  reset();
}

/* ---------- the section itself ---------- */
const LIST = [['lattice', 'Young’s lattice', lattice], ['clock', 'The rank clock', rankClock], ['signs', 'Minus-sign hunt', minusSigns], ['folds', 'Inside-out folding', paperFolds], ['sunflowers', 'Dodge the sunflower', sunflowers]];
window.playground = function () {
  const root = node('section', {class: 'play', 'aria-label': 'Things to play with'});
  const head = node('div', {class: 'play-head'}, root);
  const back = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Previous activity'}, head, '←');
  const middle = node('div', {}, head), title = node('h2', {'aria-live': 'polite'}, middle), marks = node('div', {class: 'play-dots'}, middle);
  const next = node('button', {type: 'button', class: 'play-turn', 'aria-label': 'Next activity'}, head, '→');
  const deck = node('div', {class: 'play-deck'}, root);
  const asked = LIST.findIndex(([id]) => id === new URLSearchParams(location.search).get('play')), now = new Date();
  let index = asked >= 0 ? asked : Math.floor(Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) / 864e5) % LIST.length;
  const panels = LIST.map(([id, name, make], i) => {
    const panel = node('div', {class: 'play-panel', role: 'group', 'aria-label': name}, deck);
    make(panel);
    node('button', {type: 'button', 'aria-label': name + ', ' + (i + 1) + ' of ' + LIST.length, title: name}, marks).onclick = () => turn(i);
    return panel;
  });
  function turn(i) {
    index = mod(i, LIST.length); title.textContent = LIST[index][1];
    panels.forEach((panel, k) => panel.classList.toggle('on', k === index));
    [...marks.children].forEach((b, k) => k === index ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current'));
  }
  back.onclick = () => turn(index - 1); next.onclick = () => turn(index + 1);
  turn(index);
  return root;
};
window.playground.logic = {partitions, character, flipsLeft, sunflower, clocks};
})();
