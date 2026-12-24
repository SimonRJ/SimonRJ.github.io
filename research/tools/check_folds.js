#!/usr/bin/env node
/* Do the folding pictures show patterns that really fold flat?
   Runs the site's own drawing code, visits every pattern that it can show, and reads the drawn creases back. Around every inside corner it tests, from the drawn lines alone:
   Kawasaki: opposite angles add up to 180 degrees.
   Maekawa: three creases of one kind and one of the other.
   Miura-ori rule: the three creases around the two equal sharp angles are not all of one kind.
     (Two equal angles between larger ones need numbers of mountains and valleys that differ by one.)
   Usage: node research/tools/check_folds.js */
'use strict';
const fs = require('fs'), path = require('path'), vm = require('vm'), root = path.resolve(__dirname, '../..');
class El {
  constructor(tag) { this.tag = tag; this.a = {}; this.kids = []; this.on = {}; this.style = {}; this.textContent = ''; const el = this; this.classList = {add(){}, remove(){}, toggle(){}, contains(){ return false; }}; }
  get children() { return this.kids; } get firstChild() { return this.kids[0]; }
  setAttribute(k, v) { this.a[k] = String(v); } getAttribute(k) { return this.a[k] ?? null; } removeAttribute(k) { delete this.a[k]; }
  append(...c) { for (const x of c) if (x instanceof El) this.kids.push(x); } appendChild(c) { this.append(c); return c; }
  removeChild(c) { this.kids.splice(this.kids.indexOf(c), 1); } replaceChildren(...c) { this.kids = []; this.append(...c); }
  addEventListener(t, f) { this.on[t] = f; } contains() { return false; } focus() {}
  querySelector() { return new El('stub'); } querySelectorAll() { return []; }
  all(tag) { return this.kids.flatMap(k => [...(k.tag === tag ? [k] : []), ...k.all(tag)]); }
  click() { (this.onclick || this.on.click)({}); }
}
const near = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]) < .2;
function corners(lines) {
  const ends = [], at = [];
  for (const l of lines) for (const [p, q] of [[l.p, l.q], [l.q, l.p]]) {
    let v = at.find(v => near(v.p, p)); if (!v) at.push(v = {p, out: []});
    v.out.push({angle: Math.atan2(q[1] - p[1], q[0] - p[0]) * 180 / Math.PI, m: l.mountain});
  }
  return at.filter(v => v.out.length === 4);
}
function bad(v) {
  const o = v.out.sort((a, b) => a.angle - b.angle), gap = o.map((e, i) => (o[(i + 1) % 4].angle - e.angle + 360) % 360);
  if (Math.abs(gap[0] + gap[2] - 180) > .5) return 'Kawasaki';
  if (Math.abs(o.reduce((s, e) => s + (e.m ? 1 : -1), 0)) !== 2) return 'Maekawa';
  const i = gap.findIndex((g, k) => g < 89.5 && gap[(k + 1) % 4] < 89.5);
  if (i < 0) return 'no pair of sharp angles';
  return o[i].m === o[(i + 1) % 4].m && o[i].m === o[(i + 2) % 4].m ? 'Miura-ori rule' : '';
}
// tiles() gives the tiles that can be tapped, lines() the creases as drawn
function explore(name, tiles, lines, inside, want) {
  const key = () => lines().map(l => +l.mountain).join(''), seen = new Set(), wrong = {};
  let tested = 0;
  (function go() {
    seen.add(key());
    const c = corners(lines()); if (c.length !== inside) throw Error(name + ': ' + c.length + ' corners drawn');
    for (const v of c) { tested++; const b = bad(v); if (b) wrong[b] = (wrong[b] || 0) + 1; }
    for (let i = 0; i < tiles().length; i++) {
      const before = key(); tiles()[i].click(); if (key() === before) continue;
      if (!seen.has(key())) go();
      tiles()[i].click(); if (key() !== before) throw Error(name + ': a second flip did not undo the first');
    }
  })();
  const ok = !Object.keys(wrong).length && seen.size === want;
  console.log((ok ? 'ok   ' : 'WRONG ') + name + ': ' + seen.size + ' patterns, ' + tested + ' corners' + (Object.keys(wrong).length ? ', broken rules ' + JSON.stringify(wrong) : ', every one folds flat'));
  return ok;
}
const line = mountain => l => ({p: [+l.a.x1, +l.a.y1], q: [+l.a.x2, +l.a.y2], mountain: mountain(l)});
const read = f => fs.readFileSync(path.join(root, f), 'utf8');
let good = true;

{ // the Other-01 reader: orange is a mountain, blue a valley
  const window = {}, VIZ = {}, make = (tag, attrs, parent) => { const e = new El(tag); for (const k in attrs || {}) e.setAttribute(k, attrs[k]); parent?.append?.(e); return e; };
  vm.runInNewContext(read('assets/papers/miura-viz.js'), {window});
  const H = {h: (t, a) => make(t, a), s: make, svgBox: el => make('svg', {}, el), math() {}, token() {}};
  window.READER_VIZ.forEach(f => f(VIZ, H));
  const box = new El('div'); VIZ.miura(box); const svg = box.all('svg')[0];
  good = explore('Other-01 reader, 3 x 4', () => svg.all('polygon').slice(0, 12), () => svg.all('line').map(line(l => l.a.stroke === '#ea580c')), 6, 374) && good;
}
{ // the film on the overview page: solid is a mountain, dashed a valley. Every moment of it is tested.
  const window = {}, page = vm.createContext({window}); vm.runInContext(read('assets/films/kit.js'), page); page.films = window.films; vm.runInContext(read('assets/films/other-01.js'), page);
  const FILMS = Object.values(window.films.FILMS), wrong = {}, patterns = new Set(); let tested = 0, frames = 0;
  for (const [seconds, , , paint] of FILMS.find(f => f.id === 'other-01').scenes) for (let s = 0; s <= seconds; s += .05) {
    const drawn = [], off = () => {};
    paint({text: off, box: off, disc: off, area: off, fade(a, f) { if (a > 0) f(); }, line(q, colour, width, dash) { if (q.length === 2 && ['#a9691a', '#0a645a'].includes(colour)) drawn.push({p: q[0], q: q[1], mountain: !dash}); }}, s);
    if (!drawn.length || drawn.length % 12) continue;            // creases that are just being swapped have no width
    frames++; const c = corners(drawn); if (c.length !== drawn.length / 3) throw Error('film: ' + c.length + ' corners for ' + drawn.length + ' creases');
    for (const v of c) { tested++; const b = bad(v); if (b) wrong[b] = (wrong[b] || 0) + 1; }
    patterns.add(drawn.slice(0, 12).map(l => +l.mountain).join(''));
  }
  const ok = !Object.keys(wrong).length && patterns.size === 10 && frames > 500; good = ok && good;
  console.log((ok ? 'ok   ' : 'WRONG ') + 'Overview page film: ' + frames + ' moments, ' + patterns.size + ' patterns, ' + tested + ' corners' + (ok ? ', every one folds flat' : ' ' + JSON.stringify(wrong)));
}
process.exit(good ? 0 : 1);
