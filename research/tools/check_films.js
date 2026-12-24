// Plays the films of the overview page (assets/play.js) in Node, with a stand-in page and canvas:
// 1. every moment of every film can be drawn; 2. every film plays from start to end in the player,
// also when a browser's first frame carries a time a little before the film was started.
const fs = require('fs'), vm = require('vm'), path = require('path');
let clock = 1000, queue = [], drawn = 0;
const strict = new Proxy({}, {get: (o, k) => k in o ? o[k] : (...a) => {
  if (a.some(x => typeof x === 'number' && !Number.isFinite(x)) || k === 'arc' && a[2] < 0) throw Error(String(k) + ' ' + a);
  drawn++;
}, set: (o, k, v) => (o[k] = v, true)});
class El {
  constructor(tag) { this.tag = tag; this.kids = []; this.at = {}; this.on = {}; this.classList = {toggle() {}}; }
  get children() { return this.kids; }
  setAttribute(k, v) { this.at[k] = v; } removeAttribute(k) { delete this.at[k]; }
  append(...x) { for (const e of x) { this.kids.push(e); if (e instanceof El) e.up = this; } }
  replaceChildren() { this.kids = []; }
  addEventListener(k, f) { this.on[k] = f; } dispatchEvent(e) { for (let n = this; n; n = n.up) n.on[e.type]?.(e); }
  querySelector() { return new El('x'); } getContext() { return strict; }
  all(tag) { return this.kids.flatMap(e => e instanceof El ? [...(e.tag === tag ? [e] : []), ...e.all(tag)] : []); }
}
const window = {matchMedia: () => ({matches: false}), youngLattice: () => new El('figure')};
vm.runInNewContext(fs.readFileSync(path.join(__dirname, '../../assets/play.js'), 'utf8'), {window, document: {createElement: t => new El(t)}, location: {search: ''}, URLSearchParams,
  performance: {now: () => clock}, requestAnimationFrame: f => queue.push(f), cancelAnimationFrame: () => { queue = []; }, setTimeout: () => 0, clearTimeout() {}, Event: class { constructor(t) { this.type = t; } }});
const {FILMS, Pen} = window.playground.logic, pen = new Pen(new El('canvas'));
for (const f of FILMS) f.scenes.forEach(([d, , , paint], i) => { for (let k = 0; k <= d * 20; k++) try { pen.start(); paint(pen, k / 20); } catch (e) { throw Error(`${f.id}, scene ${i + 1}, ${k / 20} s: ${e.message}`); } });
const root = window.playground(), dots = root.all('button').filter(b => / of 5$/.test(b.at['aria-label']));
FILMS.forEach((f, i) => {
  dots[i].onclick();
  const bar = root.all('input')[i], long = f.scenes.reduce((a, x) => a + x[0], 0);
  let frame = clock - 5, count = 0; // the first frame's time is 5 ms before the start
  while (queue.length && count++ < 15000) { const q = queue; queue = []; clock = frame + 5; q.forEach(g => g(frame)); if (!(bar.value >= 0)) throw Error(f.id + ' went before its start'); frame += 1000 / 60; }
  if (Math.abs(bar.value - long) > 1e-9) throw Error(`${f.id} stopped at ${bar.value} of ${long} s`);
  console.log('ok  ', f.id, 'plays all', long, 'seconds');
});
console.log(drawn, 'drawing steps, no errors');
