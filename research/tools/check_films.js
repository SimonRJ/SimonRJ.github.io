// Plays all the films (assets/films) in Node, with a stand-in page and canvas:
// 1. every moment of every film can be drawn; 2. every film plays from start to end in the player,
// also when a browser's first frame carries a time a little before the film was started;
// 3. every problem's film says what it should: an open problem never shows a solution, and a solved one does.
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
const assets = path.join(__dirname, '../../assets/'), read = f => fs.readFileSync(assets + f, 'utf8'), only = process.argv.slice(2);
const window = {matchMedia: () => ({matches: false})};
const page = vm.createContext({window, console, document: {createElement: t => new El(t)}, location: {search: ''}, URLSearchParams,
  performance: {now: () => clock}, requestAnimationFrame: f => queue.push(f), cancelAnimationFrame: () => { queue = []; }, setTimeout: () => 0, clearTimeout() {}, Event: class { constructor(t) { this.type = t; } }});
vm.runInContext(read('films/kit.js'), page); page.films = window.films;
const names = fs.readdirSync(assets + 'films').filter(f => f !== 'kit.js').map(f => f.slice(0, -3));
for (const id of names) vm.runInContext(read('films/' + id + '.js'), page, {filename: id});
vm.runInContext(read('play.js'), page);
const {FILMS, K: {Pen}} = window.films, pen = new Pen(new El('canvas'));
// The parts that a film may have, by the first word of the problem's status in problems/register.csv.
const status = Object.fromEntries(fs.readFileSync(path.join(__dirname, '../../problems/register.csv'), 'utf8').split('\n').map(l => l.match(/^((?:OPAC|Stanley|Other)-\d+),([^,]+),/)).filter(Boolean).map(m => [m[1].toLowerCase(), m[2]]));
const MAY = {Solved: /^p+s+$/, Disproved: /^p+s+$/, Open: /^p+k*o+$/, 'Open · partial': /^p+k+l+$/, 'Proof proposed': /^p+k*d+$/, Announced: /^p+k*a+$/};
function play(root, bar, id, long) {
  let frame = clock - 5, count = 0; // the first frame's time is 5 ms before the start
  while (queue.length && count++ < 15000) { const q = queue; queue = []; clock = frame + 5; q.forEach(g => g(frame)); if (!(bar.value >= 0)) throw Error(id + ' went before its start'); frame += 1000 / 60; }
  if (Math.abs(bar.value - long) > 1e-9) throw Error(`${id} stopped at ${bar.value} of ${long} s`);
}
let seconds = 0;
for (const id of names) {
  const f = FILMS[id]; if (!f || !status[id]) throw Error('no film or no problem ' + id); if (only.length && !only.includes(id)) continue;
  const parts = f.scenes.map(x => x[1]).join(''); if (!MAY[status[id]].test(parts)) throw Error(`${id} is ${status[id]}, but its film has the parts ${parts}`);
  f.scenes.forEach(([d, , say, paint], i) => { if (say.length > 155) throw Error(`${id}, scene ${i + 1}: caption of ${say.length} letters`); for (let k = 0; k <= d * 20; k++) try { pen.start(); paint(pen, k / 20); } catch (e) { throw Error(`${id}, scene ${i + 1}, ${k / 20} s: ${e.message}`); } });
  const long = f.scenes.reduce((a, x) => a + x[0], 0), root = window.films.section(id); queue = []; root.all('button')[0].onclick(); play(root, root.all('input')[0], id, long); seconds += long;
  console.log('ok  ', id.padEnd(11), status[id].padEnd(15), parts.padEnd(14), long, 's');
}
if (!only.length) {
  const root = window.playground(), dots = root.all('button').filter(b => / of 5$/.test(b.at['aria-label'])), left = Object.keys(status).filter(id => !names.includes(id));
  if (dots.length !== 5) throw Error('overview films');
  dots.forEach((dot, i) => { dot.onclick(); play(root, root.all('input')[i], 'overview ' + i, root.all('input')[i].at.max); });
  console.log(names.length, 'films,', Math.round(seconds / 60), 'minutes; the 5 overview films play in turn;', left.length, 'problems without a film', left.length < 20 ? left.join(' ') : '');
}
console.log(drawn, 'drawing steps, no errors');
