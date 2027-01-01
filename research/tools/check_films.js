// Plays all the films of about one minute on the overview page (assets/films) in Node, with a stand-in page and canvas:
// 1. every moment of every film can be drawn; 2. every film plays from start to end in the player,
// also when a browser's first frame carries a time a little before the film was started;
// 3. every problem's film says what it should: an open problem never shows a solution, and a solved one does.
const fs = require('fs'), vm = require('vm'), path = require('path');
let clock = 1000, queue = [], drawn = 0;
const shade = () => ({addColorStop() {}}), dots = (w, h) => ({data: new Uint8ClampedArray(4 * w * h)});
const strict = new Proxy({measureText: t => ({width: 10 * String(t).length}), createLinearGradient: shade, createRadialGradient: shade, createPattern: shade, createImageData: dots, getImageData: (x, y, w, h) => dots(w, h)}, {get: (o, k) => k in o ? o[k] : (...a) => {
  if (a.some(x => typeof x === 'number' && !Number.isFinite(x)) || k === 'arc' && a[2] < 0) throw Error(String(k) + ' ' + a);
  drawn++;
}, set: (o, k, v) => (o[k] = v, true)});
class El {
  constructor(tag) { this.tag = tag; this.kids = []; this.at = {}; this.on = {}; this.style = {}; this.isConnected = true; this.classList = {toggle() {}, add() {}, remove() {}, contains: () => false}; this.offsetWidth = this.clientWidth = 640; this.offsetHeight = this.clientHeight = 30; }
  get children() { return this.kids; } get lastChild() { return this.kids[this.kids.length - 1]; }
  setAttribute(k, v) { this.at[k] = v; } removeAttribute(k) { delete this.at[k]; }
  append(...x) { for (const e of x) { this.kids.push(e); if (e instanceof El) e.up = this; } }
  replaceChildren() { this.kids = []; } getBoundingClientRect() { return {top: -1, width: 640, height: 430}; } scrollIntoView() {}
  addEventListener(k, f) { this.on[k] = f; } dispatchEvent(e) { for (let n = this; n; n = n.up) n.on[e.type]?.(e); }
  querySelector() { return new El('x'); } getContext() { return strict; }
  all(tag) { return this.kids.flatMap(e => e instanceof El ? [...(e.tag === tag ? [e] : []), ...e.all(tag)] : []); }
}
const assets = path.join(__dirname, '../../assets/'), read = f => fs.readFileSync(assets + f, 'utf8'), only = process.argv.slice(2);
const window = {matchMedia: () => ({matches: false})};
const page = vm.createContext({window, console, document: {compatMode: 'CSS1Compat', createElement: t => new El(t), createTextNode: t => t, createComment: () => new El('comment'), documentElement: new El('html'), body: new El('body'), addEventListener() {}, removeEventListener() {}}, location: {search: ''}, URLSearchParams,
  performance: {now: () => clock}, requestAnimationFrame: f => queue.push(f), cancelAnimationFrame: () => { queue = []; }, setTimeout: () => 0, clearTimeout() {}, Event: class { constructor(t) { this.type = t; } }});
vm.runInContext(read('films/kit.js'), page); page.films = window.films; vm.runInContext(read('katex/katex.min.js'), page); window.katex = page.katex;
const tex = window.katex.renderToString; window.katex.renderToString = (t, o) => tex(t, {...o, throwOnError: true});     // bad mathematics is an error here
vm.runInContext(read('long/kit.js'), page); page.longFilms = window.longFilms; vm.runInContext(read('films/stage.js'), page);
const names = fs.readdirSync(assets + 'films').filter(f => !['kit.js', 'list.js', 'stage.js'].includes(f)).map(f => f.slice(0, -3));
for (const id of names) vm.runInContext(read('films/' + id + '.js'), page, {filename: id});
vm.runInContext(read('films/list.js'), page); vm.runInContext(read('play.js'), page);
const {FILMS} = window.films, {Long} = window.longFilms;
// The parts that a film may have, by the first word of the problem's status in problems/register.csv.
const status = Object.fromEntries(fs.readFileSync(path.join(__dirname, '../../problems/register.csv'), 'utf8').split('\n').map(l => l.match(/^((?:OPAC|Stanley|Other)-\d+),(?:"([^"]+)"|([^,]+)),/)).filter(Boolean).map(m => [m[1].toLowerCase(), m[2] || m[3]]));
for (let k = 1; k < 7; k++) status['ss-0' + k] = 'Open';     // Simon’s Six: his own conjectures, all open
const MAY = {Solved: /^p+s+$/, 'Solved, with a gap in the proof': /^p+s+$/, Disproved: /^p+s+$/, Open: /^p+k*o+$/, 'Open · partial': /^p+k+l+$/, 'Proof proposed': /^p+k*d+$/, Announced: /^p+k*a+$/};
function play(root, bar, id, long) {
  let frame = clock - 5, count = 0; // the first frame's time is 5 ms before the start
  while (queue.length && count++ < 15000) { const q = queue; queue = []; clock = frame + 5; q.forEach(g => g(frame)); if (!(bar.value >= 0)) throw Error(id + ' went before its start'); frame += 1000 / 60; }
  if (Math.abs(bar.value - long) > 1e-9) throw Error(`${id} stopped at ${bar.value} of ${long} s`);
}
let seconds = 0;
const spread = !only.length && Array.from({length: 4}, (_, k) => names.filter((_, i) => i % 4 === k)).filter(x => x.length)     // all films: four at a time, each part in its own process
  .map(ids => new Promise((done, fail) => require('child_process').execFile(process.execPath, [__filename, ...ids], (e, out, err) => { process.stdout.write(out.split('\n').filter(l => l.startsWith('ok')).join('\n') + '\n'); e ? fail(Error(err)) : done(); })));
if (spread) for (const id of names) seconds += FILMS[id].scenes.reduce((a, x) => a + x[0], 0);
for (const id of spread ? [] : names) {
  const f = FILMS[id]; if (!f || !status[id]) throw Error('no film or no problem ' + id); if (only.length && !only.includes(id)) continue;
  const parts = f.scenes.map(x => x[1]).join(''); if (!MAY[status[id]].test(parts)) throw Error(`${id} is ${status[id]}, but its film has the parts ${parts}`);
  const long = f.scenes.reduce((a, x) => a + x[0], 0); if (long < 50 || long > 70) throw Error(`${id} lasts ${long} s, not about a minute`); if (!f.stage) throw Error(id + ' must be added with films.short');
  f.scenes.forEach(([d, , notes], i) => { if (!notes[0] || notes.slice(1).some(r => r[0] > d - 1.5)) throw Error(`${id}, scene ${i + 1}: no heading, or a note that comes too late to be read`); });
  const pen = new Long(new El('canvas'), new El('div')); pen.C = f.stage.colours; pen.fit(); f.stage.scenes.forEach(([d, , paint], i) => { for (let k = 0; k <= d * 20; k++) try { pen.start(); paint(pen, k / 20); pen.end(); } catch (e) { throw Error(`${id}, scene ${i + 1}, ${k / 20} s: ${e.message}`); } });
  const root = new El('div'); window.films.onStage(root, f, {}); queue = []; root.all('button')[0].onclick(); play(root, root.all('input')[0], id, long); seconds += long;
  console.log('ok  ', id.padEnd(11), status[id].padEnd(15), parts.padEnd(14), long, 's');
}
async function overview() {     // the section on the overview page: it opens on OPAC-001, every film in the list can be chosen, and the next one follows by itself
  const {LIST} = window.films, root = window.playground(), left = Object.keys(status).filter(id => !names.includes(id)), dots = root.all('button').filter(b => b.at.class?.startsWith('dot ')); await root.ready;
  if (root.all('h2')[0].textContent !== FILMS['opac-001'].name) throw Error('the overview page does not open on OPAC-001');
  if (LIST.map(f => f.id).sort().join() !== names.slice().sort().join()) throw Error('assets/films/list.js is out of date: run stamp_films.py');
  for (const f of LIST) { const look = {S: 'done', D: 'done', O: status[f.id] === 'Open' ? 'open' : 'part', P: 'claim', A: 'claim'}[status[f.id][0]], dot = dots.find(b => b.at['aria-label'].startsWith(f.source + ',')); if (dot?.at.class !== 'dot ' + look) throw Error('circle of ' + f.id); if (FILMS[f.id].name !== f.name) throw Error('name of ' + f.id); await dot.onclick(); if (dots.filter(b => b.at['aria-pressed'] === true).length !== 1) throw Error('chosen circle'); if (root.all('h2')[0].textContent !== f.name) throw Error('title of ' + f.id); play(root, root.all('input')[0], 'overview ' + f.id, root.all('input')[0].at.max); }
  if (dots.length !== LIST.length) throw Error('the circles do not show every film');
  console.log(names.length, 'films,', Math.round(seconds / 60), 'minutes, all in the overview circles;', left.length, 'problems without a film', left.length < 20 ? left.join(' ') : '');
}
(spread ? Promise.all([...spread, overview()]) : Promise.resolve()).then(() => console.log(drawn, 'drawing steps, no errors'), e => { console.error(e); process.exit(1); });
