// Works out again, from the definitions, the mathematics drawn in the long films (assets/long).
//   node research/tools/check_long_maths.js [opac-001 ...]
// Every problem with a long film has its own file, research/tools/long_checks/<id>.js, so that films can be added side by side.
// It gets: film(id), the logic of a film; ok, Node's assert; J, a plain copy; S, JSON.stringify; sum; mod(a, m); parts(n), all partitions of n.
const fs = require('fs'), vm = require('vm'), path = require('path'), A = path.join(__dirname, '../../assets/'), ok = require('assert'), T = path.join(__dirname, 'long_checks');
const window = {}, page = vm.createContext({window, document: {createElement: () => ({})}, console}), run = f => vm.runInContext(fs.readFileSync(A + f, 'utf8'), page, {filename: f});
run('films/kit.js'); page.films = window.films; run('long/kit.js'); page.longFilms = window.longFilms;
const films = fs.readdirSync(A + 'long').filter(f => f.endsWith('.js') && f !== 'kit.js').map(f => f.slice(0, -3)), ids = [...new Set(films.map(f => f.replace(/-(problem|partial|solution)$/, '')))], only = process.argv.slice(2);
const J = x => JSON.parse(JSON.stringify(x)), S = JSON.stringify, sum = a => a.reduce((x, y) => x + y, 0), mod = (a, m) => (a % m + m) % m;
const parts = (n, m = n) => n ? Array.from({length: Math.min(n, m)}, (_, i) => Math.min(n, m) - i).flatMap(k => parts(n - k, k).map(r => [k, ...r])) : [[]];
const film = id => { const f = window.longFilms.LONG[id]; ok.ok(f && f.logic, id + ' has no logic to check'); return f.logic; };
for (const id of ids) { if (only.length && !only.includes(id)) continue;
  for (const f of films.filter(f => f.startsWith(id + '-'))) { run('long/' + f + '.js'); ok.ok(window.longFilms.LONG[f], f + '.js must add the film ' + f); }
  const t = path.join(T, id + '.js'); ok.ok(fs.existsSync(t), 'no check for ' + id + ': write research/tools/long_checks/' + id + '.js'); require(t)({film, ok, J, S, sum, mod, parts}); console.log('ok  ', id); }
console.log('The mathematics in the long films is right');
