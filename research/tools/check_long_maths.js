// Works out again, from the definitions, the mathematics drawn in the long films (assets/long). Run: node research/tools/check_long_maths.js
const fs = require('fs'), vm = require('vm'), path = require('path'), A = path.join(__dirname, '../../assets/'), ok = require('assert');
const window = {}, page = vm.createContext({window, document: {createElement: () => ({})}, console}); const run = f => vm.runInContext(fs.readFileSync(A + f, 'utf8'), page, {filename: f});
run('films/kit.js'); page.films = window.films; run('long/kit.js'); page.longFilms = window.longFilms; for (const f of fs.readdirSync(A + 'long').filter(f => f.endsWith('.js') && f !== 'kit.js')) run('long/' + f);
const J = x => JSON.parse(JSON.stringify(x)), film = id => J2(window.longFilms.LONG[id].logic), J2 = x => x, S = JSON.stringify, sum = a => a.reduce((x, y) => x + y, 0), mod = (a, m) => (a % m + m) % m;
const parts = (n, m = n) => n ? Array.from({length: Math.min(n, m)}, (_, i) => Math.min(n, m) - i).flatMap(k => parts(n - k, k).map(r => [k, ...r])) : [[]], rank = p => p[0] - p.length, flip = p => Array.from({length: p[0]}, (_, i) => p.filter(v => v > i).length);
{ const L = film('opac-001-problem'); ok.deepEqual(J(L.P).slice(0, 20), Array.from({length: 20}, (_, n) => parts(n).length)); for (const [n, v] of [[4, 5], [9, 30], [14, 135], [19, 490], [5, 7], [12, 77]]) ok.equal(L.P[n], v);
  for (const [n, m, v] of [[4, 5, 1], [9, 5, 6], [14, 5, 27], [5, 7, 1]]) for (let h = 0; h < m; h++) ok.equal(parts(n).filter(p => mod(rank(p), m) === h).length, v);
  const c = [0, 0, 0, 0, 0, 0, 0]; [1, 1, 1, 1, 1].forEach((a, i) => [1, -1, 1].forEach((b, j) => c[i + j] += a * b)); ok.deepEqual(c.flatMap((v, i) => v ? [i - 3] : []), J(L.FOUR).map(rank).sort((a, b) => a - b)); }
{ const L = J({...film('opac-001-solution')}), at = h => parts(9).filter(p => mod(rank(p), 5) === h).map(S).sort(); ok.deepEqual(L.A.map(S).sort(), at(0)); ok.deepEqual(L.B.map(S).sort(), at(1));
  ok.equal(new Set(L.WIRE.flat().map(S)).size, 30); ok.ok(L.WIRE.flat().every(([c, i]) => c < 6 && i < 5));
  ok.deepEqual(L.FIRST, {0: 0, 1: 4, 2: 2, 3: 5}); ok.deepEqual(L.PAIR, {0: 0, 1: 4, 2: 2, 3: 5, 4: 3, 5: 1}); ok.deepEqual(L.LATE.map(x => x.length), [3, 9]);     // Example 6.3 of the paper
  for (const [ring, m] of [[L.RING, 5], [L.SEVEN, 7], [L.STRIP, 5], ...L.CIRCLES.map(c => [c, 5])]) { ok.equal(ring.length, m); ring.forEach((p, i) => { ok.equal(sum(p), sum(ring[0])); ok.ok(p.every((v, k) => !k || v <= p[k - 1])); ok.equal(mod(rank(p), m), mod(rank(ring[0]) + i, m)); }); }
  ok.deepEqual(L.CIRCLES.flat().map(S).sort(), parts(9).map(S).sort()); const f = {}; L.CIRCLES.forEach(c => c.forEach((p, i) => f[S(p)] = c[(i + 1) % 5]));
  for (const p of parts(9)) { ok.equal(S(flip(f[S(flip(f[S(p)]))])), S(p)); ok.equal(rank(flip(p)), -rank(p)); } L.A.forEach((p, r) => ok.equal(S(f[S(p)]), S(L.B[L.PAIR[r]])));
  const B = {}; parts(9).filter(p => mod(rank(p), 5) === 1).forEach(p => { for (let w = 9; w >= p[0]; w--) B[w] = (B[w] || 0) + 1; }); ok.deepEqual([B[9], B[8], B[7]], [6, 6, 5]); }
console.log('The mathematics in the long films is right');
