/* Builds the tables from shared-out rings instead of sliding beads, and the row sums from shuffles that stay under new names. */
module.exports = ({film, ok: assert, sum}) => {
  const ok = (v, m) => assert.ok(v, m), J = JSON.stringify, S = n => Array.from({length: n}, (_, i) => i), p = film('stanley-12-problem'), fact = n => n < 2 ? 1 : n * fact(n - 1);
  const parts = (n, m = n) => n ? S(Math.min(n, m)).reverse().flatMap(i => parts(n - i - 1, i + 1).map(r => [i + 1, ...r])) : [[]], perms = a => a.length < 2 ? [a] : a.flatMap((x, i) => perms([...a.slice(0, i), ...a.slice(i + 1)]).map(r => [x, ...r]));
  const share = (l, k) => k.length ? sum(l.map((v, i) => v >= k[0] ? share(l.map((x, j) => j === i ? x - k[0] : x), k.slice(1)) : 0)) : 1, size = m => [...new Set(m)].reduce((a, v) => { const c = m.filter(x => x === v).length; return a * v ** c * fact(c); }, 1);
  const table = n => { const L = parts(n), z = L.map(size), dot = (a, b) => Math.round(sum(a.map((v, i) => v * b[i] / z[i]))), X = []; L.forEach(l => { let r = L.map(k => share(l, k)); X.forEach(q => { const c = dot(r, q); r = r.map((v, i) => v - c * q[i]); }); X.push(r); }); X.forEach((a, i) => X.forEach((b, j) => ok(dot(a, b) === +(i === j), 'rows fit together'))); return {L, z, X, dot, sums: X.map(r => sum(r))}; };
  const all = {}; for (let n = 2; n <= 8; n++) all[n] = table(n);
  [[3, p.THREE], [4, p.FOUR], [5, p.FIVE]].forEach(([n, T]) => { const U = all[n]; ok(J(T.L) === J(U.L) && J(T.sums) === J(U.sums), 'sums'); T.L.forEach((_, i) => T.KINDS.forEach((k, j) => ok(T.X[i][j] === U.X[i][U.L.findIndex(x => J(x) === J(k))], 'entry'))); });
  ok(J(p.FOUR.sums) === '[5,2,3,2,1]' && J(p.THREE.sums) === '[3,1,1]' && p.MINUS === all[5].X.flat().filter(v => v < 0).length, 'small sums'); ok(p.MORE.every(([n, r, m, lo, hi]) => r === all[n].L.length && m === all[n].X.flat().filter(v => v < 0).length && lo === Math.min(...all[n].sums) && lo > 0 && hi === Math.max(...all[n].sums)), 'bigger tables');
  // shuffles that commute with w: this row splits into the others exactly as often as the row sums say
  const after = (a, b) => b.map(x => a[x]), kind = w => { const seen = new Set(), k = []; w.forEach((_, i) => { let n = 0; for (let j = i; !seen.has(j); j = w[j]) { seen.add(j); n++; } if (n) k.push(n); }); return J(k.sort((a, b) => b - a)); };
  [3, 4, 5].forEach(n => { const P = perms(S(n)), U = all[n], stay = U.L.map(k => { const w = P.find(q => kind(q) === J(k)); return P.filter(u => J(after(u, w)) === J(after(w, u))).length; }); ok(J(U.X.map(r => U.dot(r, stay))) === J(U.sums), 'how often = row sum'); if (n === 3) ok(J([...stay].reverse()) === J(p.STAYS) && J(p.STAYS) === '[6,2,3]', 'three cups'); });
  { const w = [1, 0, 2]; ok(p.ALL.length === 6 && new Set(p.ALL.map(J)).size === 6 && p.ALL.every((u, i) => J(after(p.ALL[p.TO[i]], w)) === J(after(w, u))) && p.TO.filter((t, i) => t === i).length === 2, 'new names'); }
  // the two easy shapes
  for (let n = 3; n <= 8; n++) { const U = all[n]; ok(U.sums[0] === U.L.length && U.sums[U.L.findIndex(l => J(l) === J([n - 1, 1]))] === sum(U.L.map(m => new Set(m).size - 1)), 'rules'); } ok(p.CHECK.every(([n, v]) => v === all[n].sums[1]) && J(p.RULE.map(r => r[1])) === '[0,1,0,1,0]', 'rule shown');
  for (let n = 2; n <= 8; n++) ok(all[n].X.every(r => sum(r.filter((_, i) => all[n].L[i].every(v => v % 2))) >= 0), 'odd rings');
};
