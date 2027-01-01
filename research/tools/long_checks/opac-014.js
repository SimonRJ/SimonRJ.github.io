// OPAC-014: descents, round descents, the Robinson–Schensted machine and the identity for n = 4, 5 and 6, all worked out again from the definitions.
module.exports = ({film, ok, S, sum, mod, parts}) => {
const P = film('opac-014-problem'), T = (n, c) => ok.ok(c, 'opac-014 ' + n), span = n => [...Array(n).keys()], perms = n => n ? perms(n - 1).flatMap(p => span(n).map(i => [...p.slice(0, i), n, ...p.slice(i)])) : [[]], C = (n, k) => k < 0 || k > n ? 0 : k ? C(n - 1, k - 1) * n / k : 1;
const cd = w => { const n = w.length, r = []; for (let i = 1; i <= n; i++) if (w[i - 1] > w[i % n]) r.push(i); return r; };
// all standard grids of a shape: put n on a corner
const syt = sh => { const n = sum(sh); if (!n) return [[]]; return sh.flatMap((v, r) => v && v > (sh[r + 1] || 0) ? syt(sh.map((u, q) => u - (q === r))).map(t => { const c = sh.map((_, q) => (t[q] || []).slice()); c[r].push(n); return c; }) : []); };
const des = (t, n) => span(n - 1).map(i => i + 1).filter(i => t.findIndex(r => r.includes(i + 1)) > t.findIndex(r => r.includes(i)));
T('falls', S(P.falls(P.W)) === '[2]' && S(P.round(P.W)) === '[2,4]' && S(P.round(P.TURN)) === '[1,3]'); T('all shuffles', new Set(P.FOUR.map(S)).size === 24);
const pairs = new Set(P.FOUR.map(w => { const {P: a, Q: b} = P.insert(w); T('grids', [a, b].every(t => syt(t.map(r => r.length)).some(u => S(u) === S(t)))); T('same falls', S(des(b, 4)) === S(P.falls(w))); return S([a, b]); })); T('one to one', pairs.size === 24); T('squares', S(P.LAND) === S([[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]].map(h => syt(h).length ** 2)));
// round marks of grids: they restrict to the usual descents and turn into each other
const turns = (G, M, n) => G.every((t, i) => S(M[i].filter(v => v < n)) === S(des(t, n)) && S(M[i].map(v => v % n + 1).sort()) === S(M[(i + 1) % G.length])); T('five grids', turns(P.FIVE, P.FIVEMARKS, 5) && S(P.FIVE.map(S).sort()) === S(syt([3, 2]).map(S).sort())); T('two grids', turns(P.SQUARE, P.SQUAREMARKS, 4) && syt([2, 2]).length === 2);
// The identity. The number of grids of a shape with round marks D is found from the usual descents: g(D) = d(D) − g(D with every mark and n moved), by turning until n is not marked.
for (const n of [3, 4, 5, 6]) { const L = {}, R = {}, add = (o, k, v) => { if (v) o[k] = (o[k] || 0) + v; }; perms(n).forEach(w => add(L, cd(w).join(), 1));
  for (const sh of parts(n)) { if (!sh[1] || sh[1] === 1) continue; const G = syt(sh), d = {}; G.forEach(t => add(d, des(t, n).join(), 1)); const memo = {}, orbit = D => span(n).map(k => D.map(v => mod(v - 1 + k, n) + 1).sort((a, b) => a - b)); // g is constant on turns; d(A) = g(A) + g(A and n) for A inside 1..n-1
    const g = D => { const all = orbit(D), key = all.map(q => q.join()).sort()[0]; if (key in memo) return memo[key]; if (D.length === n) return memo[key] = 0; const A = all.find(q => !q.includes(n)); return memo[key] = (d[A.join()] || 0) - g([...A, n]); };
    for (let b = 1; b < 2 ** n - 1; b++) { const D = span(n).filter(i => b >> i & 1).map(i => i + 1), v = g(D); T('never negative', v >= 0); add(R, D.join(), v * G.length); } T('all grids found', g([]) === 0 && !(d[''] > g([n]))); }
  for (let b = 1; b < 2 ** n - 1; b++) { const D = span(n).filter(i => b >> i & 1).map(i => i + 1); add(R, D.join(), C(n - 2, D.length - 1)); } T('identity ' + n, Object.keys(L).length === Object.keys(R).length && Object.keys(L).every(k => L[k] === R[k])); if (n === 4) T('piles', P.KEYS.every((k, i) => L[k.join()] === P.LEFT[i] && sum(P.RIGHT[i]) === P.LEFT[i]) && sum(P.LEFT) === 24); }
T('split hooks', P.beside.every(([k, G]) => G.length === C(4, k) && new Set(G.map(S)).size === G.length && G.every(([c, r]) => c.length === k && S([...c, ...r].sort()) === '[1,2,3,4]')));
T('hook', P.HOOK.every((t, i) => S(des(t, 4)) === S([i + 1])) && syt([3, 1]).length === 3); T('marks 2 and 4', S(P.SAME.map(S).sort()) === S(perms(4).filter(w => S(cd(w)) === '[2,4]').map(S).sort()) && P.SAME.length === 4);
T('the machine fails', S(cd(P.BAD)) === '[1,3,4]' && S(P.BADGRID) === '[[1,3],[2,4]]');
};
