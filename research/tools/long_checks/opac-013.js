// OPAC-013: drops on the line and on the circle, the two grids, and the table of all shuffles of four numbers.
module.exports = ({film, ok, S, sum}) => {
const P = film('opac-013-problem'), T = (n, c) => ok.ok(c, n), span = n => [...Array(n).keys()];
const perms = n => n ? perms(n - 1).flatMap(p => span(n).map(i => [...p.slice(0, i), n, ...p.slice(i)])) : [[]], lin = w => span(w.length - 1).filter(i => w[i] > w[i + 1]).map(i => i + 1), cyc = w => span(w.length).filter(i => w[i] > w[(i + 1) % w.length]).map(i => i + 1), inv = w => w.map((_, i) => w.indexOf(i + 1) + 1);
const rs = w => { const A = [], B = []; w.forEach((v, t) => { let r = 0; while (true) { A[r] = A[r] || []; B[r] = B[r] || []; const j = A[r].findIndex(u => u > v); if (j < 0) { A[r].push(v); B[r].push(t + 1); return; } const u = A[r][j]; A[r][j] = v; v = u; r++; } }); return [A, B]; }, des = X => { const row = v => X.findIndex(r => r.includes(v)); return span(sum(X.map(r => r.length)) - 1).map(i => i + 1).filter(i => row(i + 1) > row(i)); };
T('partner and drops', S(P.U) === S(inv(P.W)) && S(P.DROPS) === S([lin(P.W), cyc(P.W), lin(P.U), cyc(P.U)]) && S(P.DROPS) === '[[2],[2,4],[1,3],[1,3]]');
T('grids', S(rs(P.W)) === S([P.P, P.Q]) && [3, 4, 5, 6].every(n => perms(n).every(w => { const [A, B] = rs(w); return S(des(B)) === S(lin(w)) && S(des(A)) === S(lin(inv(w))); })));
T('three numbers', P.T3.length === 6 && P.T3.every(([w, a, b]) => S(a) === S(lin(w)) && S(b) === S(lin(inv(w)))) && S(P.T3[0][0]) === '[1,2,3]' && S(P.T3[5][0]) === '[3,2,1]' && P.T3.slice(1, 5).every(([w]) => rs(w)[0].length === 2));
T('turning', [3, 4, 5].every(n => perms(n).every(w => S(cyc([w.at(-1), ...w.slice(0, -1)])) === S(cyc(w).map(i => i % n + 1).sort((a, b) => a - b)))));
T('circle drops of the 2 x 2 grids', P.SQ.every(([X, d], i) => S(d.filter(v => v < 4)) === S(des(X)) && S(d.map(v => v % 4 + 1).sort()) === S(P.SQ[1 - i][1])));
const all = perms(4); T('table', P.KEYS.length === 14 && sum(P.TABLE.map(sum)) === 24 && P.KEYS.every((a, i) => P.KEYS.every((b, j) => P.TABLE[i][j] === all.filter(w => cyc(w).join('') === a && cyc(inv(w)).join('') === b).length)));
T('turning changes the shape', S(P.R) === '[3,2,4,1]' && S(rs(P.R)[0]) === S(P.RP) && P.RP.length === 3 && P.P.length === 2);
T('shapes', S(P.SHAPES) === '[1,9,4,9,1]');
T('where each shuffle lands', P.LAND.length === 24 && new Set(P.LAND.map(v => S(v[0]))).size === 24 && P.LAND.every(([w, [r, c]]) => P.KEYS[r] === cyc(w).join('') && P.KEYS[c] === cyc(inv(w)).join('')));
};
