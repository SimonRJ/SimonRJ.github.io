// OPAC-016: valley shuffles, their loops and their counts, from the definitions; and the conjecture itself for small n.
module.exports = ({film, ok, S, sum, parts}) => {
const P = film('opac-016-problem'), T = (n, c) => ok.ok(c, n), span = n => [...Array(n).keys()];
const perms = n => n ? perms(n - 1).flatMap(p => span(n).map(i => [...p.slice(0, i), n, ...p.slice(i)])) : [[]], isV = w => { const t = w.indexOf(1); return w.every((v, i) => !i || (i <= t ? v < w[i - 1] : v > w[i - 1])); };
const type = w => { const left = new Set(w), out = []; while (left.size) { let a = [...left][0], n = 0; while (left.has(a)) { left.delete(a); a = w[a - 1]; n++; } out.push(n); } return out.sort((a, b) => b - a).join('+'); };
const all = n => { const out = []; const put = (v, l, r) => { if (v < 2) { out.push([...l, 1, ...r]); return; } put(v - 1, [...l, v], r); put(v - 1, l, [v, ...r]); }; put(n, [], []); return out; }, count = n => { const o = Object.fromEntries(parts(n).map(p => [p.join('+'), Array(n).fill(0)])); all(n).forEach(w => o[type(w)][w.indexOf(1)]++); return o; };
const hill = a => { let down = false; for (let i = 1; i < a.length; i++) { if (a[i] < a[i - 1]) down = true; else if (a[i] > a[i - 1] && down) return false; } return true; }, sort = L => S(L.map(S).sort());
T('valleys are what they should be', [3, 4, 5, 6].every(n => sort(all(n)) === sort(perms(n).filter(isV)) && all(n).length === 2 ** (n - 1)) && sort(P.V4) === sort(all(4)));
T('skylines', isV(P.SMOOTH) && !isV(P.ROUGH) && P.ROUGH[2] < P.ROUGH[1] && P.ROUGH[2] < P.ROUGH[3]);
T('loops', P.LOOPS.every(([w, L]) => isV(w) && L.every(c => c.every((a, i) => w[a - 1] === c[(i + 1) % c.length])) && L.map(c => c.length).sort((a, b) => b - a).join('+') === type(w)) && type([2, 1, 3, 4]) === '2+1+1' && type([4, 3, 1, 2]) === '4');
const same = (a, b) => S(Object.entries(a).sort()) === S(Object.entries(b).sort()); T('tables', same(P.C4, count(4)) && same(P.C6, count(6)) && P.FAM4.length === 5); T('one loop of nine', S(P.C9) === S(count(9)['9']) && S(P.C9) === '[0,1,3,6,8,6,3,1,0]');
T('Pascal and one ninth', sum(P.PASCAL) === 256 && P.PASCAL.every((v, i) => v === all(9).filter(w => w.indexOf(1) === i).length && Math.abs(v / 9 - P.C9[i]) < 1));
T('the range for 12', P.RANGE.length === 77 && P.RANGE.every(([k, a]) => S(a) === S(count12[k]) && hill(a))); T('tour', P.TOUR.every(k => k in count12) && new Set(P.TOUR.map(k => count12[k].indexOf(Math.max(...count12[k])))).size > 4);
T('one hill for all families up to 13', [4, 5, 6, 7, 8, 9, 10, 11, 13].every(n => Object.values(count(n)).every(hill)));
};
const span0 = n => [...Array(n).keys()], count12 = (() => { const o = {}, type = w => { const left = new Set(w), out = []; while (left.size) { let a = [...left][0], n = 0; while (left.has(a)) { left.delete(a); a = w[a - 1]; n++; } out.push(n); } return out.sort((a, b) => b - a).join('+'); }; for (const m of span0(2048)) { const l = [], r = []; for (let v = 12; v > 1; v--) (m >> (v - 2) & 1 ? l : r).push(v); const w = [...l, 1, ...r.reverse()]; (o[type(w)] ??= Array(12).fill(0))[l.length]++; } return o; })();
