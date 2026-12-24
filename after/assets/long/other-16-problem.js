longFilms.add('other-16-problem', K => {
const {span, sum, C, go, mix, on, years} = K;
/* ---- a set of numbers is stored in bits: 1 is bit 0, 2 is bit 1, … ---- */
const size = a => a.toString(2).replace(/0/g, '').length, inside = (a, b) => a !== b && (a & b) === a, free = P => P.every((a, i) => P.every((b, j) => i === j || !inside(a, b)));
const antichains = n => { const out = []; (function next(i, P) { if (i === 1 << n) { out.push(P); return; } next(i + 1, P); if (P.every(p => !inside(p, i) && !inside(i, p))) next(i + 1, [...P, i]); })(0, []); return out; };
const TWO = antichains(2).sort((a, b) => a.length - b.length || a[0] - b[0]), THREE = antichains(3).sort((a, b) => a.length - b.length), FOURS = antichains(4), above = (P, n) => span(1 << n).map(a => P.some(p => (p & a) === p) ? 1 : 0);
// Fewest switches that turn the lamp on, for three switches: 1 and 2 together, or 3 alone.
const LAMP = [3, 4], TABLE = above(LAMP, 3), WRONG = [0, 1, 1, 0], PAIRS = (() => { const F = TWO.map(P => above(P, 2)); return F.map(f => F.map(g => f.every((v, i) => v <= g[i]) ? 1 : 0)); })();
const KNOWN = ['2', '3', '6', '20', '168', '7581', '7828354', '2414682040998', '56130437228687557907788', '286386577668298411128469151667598498812366'], WHEN = ['1897', '1897', '1897', '1897', '1897', '1940', '1946', '1965', '1991', '2023'], WHO = ['Dedekind', 'Dedekind', 'Dedekind', 'Dedekind', 'Dedekind', 'Church', 'Ward', 'Church', 'Wiedemann', 'two teams'];
// Three numbers that are independent enough, and everything that gcd and lcm make from them.
const gcd = (a, b) => b ? gcd(b, a % b) : a, lcm = (a, b) => a / gcd(a, b) * b, closure = S => { let L = [...S], more = true; while (more) { more = false; for (const a of [...L]) for (const b of [...L]) for (const c of [gcd(a, b), lcm(a, b)]) if (!L.includes(c)) { L.push(c); more = true; } } return L.sort((a, b) => a - b); };
const PAIR = [6, 10], FROM2 = closure(PAIR), TRIO = [42, 110, 195], FROM3 = closure(TRIO), MIDDLE = span(16).filter(a => size(a) === 2), INMIDDLE = FOURS.filter(P => P.every(a => size(a) === 2)).length, CHOOSE = 252, LOWEST = (2n ** 252n).toString(), GUESS = 8.93345, DIGITS = [...KNOWN.map(v => v.length), 79], REST = [106, 210];
/* ---- drawing ---- */
const AT2 = [[0, 1], [-1, 0], [1, 0], [0, -1]], AT3 = [[0, 1.5], [-1, .5], [0, .5], [-1, -.5], [1, .5], [0, -.5], [1, -.5], [0, -1.5]], name = a => a ? '{' + span(4).filter(i => a >> i & 1).map(i => i + 1).join(',') + '}' : '∅';
const place = (n, cx, cy, u) => a => { const [x, y] = (n === 2 ? AT2 : AT3)[a]; return [cx + x * u, cy + y * u]; };
const web = (g, n, cx, cy, u, look, {names = 0, r = 6, w = 3, k = 1} = {}) => { const at = place(n, cx, cy, u); span(1 << n).forEach(a => span(1 << n).forEach(b => { if (inside(a, b) && size(b) === size(a) + 1) g.fade(k, () => g.line([at(a), at(b)], C.line, w)); })); span(1 << n).forEach(a => g.fade(k, () => { const [x, y] = at(a), on = look(a), f = [C.paper, C.gold, C.blush][on], e = [C.line, C.brown, C.red][on]; if (names) { g.box(x - names, y - 18, names * 2, 36, f, e, 8, on ? 3.5 : 2); g.text(x, y + 1, name(a), 19, C.ink); } else g.disc(x, y, r, f, e, on ? 2 : 1.4); })); return at; };
const thin = n => String(n).replace(/\B(?=(\d{3})+$)/g, ' ');
return {name: 'Dedekind numbers', poster: 60, logic: {size, inside, free, antichains, TWO, THREE, above, LAMP, TABLE, WRONG, PAIRS, KNOWN, WHEN, WHO, PAIR, FROM2, TRIO, FROM3, MIDDLE, INMIDDLE, CHOOSE, LOWEST, GUESS, DIGITS, REST}, scenes: [
  /* 1 */ [22, 'Sets that don’t hold each other', (g, s) => {
    const at = web(g, 2, 206, 222, 100, a => s > 7.5 && s < 13 && (a === 1 || a === 3) ? 1 : 0, {names: 40, k: go(s, .8, 1.4)}); if (s > 7.5 && s < 13) g.fade(go(s, 7.5, 8), () => g.arrow([at(1)[0] + 12, at(1)[1] - 22], [at(3)[0] - 26, at(3)[1] + 22], C.rust, 5));
    g.say(on(s, .3), 320, 36, 'All sets from the numbers 1 and 2', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'There are four sets. $\\varnothing$ is the **empty set**: there is nothing in it.', {tone: 'blue'}], [7.5, 'A line goes up to a bigger set. For example $\\{1,2\\}$ holds $\\{1\\}$.', {tone: 'gold'}], [13.5, 'We write $\\{1\\}\\subset\\{1,2\\}$.', {tone: 'green'}], [17, 'But $\\{1\\}$ and $\\{2\\}$ don’t hold each other.', {tone: 'red'}]], {x: 516, top: 78, w: 230, gap: 13});
  }],
  /* 2 */ [22, 'Sets that don’t hold each other', (g, s) => {
    const good = s < 10, P = s < 5 ? [] : good ? [1, 2] : [1, 3]; web(g, 2, 142, 222, 92, a => P.includes(a) ? good ? 1 : 2 : 0, {names: 40}); g.fade(go(s, good ? 6 : 11, good ? 6.5 : 11.5), () => { if (good) { g.tick(338, 210, 18); g.text(338, 252, 'allowed', 20, C.deep); } else { g.cross(338, 210, 16, C.red, 6); g.text(338, 252, 'not allowed', 19, C.red); } });
    g.say(on(s, .3), 320, 36, 'Choose some of the sets.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'One rule: no chosen set may hold another chosen set.', {tone: 'blue'}], [5.5, '$\\{1\\}$ and $\\{2\\}$ together: fine.', {tone: 'green'}], [10.5, '$\\{1\\}$ and $\\{1,2\\}$ together: not allowed.', {tone: 'red'}], [15, 'A choice that obeys the rule is called an **antichain**.', {tone: 'gold'}]], {x: 520, top: 80, w: 222, gap: 14});
  }],
  /* 3 */ [22, 'Sets that don’t hold each other', (g, s) => {
    TWO.forEach((P, i) => { const x = 82 + (i % 3) * 124, y = 140 + Math.floor(i / 3) * 154; web(g, 2, x, y, 40, a => P.includes(a) ? 1 : 0, {r: 11, k: go(s, 1.4 + i * .9, 1.9 + i * .9)}); g.fade(go(s, 1.4 + i * .9, 1.9 + i * .9), () => g.text(x, y + 68, i + 1, 19, C.soft)); });
    g.say(on(s, .3), 320, 36, 'How many choices are there?', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Gold: the chosen sets. To choose nothing at all counts too.', {tone: 'gold'}], [8, 'For $n=2$ numbers there are $6$ choices.', {tone: 'blue'}], [12, 'This is the **Dedekind number** $M(2)=6$.', {tone: 'green'}], [16.5, 'Pause, and try to find all choices for $n=3$!', {tone: 'red'}]], {x: 520, top: 82, w: 222, gap: 14});
  }],
  /* 4 */ [22, 'Sets that don’t hold each other', (g, s) => {
    THREE.forEach((P, i) => web(g, 3, 48 + (i % 5) * 78, 106 + Math.floor(i / 5) * 84, 21, a => P.includes(a) ? 1 : 0, {r: 6, w: 1.6, k: go(s, 1 + i * .32, 1.4 + i * .32)}));
    g.say(on(s, .3), 320, 36, 'Three numbers: eight sets, twenty choices', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'With $1,2,3$ you get $2^3=8$ sets. They form a cube.', {tone: 'blue'}], [8, 'Now there are $20$ antichains. So $M(3)=20$.', {tone: 'gold'}], [13.5, 'For $n=4$ there are already $168$.', {tone: 'green'}], [17.5, 'The numbers start slowly, but not for long…', {tone: 'red'}]], {x: 524, top: 84, w: 216, gap: 14});
  }],
  /* 5 */ [25, 'The same numbers in other places', (g, s) => {
    const row = Math.max(0, Math.min(7, Math.floor((s - 6) / 1.5))), ord = [0, 1, 2, 4, 3, 5, 6, 7], a = s < 6 ? 0 : ord[row], lit = TABLE[a]; span(3).forEach(i => { const x = 60 + i * 62, up = a >> i & 1; g.fade(go(s, 1 + i * .3, 1.4 + i * .3), () => { g.box(x - 20, 196, 40, 70, C.paper, C.ink, 8, 2.5); g.box(x - 14, up ? 202 : 234, 28, 26, up ? C.gold : C.line, up ? C.brown : C.soft, 5, 2); g.text(x, 290, i + 1, 20, C.ink); }); }); g.fade(go(s, 2, 2.5), () => { g.line([[204, 231], [306, 231], [306, 190]], C.soft, 4); if (lit) g.disc(306, 152, 54, 'rgba(240,190,60,.28)'); g.disc(306, 152, 36, lit ? C.gold : C.paper, lit ? C.brown : C.soft, 3); g.box(292, 184, 28, 16, C.soft, null, 3); g.text(306, 260, lit ? 'on' : 'off', 21, lit ? C.brown : C.soft); });
    g.say(on(s, .3), 320, 36, 'Switches and a lamp', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'A lamp has three switches. Rule: one more switch **up** never turns the lamp off.', {tone: 'blue'}], [7.5, 'Here the lamp needs switches $1$ and $2$ together, or $3$ alone.', {tone: 'gold'}], [14, 'The smallest sets that light it are $\\{1,2\\}$ and $\\{3\\}$. That is an antichain!', {tone: 'green'}], [20, 'So $M(n)$ also counts such lamps.', {tone: 'red'}]], {x: 516, top: 70, w: 236, gap: 11});
  }],
  /* 6 */ [25, 'The same numbers in other places', (g, s) => {
    const at = {30: [206, 110], 6: [96, 206], 10: [316, 206], 2: [206, 302]}; FROM2.forEach(v => { const k = v === 6 || v === 10 ? go(s, 1.4, 1.9) : go(s, v === 2 ? 4 : 6, v === 2 ? 4.5 : 6.5); [6, 10].forEach(w => { if (v === 2 || v === 30) g.fade(k * (1 - go(s, 13, 13.5)), () => g.line([at[v], at[w]], C.line, 3.5)); }); }); g.fade(1 - go(s, 13, 13.5), () => FROM2.forEach(v => { const st = v === 6 || v === 10, k = st ? go(s, 1.4, 1.9) : go(s, v === 2 ? 4 : 6, v === 2 ? 4.5 : 6.5); g.fade(k, () => { g.disc(...at[v], 30, st ? C.sky : C.gold, st ? C.blue : C.brown, 2.5); g.text(...at[v], v, 22, C.ink); }); })); FROM3.forEach((v, i) => g.fade(go(s, 13.6 + i * .2, 14 + i * .2), () => { const x = 74 + (i % 4) * 88, y = 100 + Math.floor(i / 4) * 58, st = TRIO.includes(v); g.box(x - 40, y - 22, 80, 44, st ? C.sky : C.gold, st ? C.blue : C.brown, 6, 2); g.text(x, y + 1, thin(v), 18, C.ink); }));
    g.say(on(s, .3), 320, 36, 'Where Dedekind found them: divisors', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'Take $6$ and $10$. The greatest common divisor is $2$. The least common multiple is $30$.', {tone: 'blue'}], [8, 'Repeat with all four: nothing new comes out. $4=M(2)-2$.', {tone: 'gold'}], [13.5, 'Now start with $42$, $110$, $195$. At the end you have $18$ numbers.', {tone: 'green'}], [20, 'And $18=M(3)-2$!', {tone: 'red'}]], {x: 516, top: 70, w: 236, gap: 11});
  }],
  /* 7 */ [23, 'A hunt since 1897', (g, s) => {
    const w = s < 7.5 ? 0 : s < 12.5 ? 1 : s < 17 ? 2 : 3; years(g, on(s, .2), ['1897', '1940', '1991', '2023'], w); const show = [[[0, 1, 2, 3, 4]], [[5, 6, 7]], [[8]], [[9]]][w][0], t0 = [1.6, 7.5, 12.5, 17][w]; show.forEach((n, i) => g.fade(go(s, t0 + i * .5, t0 + .4 + i * .5), () => { const y = 100 + i * (w === 1 ? 74 : 54), v = thin(KNOWN[n]); if (w < 2) { g.text(40, y, 'M(' + n + ')', 20, C.blue, 'left'); g.text(110, y, v, w ? 21 : 23, C.ink, 'left'); if (w) g.text(110, y + 26, WHO[n] + ', ' + WHEN[n], 17, C.soft, 'left'); } else { g.text(40, 110, 'M(' + n + ')', 22, C.blue, 'left'); const parts = v.split(' '), rows = w === 2 ? [parts.slice(0, 4), parts.slice(4)] : [parts.slice(0, 5), parts.slice(5, 10), parts.slice(10)]; rows.forEach((r, j) => g.text(40, 156 + j * 38, r.join(' '), 23, C.ink, 'left')); g.text(40, 162 + rows.length * 38, w === 2 ? '23 digits' : '42 digits', 19, C.brown, 'left'); } }));
    g.say(on(s, .3), 320, 36, 'One number after the other', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, '1897: **Richard Dedekind** gives the values up to $M(4)=168$.', {tone: 'blue'}], [7.5, '1940 to 1965: **Randolph Church** and **Morgan Ward** find the next three.', {tone: 'gold'}], [12.5, '1991: **Doug Wiedemann** finds $M(8)$ with a Cray-2.', {tone: 'green'}], [17, '2023: $M(9)$, after $32$ years.', {tone: 'red'}]], {x: 512, top: 72, w: 240, gap: 11, bottom: 374});
  }],
  /* 8 */ [23, 'A hunt since 1897', (g, s) => {
    [['Christian Jäkel', 'symmetry and matrix products', 'April 2023', C.sky, C.blue, 1.6], ['Lennart Van Hirtum’s team', 'special chips in a supercomputer', 'about 5 months of computing', C.sand, C.rust, 8]].forEach(([a, b, c, f, e, t], i) => g.fade(go(s, t, t + .5), () => { const y = 90 + i * 132; g.box(28, y, 356, 112, f, e, 8, 2.5); g.text(206, y + 26, a, 20.5, C.ink); g.text(206, y + 58, b, 18, C.soft); g.text(206, y + 86, c, 18, e); })); g.fade(go(s, 14, 14.5), () => { g.text(206, 372, 'the same 42 digits', 22, C.deep); g.tick(330, 370, 12); });
    g.say(on(s, .3), 320, 36, 'Two teams, one answer', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'In April 2023 two papers appear within days. Neither team used the other’s result.', {tone: 'blue'}], [8, 'In Paderborn the computer ran for about five months.', {tone: 'gold'}], [14, 'Both found the same number. That is a very good check!', {tone: 'green'}], [18.5, 'So what about $M(10)$?', {tone: 'red'}]], {x: 520, top: 78, w: 228, gap: 13});
  }],
  /* 9 */ [22, 'The question', (g, s) => {
    g.say(on(s, .3), 320, 42, 'What we want to know', {tone: 'big', size: 23, w: 600});
    g.say(on(s, 1.6), 320, 108, 'An **antichain** is a collection of subsets of $\\{1,2,\\dots,n\\}$. No set in it holds another.', {tone: 'blue', size: 19.5, w: 590});
    g.say(on(s, 7), 320, 196, '$M(n)$ is the number of antichains, with the empty collection.', {tone: '', size: 19.5, w: 590});
    g.say(on(s, 11.5), 320, 278, 'What is the exact value of $M(10)$? And of $M(n)$ for $n\\gt10$?', {tone: 'gold', size: 20.5, w: 590});
    g.say(on(s, 17), 320, 360, 'All of these are **open**.', {tone: 'red', size: 20, w: 400});
  }],
  /* 10 */ [24, 'What we know about M(10)', (g, s) => {
    const L = [0, 1, 2, 3, 4].map(k => span(16).filter(a => size(a) === k)), t = Math.floor(Math.max(0, s - 7) / .8), pick = MIDDLE.filter((_, i) => (t * 37 + 11) % 64 >> i & 1); L.forEach((l, k) => l.forEach((a, i) => g.fade(go(s, 1 + k * .4, 1.4 + k * .4), () => { const x = 206 + (i - (l.length - 1) / 2) * 62, y = 350 - k * 64, on = k === 2 && s > 7 && pick.includes(a); g.box(x - 28, y - 17, 56, 34, on ? C.gold : k === 2 ? C.sky : C.paper, on ? C.brown : k === 2 ? C.blue : C.line, 6, on ? 3 : 2); g.text(x, y + 1, a ? span(4).filter(q => a >> q & 1).map(q => q + 1).join('') : '∅', 18, C.ink); })));
    g.say(on(s, .3), 320, 36, 'Look at the middle layer.', {w: 610, size: 21, tone: 'bare'});
    g.stack(s, [[1.6, 'Here $n=4$, sorted by size. The middle layer has six sets of size $2$.', {tone: 'blue'}], [7, 'Sets of equal size never hold each other. So **every** choice here is fine: $2^6=64$.', {tone: 'gold'}], [13.5, 'For $n=10$ the middle layer has $252$ sets.', {tone: 'green'}], [18.5, 'So $M(10)\\ge2^{252}$, a number with $76$ digits.', {tone: 'red'}]], {x: 522, top: 72, w: 226, gap: 11});
  }],
  /* 11 */ [24, 'What we know about M(10)', (g, s) => {
    g.fade(go(s, 1.6, 2.1), () => { g.text(206, 112, 'M(10) is about', 20, C.soft); g.text(206, 158, '8.933 × 10⁷⁸', 34, C.brown); }); span(79).forEach(i => g.fade(go(s, 4 + i * .03, 4.2 + i * .03), () => { const x = 52 + (i % 20) * 16, y = 206 + Math.floor(i / 20) * 34; g.box(x - 6.5, y - 13, 13, 26, i < 4 ? C.gold : i === 78 && s > 13.5 ? C.sky : C.paper, i < 4 ? C.brown : i === 78 && s > 13.5 ? C.blue : C.line, 2, 1.3); if (i < 4) g.text(x, y + 1, '8933'[i], 16.5, C.ink); if (i === 78) g.fade(go(s, 13.5, 14), () => g.text(x, y + 1, '6', 16.5, C.blue)); }));
    g.say(on(s, .3), 320, 36, 'The first digits and the last one', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'July 2026: a preprint estimates the number from random samples. It has $79$ digits.', {tone: 'gold'}], [8, 'November 2026: another preprint finds the **rest** after division by $210$. It is $106$.', {tone: 'blue'}], [13.5, '$210$ is a multiple of $10$. So the last digit must be $6$!', {tone: 'green'}], [19, 'The $74$ digits in between are unknown.', {tone: 'red'}]], {x: 516, top: 70, w: 236, gap: 11});
  }],
  /* 12 */ [24, 'Why it is hard', (g, s) => {
    const z = 40, x0 = 130, y0 = 112, i = Math.floor(Math.max(0, s - 5) / .2); TWO.forEach((P, j) => { g.fade(go(s, 1.2, 1.6), () => { web(g, 2, x0 + j * z + z / 2, y0 - 20, 11, a => P.includes(a) ? 1 : 0, {r: 3.6, w: 1.2}); web(g, 2, x0 - 24, y0 + j * z + z / 2, 11, a => P.includes(a) ? 1 : 0, {r: 3.6, w: 1.2}); }); }); PAIRS.forEach((r, a) => r.forEach((v, b) => { const q = a * 6 + b, x = x0 + b * z, y = y0 + a * z; g.box(x, y, z - 3, z - 3, q < i ? v ? C.gold : C.paper : C.paper, q < i && v ? C.brown : C.line, 3, 1.5); if (q < i && v) g.tick(x + 18, y + 18, 7, C.deep, 3); })); g.fade(go(s, 12.5, 13), () => g.text(x0 + 118, 378, sum(PAIRS.flat()) + ' pairs fit', 21, C.brown));
    g.say(on(s, .3), 320, 36, 'How do you get from $n=2$ to $n=3$?', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'A lamp with $3$ switches is a **pair** of lamps with $2$: one for “switch $3$ down”, one for “up”.', {tone: 'blue'}], [8, 'The pair fits if the second lamp is on whenever the first is.', {tone: 'gold'}], [13, 'So test all $6\\cdot6$ pairs. $20$ of them fit: $M(3)=20$.', {tone: 'green'}], [18.5, 'For $M(10)$ you would need all pairs from $M(9)$: hopeless.', {tone: 'red'}]], {x: 518, top: 68, w: 236, gap: 10});
  }],
  /* 13 */ [22, 'Why it is hard', (g, s) => {
    g.line([[36, 350], [386, 350]], C.soft, 2.5); DIGITS.forEach((d, n) => g.fade(go(s, 1.4 + n * .7, 1.8 + n * .7), () => { const x = 42 + n * 31.5, h = d * 3.1 * go(s, 1.4 + n * .7, 2.2 + n * .7), l = n === 10; g.box(x, 350 - h, 25, h, l ? C.blush : C.gold, l ? C.red : C.brown, 2, 2); g.text(x + 12.5, 336 - h, d, 17, l ? C.red : C.ink); g.text(x + 12.5, 368, n, 17, C.soft); })); g.text(100, 84, 'number of digits', 17.5, C.soft);
    g.say(on(s, .3), 320, 36, 'From $n=5$ on, each step nearly doubles the length.', {w: 610, size: 20.5, tone: 'bare'});
    g.stack(s, [[1.6, 'The bars show how many **digits** $M(n)$ has. Not how big it is!', {tone: 'blue'}], [8, 'Clever tricks use symmetry and skip steps. Even so, $M(9)$ needed a supercomputer.', {tone: 'gold'}], [14.5, 'For $M(10)$ the same way would take far too long. New ideas are needed.', {tone: 'red'}]], {x: 522, top: 84, w: 226, gap: 16});
  }],
  /* 14 */ [20, 'Why it is hard', (g, s) => {
    const i = Math.floor(s / 1.1) % 20; web(g, 3, 206, 232, 92, a => THREE[i].includes(a) ? 1 : 0, {names: 38}); 
    g.say(on(s, .3), 320, 36, 'The problem in one picture', {tone: 'big', size: 22, w: 610});
    g.stack(s, [[1.4, 'Choose sets so that none holds another.', {tone: ''}], [4.5, 'Count the choices: $2,3,6,20,168,\\dots$', {tone: 'gold'}], [8.5, 'Known up to $n=9$.', {tone: 'green'}], [12, 'The next number, $M(10)$, is open.', {tone: 'red'}]], {x: 520, top: 86, w: 224, gap: 15});
  }]
]};
});
