#!/usr/bin/env python3
"""Checks the mathematics in the five films on the overview page (assets/films: OPAC-001, 018, 038, Other-01, 13).
check_film_maths.py does the same for the films of the other problems.

Everything here is worked out from the definitions, without using the page's own code.
Then the page's code is run in Node and compared with these answers.
"""
import json, math, subprocess
from fractions import Fraction
from collections import deque, Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
out = {}


def parts(n, m=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k):
            yield (k,)+r


# ---- OPAC-001: scores on a clock. The rule itself is compared with the Lean output kept in opac-001-viz.js.
rank = lambda x: x[0]-len(x)
for p, sizes in ((5, (4, 9, 14, 19, 24)), (7, (5, 12, 19, 26))):
    for n in sizes:
        c = Counter(rank(x) % p for x in parts(n))
        assert len(c) == p and len(set(c.values())) == 1, (n, p)     # every hour holds equally many
assert Counter(rank(x) % 5 for x in parts(9)) == {h: 6 for h in range(5)}
src = (ROOT/'assets/papers/opac-001-viz.js').read_text(encoding='utf-8')
rule = dict(w.split('>') for w in src.split("const N9='", 1)[1].split("'", 1)[0].split())
rule = {tuple(map(int, a)): tuple(map(int, b)) for a, b in rule.items()}
assert set(rule) == set(rule.values()) == set(parts(9))
circles = set()
for x in rule:
    ring = [x]
    while rule[ring[-1]] != x: ring.append(rule[ring[-1]])
    assert len(ring) == 5 and all(rank(rule[y]) % 5 == (rank(y)+1) % 5 for y in ring)
    circles.add(frozenset(ring))
assert len(circles) == 6
print('scores: 30 shapes, 6 in each hour, 6 circles of 5; equal shares also for 4, 14, 19, 24 and, with seven hours, 5, 12, 19, 26')
out['rule'] = [[list(a), list(b)] for a, b in rule.items()]


# ---- Minus signs: the character table by the Murnaghan-Nakayama rule on beta numbers.
@lru_cache(None)
def chi(l, mu):
    if not mu:
        return 1
    k, L = mu[0], len(l)
    b = [l[i]+L-1-i for i in range(L)]; S = set(b); t = 0
    for x in b:
        if x-k >= 0 and x-k not in S:
            nb = sorted((S-{x}) | {x-k}, reverse=True)
            t += (-1)**sum(x-k < y < x for y in b)*chi(tuple(v for v in (nb[i]-(L-1-i) for i in range(L)) if v), mu[1:])
    return t

def z(mu):
    r = 1
    for k, m in Counter(mu).items():
        r *= k**m
        for i in range(2, m+1): r *= i
    return r

out['rows'] = {}
for n in (4, 5, 7):
    P = list(parts(n)); f = 1
    for i in range(2, n+1): f *= i
    for a in P:                                               # rows of a character table are orthonormal
        for b in P:
            assert sum(chi(a, m)*chi(b, m)*(f//z(m)) for m in P) == (f if a == b else 0)
    neg = {l: sum(chi(l, m) < 0 for m in P) for l in P}
    best, column = max(neg.values()), neg[(1,)*n]
    assert best == column
    ties = [l for l in P if neg[l] == best and l != (1,)*n]
    print(f'n={n}: {len(P)} columns, single column has {column} minus signs, ties {ties}')
    out['rows'][n] = {'-'.join(map(str, l)): [chi(l, m) for m in P] for l in P}


# Where the numbers come from: peel strips off the edge, straight from the definition. A strip is connected, holds no
# 2 x 2 block and leaves a proper shape. It counts +1 or -1 by its number of rows; signs multiply, ways add.
cells = lambda s: {(i, j) for i, v in enumerate(s) for j in range(v)}
@lru_cache(None)
def strips(s, k):
    found = []
    for t in parts(sum(s)-k):
        if len(t) > len(s) or any(a > b for a, b in zip(t, s)): continue
        d = cells(s)-cells(t); todo = [min(d)]; seen = set(todo)
        while todo:
            i, j = todo.pop()
            for q in {(i+1, j), (i-1, j), (i, j+1), (i, j-1)} & d - seen: seen.add(q); todo.append(q)
        if seen == d and not any({(i, j), (i+1, j), (i, j+1), (i+1, j+1)} <= d for i, j in d):
            found.append((t, sorted(d), (-1)**(len({i for i, _ in d})-1)))
    return found
def ways(s, mu): return [[(d, g)]+w for t, d, g in strips(s, mu[0]) for w in ways(t, mu[1:])] if mu else [[]]
value = lambda s, mu: sum(math.prod(g for _, g in w) for w in ways(s, mu))
for n in range(1, 8):
    for s in parts(n):
        for mu in parts(n): assert value(s, mu) == value(s, mu[::-1]) == chi(s, mu)      # in either order of the strips
assert [value((2, 1), m) for m in ((1, 1, 1), (2, 1), (3,))] == [2, 0, -1] and len(ways((2, 1), (1, 1, 1))) == 2 and not strips((2, 1), 2)
assert [math.prod(g for _, g in w) for w in ways((4, 3), (3, 2, 2))].count(-1) == 2 and value((4, 3), (3, 2, 2)) == -1
for n in range(1, 41): assert 2*sum((n-len(m)) % 2 for m in parts(n)) <= len(list(parts(n)))    # the single column: at most half are -1
print('peeling strips gives the same table as the bead rule for 1 to 7 squares; examples 2, 0, -1 and -1')
out['ways'] = [['-'.join(map(str, s)), list(m), sorted([[[list(c) for c in d], g] for d, g in w] for w in ways(s, m))] for n in (3, 7) for s in parts(n) for m in parts(n)]


# Share of the ways to split 1,000 squares that hold 1 to 20 ones, and the limit of the paper.
N = 1000; cnt = [1]+[0]*N
for k in range(1, N+1):
    for m in range(k, N+1): cnt[m] += cnt[m-k]
stop = round(16/25*N**.5); share = Fraction(cnt[N-1]-cnt[N-stop-1], cnt[N])
theta = 1-math.exp(-16*math.pi/(25*math.sqrt(6)))
assert stop == 20 and Fraction(1, 2) < share and int(theta*1e4) == 5599
print(f'ones: 1 to {stop} ones is {float(share):.4%} of the ways to split 1,000; in the limit {theta:.4%}')
out['ones'] = [stop, float(share), theta]


# ---- Paper folds: true mountain and valley creases, and flip distances by exhaustive search.
def nbrs(m, n, i, j):
    return [(a, b) for a, b in ((i-1, j), (i+1, j), (i, j-1), (i, j+1)) if 0 <= a < m and 0 <= b < n]

def creases(h, m, n):
    """+1 mountain, -1 valley. Side creases in even rows are read the other way round."""
    v = {('v', i, j): (h[i, j+1]-h[i, j])*(-1 if i % 2 == 0 else 1) for i in range(m) for j in range(n-1)}
    v.update({('h', i, j): h[i+1, j]-h[i, j] for i in range(m-1) for j in range(n)})
    return v

def foldable(c, m, n):
    """Kawasaki holds for the drawing. Maekawa: three of one kind and one of the other. The two equal sharp
    corners also need creases that are not all alike. The sharp side is on the left below even rows."""
    for i in range(m-1):
        for j in range(n-1):
            t, b, l, r = c['v', i, j], c['v', i+1, j], c['h', i, j], c['h', i, j+1]
            if abs(t+b+l+r) != 2: return False
            side = l if i % 2 == 0 else r
            if t == b == side: return False
    return True

def heights(m, n):
    cells = [(i, j) for i in range(m) for j in range(n)]
    def go(k, h):
        if k == len(cells): yield dict(h); return
        i, j = cells[k]
        for s in (-1, 1):
            v = (h[i, j-1] if j else h[i-1, j])+s
            if all(abs(v-h[q]) == 1 for q in nbrs(m, n, i, j) if q in h):
                h[i, j] = v; yield from go(k+1, h); del h[i, j]
    yield from go(1, {(0, 0): 0})

for m, n in ((2, 2), (2, 3), (3, 3)):
    H = list(heights(m, n)); keys = sorted(creases(H[0], m, n))
    A = {tuple(creases(h, m, n)[k] for k in keys) for h in H}
    B = {s for s in product((-1, 1), repeat=len(keys)) if foldable(dict(zip(keys, s)), m, n)}
    assert A == B and len(A) == len(H)                        # exactly the foldable crease patterns
    print(f'{m} x {n}: {len(A)} foldable patterns')

out['folds'] = {}
for m, n in ((2, 3), (3, 3), (3, 4)):
    cells = [(i, j) for i in range(m) for j in range(n)]; ix = {c: k for k, c in enumerate(cells)}
    N = [[ix[q] for q in nbrs(m, n, *c)] for c in cells]
    norm = lambda h: tuple(v-h[0] for v in h)
    def dists(s):
        D, todo = {s: 0}, deque([s])
        while todo:
            h = todo.popleft()
            for k in range(len(h)):
                d = {h[q]-h[k] for q in N[k]}
                if len(d) == 1:
                    g = list(h); g[k] += 2*d.pop(); g = norm(g)
                    if g not in D: D[g] = D[h]+1; todo.append(g)
        return D
    start, goal = norm([-(i+j) for i, j in cells]), norm([i+j for i, j in cells])
    D = dists(start); widest = max(max(dists(s).values()) for s in D) if m*n <= 9 else None
    r, s = sorted((m, n)); eps = (m+n) % 2
    formula = r*(3*s*s+r*r-4+3*eps)//12
    assert D[goal] == formula and widest in (None, formula)
    print(f'{m} x {n}: {len(D)} folds, {D[goal]} flips between start and goal, widest gap found {widest}, theorem {formula}')
    E = dists(goal)
    out['folds'][f'{m}x{n}'] = [[list(h), E[h]] for h in list(D)[:4000]]


spread = lambda m, n: min(sum(abs(i+j-K) for i in range(m) for j in range(n)) for K in range(m+n))
far = lambda m, n: min(m, n)*(3*max(m, n)**2+min(m, n)**2-4+3*((m+n) % 2))//12
assert all(spread(m, n) == far(m, n) for m in range(2, 13) for n in range(2, 13)) and far(10, 10) == 330
# The flood: new tiles reached from every choice of 6 tiles on a 5 x 5 sheet.
G = [sum(1 << 5*a+b for a, b in nbrs(5, 5, i, j)) for i in range(5) for j in range(5)]
def new(cells):
    s = r = 0
    for c in cells: s |= 1 << c; r |= G[c]
    return bin(r & ~s).count('1')
fewest = min(map(new, combinations(range(25), 6)))
assert new([0, 1, 2, 5, 6, 10]) == 4 == fewest and new([0, 1, 2, 5, 6, 7]) == 5
print('flood: 6 tiles always reach at least', fewest, 'new ones; the staircase reaches 4 and the block 5')


# ---- Sunflowers: a set takes one thing from each of three columns.
W = [frozenset(enumerate(w)) for w in product(range(3), repeat=3)]
for t in combinations(range(27), 3):
    a, b, c = (W[i] for i in t); columns = [len({dict(W[i])[r] for i in t}) for r in range(3)]
    assert (a & b == a & c == b & c) == (2 not in columns)      # all the same or all different in every column
rainbow = sum(len(set(c)) == 3 for c in product(range(3), repeat=3))
assert Fraction(rainbow, 27) == Fraction(2, 9)                  # so some colouring keeps at least 2 in every 9
out['old'] = [math.factorial(k)*2**k for k in range(1, 10)]
print('sunflowers: the column test is right for all', math.comb(27, 3), 'trios; 1960 limits', out['old'][:5])

# ---- OPAC-018: arrows in exact numbers, as combinations of two starting arrows a and b with the given products.
def arrows(aa, bb, ab):
    ip = lambda v, w: v[0]*w[0]*aa+v[1]*w[1]*bb+(v[0]*w[1]+v[1]*w[0])*ab
    def mirror(v, m):
        c = 2*ip(v, m)/ip(m, m); return (v[0]-c*m[0], v[1]-c*m[1])
    S = {(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))}
    while True:
        more = {mirror(v, m) for v in S for m in S}-S
        if not more: return S, ip
        S |= more
kappa = {}
for name, g, count in (('A2', (1, 1, Fraction(-1, 2)), 6), ('B2', (1, 2, -1), 8), ('G2', (1, 3, Fraction(-3, 2)), 12)):
    S, ip = arrows(*map(Fraction, g)); assert len(S) == count
    top = Fraction(0)
    for v in S:                                                # v spans the line, w casts the shadow
        for w in S:
            stretch, steps, doubled = abs(ip(v, w)/ip(v, v)), abs(2*ip(v, w)/ip(w, w)), 2*ip(v, w)**2/ip(v, v)/ip(w, w)
            assert steps.denominator == 1 and stretch*steps == doubled <= 2
            if v not in (w, (-w[0], -w[1])): assert steps in (0, 1, 2, 3) and doubled < 2 and stretch <= max(doubled, 0); top = max(top, stretch)
    kappa[name] = max(top, Fraction(1))
assert kappa == {'A2': 1, 'B2': 1, 'G2': Fraction(3, 2)}
# E8 from its diagram: take out one simple arrow, and cast its shadow on the slice of the other seven.
edges8 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7)}
C8 = [[2 if i == j else -((i, j) in edges8 or (j, i) in edges8) for j in range(8)] for i in range(8)]
ip8 = lambda v, w: sum(v[i]*C8[i][j]*w[j] for i in range(8) for j in range(8) if C8[i][j])
unit = lambda i: tuple(int(i == j) for j in range(8))
E = {unit(i) for i in range(8)}; new_roots = set(E)
while new_roots:
    new_roots = {tuple(x-(ip8(v, unit(i)) if j == i else 0) for j, x in enumerate(v)) for v in new_roots for i in range(8)}-E; E |= new_roots
assert len(E) == 240
def solve(M, y):
    M = [[Fraction(x) for x in r]+[Fraction(b)] for r, b in zip(M, y)]; n = len(M)
    for i in range(n):
        k = next(k for k in range(i, n) if M[k][i]); M[i], M[k] = M[k], M[i]; M[i] = [x/M[i][i] for x in M[i]]
        for k in range(n):
            if k != i and M[k][i]: M[k] = [x-M[k][i]*z for x, z in zip(M[k], M[i])]
    return [r[-1] for r in M]
best8 = []
for j in range(8):
    I = [i for i in range(8) if i != j]; c = dict(zip(I, solve([[C8[a][b] for b in I] for a in I], [-C8[a][j] for a in I])))
    parts8, left = [], set(I)                                  # c: minus the shadow, in the seven simple arrows
    while left:
        part = {min(left)}
        while (grow := {b for b in left for a in part if C8[a][b]}-part): part |= grow
        parts8.append(part); left -= part
    f = {}
    for part in parts8:
        high = max((r for r in E if all(r[i] == 0 for i in range(8) if i not in part)), key=sum); k = max(part, key=lambda i: c[i]/high[i]); f[k] = Fraction(1, high[k])
    assert max(sum(r[k]*v for k, v in f.items()) for r in E if r[j] == 0) == 1      # so the slice's own shape lies on one side
    best8.append(sum(c[k]*v for k, v in f.items()))
assert max(best8) == Fraction(59, 30) < 2
print('shadows: 6, 8 and 12 arrows need', *(str(v) for v in kappa.values()), '; E8 with 240 arrows needs', max(best8))
out['e8'] = float(Fraction(59, 30)); q = math.sqrt(3)/2
out['sets'] = [sorted([round(float(x)-float(y)*k/2, 6)+0.0, round(float(y)*q, 6)+0.0] for x, y in arrows(*map(Fraction, g))[0]) for k, g in ((1, (1, 1, Fraction(-1, 2))), (3, (1, 3, Fraction(-3, 2))))]

# ---- The page's own code gives the same answers.
js = r'''
const fs=require('fs'),vm=require('vm');const window={},page=vm.createContext({window}),read=f=>vm.runInContext(fs.readFileSync(process.argv[1]+f+'.js','utf8'),page);read('kit');page.films=window.films;
const five=['opac-001','opac-038','other-01','other-13','opac-018'];five.forEach(read);
const L=Object.assign({},...five.map(id=>window.films.FILMS[id].logic)),T=JSON.parse(fs.readFileSync(0,'utf8')),same=(a,b,m)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(m+' '+JSON.stringify([a,b]).slice(0,300));k++};let k=0;
const rule=new Map(T.rule.map(([a,b])=>[String(a),b]));for(const c of L.CIRCLES)c.forEach((s,i)=>{same(c[(i+1)%5],rule.get(String(s)),'circle');same(L.hour(c[(i+1)%5]),(L.hour(s)+1)%5,'hour')});same(new Set(L.CIRCLES.flat().map(String)).size,30,'shapes');
for(const n in T.rows)for(const s in T.rows[n])same(L.partitions(+n).map(m=>L.character(s.split('-').map(Number),m)),T.rows[n][s],'row '+s);
for(const [s,m,w] of T.ways){const mine=L.peels(s.split('-').map(Number),m);same(mine.map(x=>x.map(q=>[q.cells.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]),q.sign])).map(x=>JSON.stringify(x)).sort(),w.map(x=>JSON.stringify(x)).sort(),'ways '+s+' '+m);same(mine.reduce((a,x)=>a+L.signOf(x),0),L.character(s.split('-').map(Number),m),'peeling '+s)}
same(L.ENTRY,[2,0,-1],'small row');same(L.EXAMPLE.ways.map(L.signOf).sort(),[-1,-1,1],'example');same(L.TABLE,L.partitions(7).map(s=>T.rows[7][s.join('-')].slice().reverse()),'table on screen');
same(L.LIMIT(1000),T.ones[0],'limit');const o=L.onesShare(1000,20).slice(1).reduce((a,b)=>a+b);if(Math.abs(o-T.ones[1])>1e-9||Math.abs(L.THETA-T.ones[2])>1e-12)throw Error('ones '+o);
for(const s in T.folds){const [m,n]=s.split('x').map(Number);for(const [h,d] of T.folds[s])same(L.flipsLeft(Array.from({length:m},(_,i)=>h.slice(i*n,i*n+n))),d,'fold '+s);same(L.insideOut(m,n).length,L.farthest(m,n),'plan '+s)}
same([L.farthest(3,3),L.farthest(3,4),L.farthest(10,10)],[8,14,330],'answers');same([L.reached(L.STAIRS).length,L.reached(L.BLOCK).length],[4,5],'flood');
same(L.after(3,3,L.PLAN),[[4,5,6],[5,6,7],[6,7,8]].map(r=>r.map(v=>v+L.after(3,3,L.PLAN)[0][0]-4)),'inside out');
same(T.old.map((_,i)=>L.oldLimit(i+1)),T.old,'1960');same(L.COLOURING.filter(c=>new Set(c).size===3).length,2,'colouring');
const near=(a,b,m)=>{if(!(Math.abs(a-b)<1e-9))throw Error(m+' '+a+' '+b);k++};
[L.SMALL_SET,L.BIG_SET].forEach((S,i)=>same(S.map(x=>x.v.map(v=>Math.round(v*1e6)/1e6+0)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),T.sets[i],'arrows '+i));
for(const S of [L.SMALL_SET,L.BIG_SET])for(const x of S)if(x.from){const v=L.flip(x.from,x.mirror);near(v[0],x.v[0],'flip');near(v[1],x.v[1],'flip')}
[[1.5,1,1.5],[.5,2,1],[.5,3,1.5]].forEach((r,i)=>{const c=L.CASES[i];near(L.stretchOf(...c),r[0],'stretch');near(L.stepsOf(...c),r[1],'steps');near(L.doubled(...c),r[2],'doubled');const f=L.flip(...c);near(f[0]+r[1]*c[1][0],c[0][0],'whole steps');near(f[1]+r[1]*c[1][1],c[0][1],'whole steps')});
near(Math.max(...L.BIG_SET.map(x=>L.stretchOf([1,0],x.v))),1.5,'longest shadow');near(L.size(L.BETA)**2,3,'length');near(L.E8,T.e8,'E8');
console.log('page code agrees in '+k+' comparisons');
'''
r = subprocess.run(['node', '-e', js, str(ROOT/'assets/films')+'/'], input=json.dumps(out), text=True, capture_output=True)
print(r.stdout, r.stderr[-900:]); assert r.returncode == 0
