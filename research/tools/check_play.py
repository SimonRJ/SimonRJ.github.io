#!/usr/bin/env python3
"""Checks the mathematics behind the activities on the overview page (assets/play.js).

Everything here is worked out from the definitions, without using the page's own code.
Then the page's code is run in Node and compared with these answers.
"""
import json, subprocess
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


# ---- Rank clock: hooks with n squares, a of them along the row and n-1-a down the column.
def clock(n, p, start):
    P = list(parts(n))
    c = Counter((x[0]-len(x)) % p for x in P)
    assert len(c) == p and len(set(c.values())) == 1          # the hours really are shared equally
    hour = [((a+1)-(n-a)) % p for a in range(n)]
    assert hour[start] == 0
    # shortest walk: one square at a time, collecting hours 1, 2, ..., p-1 in order, then home
    seen, todo, goals = {(start, 0): 0}, deque([(start, 0)]), None
    while todo:
        a, got = s = todo.popleft()
        if got == p:
            goals = seen[s]; break
        for b in (a-1, a+1):
            if 0 <= b < n:
                g = got+1 if (hour[b] == got+1 or got == p-1 and b == start) else got
                if (b, g) not in seen:
                    seen[b, g] = seen[s]+1; todo.append((b, g))
    # every way of always stopping at the nearest right hour
    ends = Counter()
    def walk(a, k, total):
        if k == p:
            ends[a, total] += 1; return
        for d in (-1, 1):
            b = a
            while 0 <= b+d < n:
                b += d
                if hour[b] == (k+1) % p:
                    walk(b, k+1, total+abs(b-a)); break
    walk(start, 0, 0)
    return len(P), len(P)//p, goals, dict(ends)

print('clock 5:', clock(9, 5, 4)); print('clock 7:', clock(12, 7, 2))
assert clock(9, 5, 4)[2] == 12 and set(clock(9, 5, 4)[3]) == {(4, 12)}   # always home, always 12
assert clock(12, 7, 2)[2] == 24
out['clock'] = {'5': clock(9, 5, 4)[2], '7': clock(12, 7, 2)[2]}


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


# ---- Sunflowers: a set takes one dot from each of three rows of three.
W = [frozenset((r, c) for r, c in enumerate(w)) for w in product(range(3), repeat=3)]
def sunflower(a, b, c): return a & b == a & c == b & c
bad = [t for t in combinations(range(27), 3) if sunflower(*(W[i] for i in t))]
through = [[[x for x in t if x != i] for t in bad if i in t] for i in range(27)]
def free(k, S): return all(not (a in S and b in S) for a, b in through[k])
best, example, small = 0, None, 99
def grow(k, S):
    global best, example
    if len(S) > best: best, example = len(S), sorted(S)
    if len(S)+27-k <= best: return
    for i in range(k, 27):
        if len(S)+27-i <= best: return
        if free(i, S): S.add(i); grow(i+1, S); S.remove(i)
grow(0, set())
two = [i for i, w in enumerate(product(range(3), repeat=3)) if 2 not in w]
assert best == 9 and len(two) == 8 and all(not set(t) <= set(two) for t in bad)
print(f'sunflowers: {len(bad)} trios of 27 sets, largest family without one has {best}, for example {example}; two dots a row gives {len(two)}')
out['sunflower'] = [list(t) for t in bad]

# ---- The page's own code gives the same answers.
js = r'''
const fs=require('fs'),vm=require('vm');const window={};vm.runInNewContext(fs.readFileSync(process.argv[1],'utf8'),{window});
const L=window.playground.logic,T=JSON.parse(fs.readFileSync(0,'utf8')),same=(a,b,m)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(m+' '+JSON.stringify([a,b]).slice(0,300))};let k=0;
for(const [p,v] of Object.entries(T.clock)){same(L.clocks[p].fewest,v,'clock');k++}
for(const n in T.rows)for(const s in T.rows[n]){same(L.partitions(+n).map(m=>L.character(s.split('-').map(Number),m)),T.rows[n][s],'row '+s);k++}
for(const s in T.folds){const [m,n]=s.split('x').map(Number);for(const [h,d] of T.folds[s]){same(L.flipsLeft(Array.from({length:m},(_,i)=>h.slice(i*n,i*n+n))),d,'fold '+s);k++}}
const bad=new Set(T.sunflower.map(String));for(let a=0;a<27;a++)for(let b=a+1;b<27;b++)for(let c=b+1;c<27;c++){same(L.sunflower(a,b,c),bad.has(String([a,b,c])),'trio');k++}
console.log('page code agrees in '+k+' comparisons');
'''
if (ROOT/'assets/play.js').exists():
    r = subprocess.run(['node', '-e', js, str(ROOT/'assets/play.js')], input=json.dumps(out), text=True, capture_output=True)
    print(r.stdout, r.stderr[-900:]); assert r.returncode == 0
