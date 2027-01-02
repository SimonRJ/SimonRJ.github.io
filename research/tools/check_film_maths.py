#!/usr/bin/env python3
"""Checks the numbers and pictures in the films (assets/films).

Each film hands out the facts that it shows. For every one of them, this file works out the answer again
from the definitions, in its own way, and compares. Usage: check_film_maths.py [id ...]
The first five films (OPAC-001, 018, 038, Other-01, 13) have their own check, check_play.py.
"""
import json, math, multiprocessing, subprocess, sys
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
CHECKS = {}
def check(name):
    return lambda f: CHECKS.setdefault(name, f)

def parts(n, m=None):
    if n == 0: yield (); return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k): yield (k,)+r

# ---------------------------------------------------------------- OPAC
def chip_games(n, r):
    """All endings of the labelled chip game, with the times that each spot is used."""
    start = (0,)*n; seen = {start: ()}; todo = [start]; ends = {}
    while todo:
        c = todo.pop(); sites = defaultdict(list); stuck = True
        for i, p in enumerate(c): sites[p].append(i)
        for p, cs in sites.items():
            for pick in combinations(cs, r):
                stuck = False; d = list(c)
                for q, i in enumerate(pick): d[i] += (q-1) if r == 3 else (-1 if q < 2 else 1)
                d = tuple(d); used = tuple(sorted((Counter(dict(seen[c]))+Counter([p])).items()))
                if d in seen: assert seen[d] == used
                else: seen[d] = used; todo.append(d)
        if stuck: ends[c] = seen[c]
    return ends
def replay(n, moves, r=3):
    c = [0]*n
    for m in moves:
        m = [x-1 for x in m]; assert len({c[i] for i in m}) == 1 and m == sorted(m) and len(m) == r
        for q, i in enumerate(m): c[i] += (q-1) if r == 3 else (-1 if q < 2 else 1)
    assert max(Counter(c).values()) < r
    return c

@check('opac-006')
def _(f):
    seven, five = chip_games(7, 3), chip_games(5, 3)
    assert len(seven) == 1 and len(five) == 3
    end, used = next(iter(seven.items())); assert list(end) == sorted(end)
    assert [Counter(end)[p] for p in range(-2, 3)] == f['count'] == [1, 2, 1, 2, 1]
    for g in f['fires']: assert {int(k): v for k, v in g.items()} == dict(used) == {-1: 1, 0: 4, 1: 1}
    for (n, moves), e in zip(f['games'], f['ends']): assert replay(n, moves) == e
    assert f['ends'][0] == f['ends'][1] == list(end) and tuple(f['ends'][2]) in five and f['ends'][2][2] > f['ends'][2][3]
    assert f['ends'][3] == sorted(f['ends'][3]) and len(f['ends'][3]) == 11

# ---------------------------------------------------------------- Other
@check('other-08')
def _(f):
    v = [Fraction(x) for x in f['speed']]; assert v == [1, 2, 4]
    for speed, t, near in f['lonely']:
        t = Fraction(t).limit_denominator(100); d = [abs(((speed-w)*t+Fraction(1, 2)) % 1-Fraction(1, 2)) for w in v if w != speed]
        assert min(d) >= Fraction(1, 3) and abs(float(min(d))-near) < 1e-9
    assert [Fraction(t).limit_denominator(100) for _, t, _ in f['lonely']] == [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]

@check('other-17')
def _(f):
    one = lambda n, k, red: sum(len({red(a, b) for a, b in combinations(d, 2)}) == 1 for d in combinations(range(n), k))
    assert f['five'] == one(5, 3, lambda a, b: (b-a) in (1, 4)) == 0
    square = {x*x % 17 for x in range(1, 17)}
    assert f['seventeen'] == one(17, 4, lambda a, b: (b-a) % 17 in square) == 0
    six = list(combinations(range(6), 2))                               # all 32,768 ways to colour the lines between 6 dots
    tri = [sum(1 << six.index(e) for e in combinations(t, 2)) for t in combinations(range(6), 3)]
    assert all(any(c & t in (0, t) for t in tri) for c in range(1 << 15))
    assert f['lines'] == 10 and f['lines43'] == 43*42//2 == 903 and f['digits'] == len(str(2**903)) == 272

def heights(m, n):
    """All number patterns on an m x n sheet with 0 in the first corner, built cell by cell."""
    found = [{(0, 0): 0}]
    for c in list(product(range(m), range(n)))[1:]:
        i, j = c; found = [{**h, c: v} for h in found for v in {h[q]+d for q in [(i-1, j), (i, j-1)] if q in h for d in (-1, 1)} if all(abs(v-h[q]) == 1 for q in [(i-1, j), (i, j-1)] if q in h)]
    return found
def flips(h):
    near = lambda i, j: [h[q] for q in ((i-1, j), (i+1, j), (i, j-1), (i, j+1)) if q in h]
    return sum(max(near(*c)) < v or min(near(*c)) > v for c, v in h.items())

@check('other-02')
def _(f):
    h = {(i, j): v for i, r in enumerate(f['heights']) for j, v in enumerate(r)}
    assert all(abs(h[a]-h[b]) == 1 for a in h for b in h if abs(a[0]-b[0])+abs(a[1]-b[1]) == 1) and flips(h) == f['degree'] == 8
    assert {int(k): v for k, v in f['small'].items()} == Counter(map(flips, heights(3, 3))) and sum(f['small'].values()) == 82
    for m, n, v in f['by3']: assert v == Counter(map(flips, heights(m, n)))[3] == 4*(m+n-4)
    for a, b in f['curve']: assert abs(a-b) < 1e-9

def chi(l, mu):
    """A character of the symmetric group, straight from the definition with strips."""
    if not mu: return 1
    t = 0; L = len(l); b = [v+L-1-i for i, v in enumerate(l)]
    for x in b:
        if x >= mu[0] and x-mu[0] not in b:
            c = sorted([y for y in b if y != x]+[x-mu[0]], reverse=True)
            t += (-1)**sum(x-mu[0] < y < x for y in b)*chi(tuple(v for v in (y-(L-1-i) for i, y in enumerate(c)) if v), mu[1:])
    return t
def hooks(l): return [v-j+sum(w > j for w in l)-i-1 for i, v in enumerate(l) for j in range(v)]
def ways(n, ok=lambda k: True):
    a = [1]+[0]*n
    for k in range(1, n+1):
        if ok(k):
            for i in range(k, n+1): a[i] += a[i-k]
    return a[n]

@check('other-03')
def _(f):
    P = list(parts(4)); assert f['table'] == [[chi(l, tuple(m)) for m in f['cols']] for l in P] and sorted(map(tuple, f['cols'])) == sorted(P)
    assert max(sum(v < 0 for v in r) for r in f['table']) == 2 and max(sum(v == 0 for v in r) for r in f['table']) == 2 == sum(v == 0 for v in f['table'][P.index((2, 2))])
    assert f['ways'] == [1, 1] and chi((2, 2), (2, 2)) == 2 and chi((2, 2), (4,)) == 0
    core = tuple(f['core']); assert all(h % 4 for h in hooks(core)) and all(chi(core, m) == 0 for m in parts(6) if any(k % 4 == 0 for k in m))
    for n in range(4, 31): assert any(all(h % 4 for h in hooks(l)) for l in parts(n))      # a shape with no strip of 4 for every size
    for n, v in f['with4']: assert abs(v-(1-ways(n, lambda k: k % 4)/ways(n))) < 1e-12
    assert abs(f['limit']-(1-math.exp(-16*math.pi/(25*math.sqrt(6))))) < 1e-12 and int(f['limit']*1e4) == 5599
    def sign_of(L, a):        # the entry's sign is that of h_(L-1) at the pair of mirror points times h_(L-3) at three points above and three below
        w = [complex(math.cos(a), math.sin(a)), complex(math.cos(a), -math.sin(a))]
        def h(d, pts):
            c = [1]+[0]*d
            for z in pts:
                for i in range(1, d+1): c[i] += z*c[i-1]
            return c[d].real
        return h(L-1, w)*h(L-3, w*3)
    for L, v in f['waves']: assert abs(v-sum(sign_of(L, (i+.5)*math.pi/300) < 0 for i in range(300))/300) < 1e-9

@check('other-04')
def _(f):
    assert f['entry'] == [chi((3, 1), tuple(m)) for m in f['cols']] == [k-1 for k in f['ones']] and f['ones'] == [m.count(1) for m in f['cols']]
    for stop, v in f['stops']: assert abs(v-(1-ways(1000-stop-1)/ways(1000))) < 1e-9
    c, v = f['now']; assert abs(c-16*math.pi/(25*math.sqrt(6))) < 1e-12 and abs(v-(1-math.exp(-c))) < 1e-12 and round(100*f['edge'], 1) == 63.2

@check('other-05')
def _(f):
    three = [''.join(o) for o in permutations('ABC') if o.index('A') < o.index('B')]; assert sorted(f['three']) == sorted(three) == ['ABC', 'ACB', 'CAB']
    four = [''.join(o) for o in permutations('ABCD') if all(o.index(a) < o.index(b) for a, b in f['rules'])]; assert sorted(f['four']) == sorted(four) and len(four) == 5
    for x, y, n in f['pairs']: assert n == sum(o.index(x) < o.index(y) for o in four)
    assert any(Fraction(1, 3) <= Fraction(n, 5) <= Fraction(2, 3) for _, _, n in f['pairs'])

@check('other-06')
def _(f):
    F = lambda x: Fraction(str(x)); a = [[F(v) for v in r] for r in f['start']]; per = lambda m: sum(math.prod(m[i][p[i]] for i in range(len(m))) for p in permutations(range(len(m))))
    score = lambda m: math.prod(map(sum, m))+math.prod(map(sum, zip(*m)))-per(m)
    assert sum(map(sum, a)) == 2 and math.prod(map(sum, a)) == F('0.96') and per(a) == F('0.56') and score(a) == F('1.40') == (4-sum(v*v for r in a for v in r))/2
    for k, w in (('row', '0.96'), ('col', '1'), ('perm', '0.56'), ('score', '1.4'), ('half', '1.5')): assert abs(f[k]-float(w)) < 1e-12
    for n, v in zip((2, 3, 4, 5), f['best']): assert abs(v-(2-math.factorial(n)/n**n)) < 1e-12 and score([[Fraction(1, n)]*n]*n) == 2-Fraction(math.factorial(n), n**n)
    for k in range(200):                                                 # the short formula for 2 x 2 squares, at many places
        x = [Fraction((7*k*j+3*j+k) % 23+1) for j in range(1, 5)]; s = sum(x); m = [[2*x[0]/s, 2*x[1]/s], [2*x[2]/s, 2*x[3]/s]]; assert score(m) == (4-sum(v*v for r in m for v in r))/2 <= Fraction(3, 2)

@check('other-07')
def _(f):
    def full(L): return sum(len({L[i][p[i]] for i in range(len(L))}) == len(L) for p in permutations(range(len(L))))
    for L in f['squares']: assert all(sorted(r) == list(range(1, len(L)+1)) for r in L) and all(sorted(c) == list(range(1, len(L)+1)) for c in zip(*L))
    three, two, four, five = f['squares']; assert f['diag'] == [1, 3, 2] and len(set(f['anti'])) == 1 and f['full'] == [full(two), full(three), full(four), full(five)] and f['full'][0] == f['full'][2] == 0
    for L, c in ((four, f['near']), (five, f['best'])): assert len({i for i, _ in c}) == len({j for _, j in c}) == len({L[i][j] for i, j in c}) == len(c)
    assert len(f['near']) == 3 and len(f['best']) == 5

@check('other-09')
def _(f):
    def orders(w, n): return {w[i:i+n] for i in range(len(w)-n+1) if len(set(w[i:i+n])) == n}
    assert len(orders(f['short'], 3)) == 6 and len(f['short']) == 9 and len(orders(f['four'], 4)) == 24 and len(f['four']) == 33 == f['recipe'][3]
    best = {n: next(L for L in range(1, 12) if any(len(orders(''.join(w), n)) == math.factorial(n) for w in product('123'[:n], repeat=L))) for n in (1, 2, 3)}
    assert f['lengths'][:3] == [best[1], best[2], best[3]] and f['old'] == [sum(math.factorial(j) for j in range(1, n+1)) for n in range(1, 7)] and f['old'][:5] == f['lengths'][:5] == f['recipe'] and f['lengths'][5] == 872 == f['old'][5]-1

@check('other-10')
def _(f):
    def fine(o, joins):
        at = {v: i for i, v in enumerate(o)}
        for (a, b, s), (c, d, t) in combinations(joins, 2):
            if s == t:
                u, v = sorted((at[a], at[b])); x, y = sorted((at[c], at[d]))
                if u < x < v < y or x < u < y < v: return False
        return True
    strip = lambda n: [(i, i+1, i % 2) for i in range(1, n)]; four = [''.join(map(str, o)) for o in permutations(range(1, 5)) if fine(o, strip(4))]
    assert f['all'] == 24 and sorted(f['legal']) == sorted(four) and len(four) == 16 and f['bad'] not in four
    square = [''.join(map(str, o)) for o in permutations(range(1, 5)) if fine(o, [(1, 2, 'x'), (3, 4, 'x'), (1, 3, 'y'), (2, 4, 'y')])]; assert sorted(f['map']) == sorted(square) and len(square) == 8
    assert f['counts'] == [sum(fine(o, strip(n)) for o in permutations(range(1, n+1))) for n in range(1, 9)] == [1, 2, 6, 16, 50, 144, 462, 1392]

@check('other-11')
def _(f):
    flat = lambda a, b, c: (b[0]-a[0])*(c[1]-a[1]) == (c[0]-a[0])*(b[1]-a[1])
    for n, p in ((5, f['five']), (8, f['eight'])): assert len({tuple(q) for q in p}) == 2*n and all(0 <= x < n and 0 <= y < n for x, y in p) and not any(flat(*t) for t in combinations(p, 3))
    assert flat(*f['bad']) and f['done'] == [n for n in range(2, 91) if n not in (81, 83, 85, 87, 89)]

@check('other-12')
def _(f):
    sq = {k*k for k in range(1, 200)}; assert f['jump'] == [1, 25, 49, 121] and f['a'] == sum(v in sq for v in range(1, 37)) == 6 and f['b'] == sum(1+24*i in sq for i in range(36)) == 10
    for q in range(1, 200): assert max(sum(a+q*i in sq for i in range(6)) for a in range(1, 200)) <= 4                      # nobody beats 4 of 6 here
    c1 = [sum(1+i in sq for i in range(n)) for n in range(1, 37)]; c2 = [sum(1+24*i in sq for i in range(n)) for n in range(1, 37)]; assert all(max(a, b) < 1.86*math.sqrt(n) for n, a, b in zip(range(1, 37), c1, c2))
    assert f['pairs'] == [[0, 7, 1, 169], [2, 5, 49, 121]] and 1+169 == 49+121 == 170 and 32+49 == 81
    assert sorted(map(tuple, f['dots'])) == [(x, y) for x in range(1, 106) for y in range(1, 106) if x*x+y*y == f['circle']] and len(f['dots']) == 12

@check('other-14')
def _(f):
    for F, t in ((f['four'], f['times'][0]), (f['eight'], f['times'][1])):
        S = {frozenset(w) for w in F}; assert all(a | b in S for a in S for b in S) and t == [sum(l in s for s in S) for l in 'abc']
    assert f['closed'] == [True, True] and f['times'] == [[2, 3, 2], [4, 4, 4]] and [round(100*b, 1) for b in f['bounds']] == [1, 38.2, 40.4]
    for F in (c for r in range(1, 9) for c in combinations([frozenset(c) for k in range(4) for c in combinations('abc', k)], r)):  # the claim itself, for three letters
        S = set(F)
        if S != {frozenset()} and all(a | b in S for a in S for b in S): assert max(sum(l in s for s in S) for l in 'abc')*2 >= len(S)

@check('other-15')
def _(f):
    stuck = lambda E, n: min(sum(len({c[i] for i in e}) == 1 for e in E) for c in product((0, 1), repeat=n))
    assert stuck(f['tri'], 3) == f['triFew'] == 1 and stuck(f['fano'], 7) == f['few'] == 1 and f['tests'] == 128 and len({frozenset(e) for e in f['fano']}) == 7 and all(len(set(e)) == 3 for e in f['fano'])
    assert all(sum({a, b} <= set(e) for e in f['fano']) == 1 for a, b in combinations(range(7), 2)) and f['known'] == [1, 3, 7, 23]
    assert all(stuck(p, 4) == 0 for p in combinations(list(combinations(range(4), 2)), 2)) and 2*Fraction(1, 2)**5 == Fraction(1, 16)

@check('other-16')
def _(f):
    @lru_cache(None)
    def ups(n): return [0, 1] if n == 0 else [a | b << 2**(n-1) for a in ups(n-1) for b in ups(n-1) if a & ~b == 0]     # rules that never drop when a number is added
    assert [len(ups(n)) for n in range(6)] == f['first']+[7581] and len(f['two']) == 6 and f['three'] == 20 and f['list'][:5] == f['first'] and f['list'][5:] == [7581, 7828354]
    top = ups(4); below = {b: sum(a & ~b == 0 for a in top) for b in top}; above = {a: sum(a & ~b == 0 for b in top) for a in top}
    assert sum(below[a & b]*above[a | b] for a in top for b in top) == 7828354                                                # the sixth one, from the fourth
    assert len(f['ninth']) == 42 and f['ninth'] == '286386577668298411128469151667598498812366' and f['middle'] == 252 and f['least'] == len(str(2**252)) == 76

@check('other-18')
def _(f):
    def hit(c, k=3): return [[a, a+d, a+2*d] for d in range(1, len(c)) for a in range(len(c)-2*d) if c[a] == c[a+d] == c[a+2*d]]
    assert not hit(f['good']) and [1, 4, 7] in f['bad'] and sorted(f['bad']) == sorted(hit(f['bad8']))
    assert f['left'] == sum(not hit(c) for c in product((0, 1), repeat=8)) == 6 and f['nine'] == sum(not hit(c) for c in product((0, 1), repeat=9)) == 0 and f['total'] == 256 and f['w'] == [3, 9, 35, 178, 1132]

@check('other-19')
def _(f):
    walks = {((0, 0),)}; n = []
    for _k in range(9):
        walks = {w+(p,) for w in walks for p in ((w[-1][0]+a, w[-1][1]+b) for a, b in ((0, 1), (0, -1), (1, 0), (-1, 0))) if p not in w}; n.append(len(walks))
        if _k == 2: assert sum(abs(w[3][0])+abs(w[3][1]) == 1 for w in walks) == f['loops'] == 8
    assert n == f['counts'] and f['four'] == 100 and len({tuple(p) for p in f['long']}) == len(f['long']) == 21 and all(abs(a[0]-b[0])+abs(a[1]-b[1]) == 1 for a, b in zip(f['long'], f['long'][1:]))

@check('other-20')
def _(f):
    P = list(parts(4)); assert f['table'] == [[chi(l, tuple(m)) for m in f['cols']] for l in P] and sorted(map(tuple, f['cols'])) == sorted(P)
    law = lambda r: [sum(v > 0 for v in r), sum(v == 0 for v in r), sum(v < 0 for v in r)]
    assert f['rows4'] == [law(r) for r in f['table']] and f['rows4'][1] == [2, 1, 2]
    Q = list(parts(6)); T = [[chi(l, m) for m in Q] for l in Q]; assert f['rows6'] == [law(r) for r in T] and f['cols6'] == [law(c) for c in zip(*T)] and len(Q) == 11
    assert f['odd6'] == [sum(k-1 for k in m) % 2 == 1 for m in Q] and all(a == c for (a, _, c), o in zip(f['cols6'], f['odd6']) if o)

# ---------------------------------------------------------------- scores of partitions
def rank(l): return l[0]-len(l)
def crank(l):
    w = l.count(1); return sum(v > w for v in l)-w if w else l[0]
def score_counts(n, f): return {str(k): v for k, v in Counter(map(f, parts(n))).items()}
def tidy(d): return {k: v for k, v in d.items() if v}
def starts(c, run, gap=1):
    c = Counter({int(k): v for k, v in c.items()}); out = []
    while +c:
        s = min(+c); out.append(s)
        for i in range(run): assert c[s+i*gap] > 0; c[s+i*gap] -= 1
    return out
def hill(c, step=1):                                        # never up on the way out from the middle
    c = Counter({int(k): v for k, v in c.items()}); m = max(map(abs, c)); return all(c[d*k] >= c[d*(k+step)] for d in (1, -1) for k in range(m+1))

@check('opac-002')
def _(f):
    def nudge(n):
        c = Counter({int(k): v for k, v in score_counts(n, rank).items()})
        for s in (1, -1): c[s*(n-1)] -= 1; c[s*(n-2)] += 1
        return tidy({str(k): v for k, v in c.items()})
    assert f['raw'] == score_counts(9, rank) and tidy(f['fix']) == nudge(9) and [r[0] for r in f['runs']] == starts(f['fix'], 5) == [-7, -4, -2, -2, 0, 3] and hill(f['fix'])
    assert tidy(f['twelve']) == nudge(12) and f['seven'] == starts(f['twelve'], 7) and len(f['seven']) == 11
    assert tidy(f['big']) == score_counts(39, rank) and f['count'] == sum(f['big'].values()) == 31185 and all(f['big'][str(m)] >= f['big'][str(m+1)] for m in range(0, 37)) and f['show'] == [[5, 2, 1, 1], 1]
    for n in range(4, 45, 5): starts(nudge(n), 5)
    for n in range(5, 45, 7): starts(nudge(n), 7)
    assert set(Counter(int(k) % 5 for k, v in f['fix'].items() for _ in range(v)).values()) == {6}

@check('opac-003')
def _(f):
    assert tidy(f['nine']) == score_counts(9, crank) and [r[0] for r in f['runs']] == starts(f['nine'], 5, 2) == [-9, -6, -5, -3, -2, 1] and tidy(f['fourteen']) == score_counts(14, crank) and f['more'] == len(starts(f['fourteen'], 5, 2)) == 27
    assert f['five'] == [[list(l), crank(l)] for l in parts(4)] and f['show'] == [[4, 2, 1, 1, 1], -2] and tidy(f['big']) == score_counts(44, crank) and sum(f['big'].values()) == 75175
    assert hill(f['even'], 2) and hill(f['odd'], 2) and all(f['big'][str(m)] >= f['big'][str(m+1)] for m in range(0, 42))
    assert set(Counter(int(k) % 5 for k, v in f['nine'].items() for _ in range(v)).values()) == {6}
    for n in range(4, 45, 5): starts(score_counts(n, crank), 5, 2)

@check('opac-004')
def _(f):
    def move(n, t):
        c = Counter({int(k): v for k, v in score_counts(n, crank).items()})
        for s in (1, -1): c[s*n] -= 1; c[s*(n-t)] += 1
        return tidy({str(k): v for k, v in c.items()})
    for t, row in f['ways'].items(): assert all(w == ways(n) and w % int(t) == 0 for n, w in row)
    assert f['five'] == [[list(l), crank(l)] for l in parts(4)] and tidy(f['nine']) == score_counts(9, crank) and tidy(f['moved']) == move(9, 5) and f['runs'] == starts(f['moved'], 5) == [-7, -5, -3, -1, 1, 3]
    assert starts(f['six'], 11) == [-5] and tidy(f['six']) == move(6, 11) and tidy(f['twelve']) == move(12, 7) and f['sevens'] == starts(f['twelve'], 7) and len(f['sevens']) == 11 and f['big'] == 75175 and crank((2, 1, 1)) == -2 and crank((3, 1)) == 0
    for t, r in ((5, 4), (7, 5), (11, 6)):
        for n in range(r, 42, t): starts(move(n, t), t)

@check('opac-005')
def _(f):
    def look(l):
        at = [(i, j) for i, v in enumerate(l) for j in range(v)]; r = [sum((j-i) % 5 == k for i, j in at) for k in range(5)]; return sum((-1)**i*(v % 2) for i, v in enumerate(l)), r, 1+2*(r[0]-r[4])+r[1]-r[3]
    def teams(n):
        t = defaultdict(Counter)
        for l in parts(n): b, _r, c = look(l); t[str(b)][str(c)] += 1
        return {b: dict(c) for b, c in t.items()}
    b, r, c = look((4, 3, 2)); assert f['show'] == [[4, 3, 2], b, r, c] and (b, c) == (-1, 1) and f['nine'] == teams(9) and f['fourteen'] == teams(14)
    for b, s in f['runs'].items(): assert s == starts(f['nine'][b], 5)
    assert f['runs']['-1'] == [0, 0] and f['runs']['1'] == [-2, 0, 0, 2] and f['more'] == {b: len(starts(c, 5)) for b, c in f['fourteen'].items()} and {b: sum(c.values()) for b, c in f['fourteen'].items()} == {'-2': 5, '0': 110, '2': 20}
    assert f['four'] == [[list(l), 0, look(l)[2]] for l in parts(4)] and sorted(x[2] for x in f['four']) == [0, 1, 2, 3, 4]
    for n in (19, 24, 29):
        for c in teams(n).values(): starts(c, 5)

@check('opac-007')
def _(f):
    def endings(n, r):
        todo = {(0,)*n}; seen = set(); ends = set()
        while todo:
            c = todo.pop(); seen.add(c); stuck = True
            for p in set(c):
                for pick in combinations([i for i in range(n) if c[i] == p], 2*r):
                    stuck = False; d = list(c)
                    for q, i in enumerate(pick): d[i] += -1 if q < r else 1
                    if tuple(d) not in seen: todo.add(tuple(d))
            if stuck: ends.add(c)
        return ends
    for n, r, moves, end in f['games']:
        c = [0]*n
        for m in moves:
            m = [x-1 for x in m]; assert len({c[i] for i in m}) == 1 and m == sorted(m) and len(m) == 2*r
            for q, i in enumerate(m): c[i] += -1 if q < r else 1
        assert c == end and max(Counter(c).values()) < 2*r
        if n % (2*r) == 0: assert c == sorted(c) and set(Counter(c).values()) == {r}
    assert len(endings(6, 2)) == f['endings'] == 15 and endings(8, 2) == {tuple(f['games'][0][3])} and endings(4, 1) == {(-2, -1, 1, 2)} and f['games'][0][3] == f['games'][1][3] and f['games'][2][3] != f['games'][3][3]

@check('opac-008')
def _(f):
    def size(rows):                                          # rank of a matrix, by elimination with fractions
        rows = [[Fraction(v) for v in r] for r in rows]; n = 0
        for c in range(len(rows[0]) if rows else 0):
            p = next((i for i in range(n, len(rows)) if rows[i][c]), None)
            if p is None: continue
            rows[n], rows[p] = rows[p], rows[n]
            for i in range(n+1, len(rows)):
                if rows[i][c]: q = rows[i][c]/rows[n][c]; rows[i] = [a-q*b for a, b in zip(rows[i], rows[n])]
            n += 1
        return n
    for g in f['grids']:
        k, l = g['k'], g['l']; box = [t for t in product(range(l, -1, -1), repeat=k) if list(t) == sorted(t, reverse=True)]
        def times(v, r):                                     # Pieri: add r squares, at most one to each row
            out = Counter()
            for t, c in v.items():
                for rows in combinations(range(k), r):
                    u = tuple(x+(i in rows) for i, x in enumerate(t))
                    if max(u) <= l and all(a >= b for a, b in zip(u, u[1:])): out[u] += c
            return out
        assert g['size'] == [sum(sum(t) == d for t in box) for d in range(k*l+1)]
        def dims(m):
            out = []
            for d in range(k*l+1):
                basis = [t for t in box if sum(t) == d]; rows = []
                for p in parts(d):
                    if not p or p[0] <= m:
                        v = Counter({(0,)*k: 1})
                        for r in p: v = times(v, r)
                        rows.append([v[t] for t in basis])
                out.append(size(rows))
            return out
        d = [dims(m) for m in range(k+1)]; assert g['layers'] == [[a-b for a, b in zip(d[m], d[m-1])] for m in range(1, k+1)] and d[k] == g['size'] and d[0] == [1]+[0]*(k*l)
    assert [sum(g['size']) for g in f['grids']] == [6, 10, 20]

def schur(shape, n):
    """The Schur polynomial in n letters, from fillings that never fall along a row and rise down a column."""
    cells = [(i, j) for i, v in enumerate(shape) for j in range(v)]; out = Counter()
    def put(k, t):
        if k == len(cells): e = [0]*n; [e.__setitem__(v, e[v]+1) for v in t.values()]; out[tuple(e)] += 1; return
        i, j = cells[k]
        for v in range(max(t.get((i, j-1), 0), t.get((i-1, j), -1)+1), n): t[i, j] = v; put(k+1, t); del t[i, j]
    put(0, {}); return out
def poly_times(a, b):
    out = Counter()
    for x, c in a.items():
        for y, d in b.items(): out[tuple(p+q for p, q in zip(x, y))] += c*d
    return out
def in_shapes(p, n):
    """Write a symmetric polynomial with Schur polynomials."""
    p = Counter(p); out = Counter()
    while +p or any(p.values()):
        top = max(k for k, v in p.items() if v); c = p[top]; s = tuple(v for v in top if v); out[s] += c
        for k, v in schur(s, n).items(): p[k] -= c*v
    return out
def product_of(name, n):
    p = Counter({(0,)*n: 1})
    for t in name.split('×'): p = poly_times(p, schur(tuple(map(int, t)), n))
    return in_shapes(p, n)

@check('opac-009')
def _(f):
    h = f['numbers']; assert h[:4] == [1, 2, 4, 8] and all(b == 2*a for a, b in zip(h, h[1:])) and f['zero'] == h[2]*h[1]-h[3]*h[0] == 0 and all(v >= 0 for _, v in f['values'])
    assert schur((2,), 2) == Counter({(2, 0): 1, (1, 1): 1, (0, 2): 1}) and schur((1, 1), 2) == Counter({(1, 1): 1}) and product_of('1×1', 2) == Counter({(2,): 1, (1, 1): 1})
    assert product_of('2×1', 3)-schur((), 3) and product_of('2×1', 3) == Counter({(3,): 1, (2, 1): 1})                      # so 21 = 2×1 − 3
    assert f['cross'] == [[4, 2], [3, 1]] and f['crossed'] == [True, False, False]

@check('opac-010')
def _(f):
    three = [(3,), (2, 1), (1, 1, 1)]
    for name, v in f['products']: assert [product_of(name, 4)[s] for s in three] == v
    keys = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]; vec = lambda name: [product_of(name, 4)[k] for k in keys]; top = f['four']['top']
    assert [vec(t) for t in top] == [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 1, 1]]
    def every(n, low=(9,)):                                  # all products of shapes with at most three rows
        if n == 0: yield (); return
        for k in range(1, n+1):
            for s in parts(k):
                if len(s) <= 3 and (len(s), s) <= low:
                    for r in every(n-k, (len(s), s)): yield (s,)+r
    seen = 0
    for p in every(4): v = vec('×'.join(''.join(map(str, s)) for s in p)); assert v[3] >= v[4] >= 0 and min(v) >= 0; seen += 1   # each is a mix of the five corners
    assert seen > 10 and f['terms'] == [2, 6]
    for name, m in f['four']['inside']: assert vec(name) == [sum(c*vec(t)[i] for t, c in m.items()) for i in range(5)]

# ---------------------------------------------------------------- shuffles, drops and tableaux
def falls(w): return [i+1 for i in range(len(w)-1) if w[i] > w[i+1]]
def ring_falls(w): return [i+1 for i in range(len(w)) if w[i] > w[(i+1) % len(w)]]
def undo(w): return [w.index(i+1)+1 for i in range(len(w))]
def loops(w):
    left = set(range(1, len(w)+1)); out = []
    while left:
        i = min(left); n = 0
        while i in left: left.discard(i); i = w[i-1]; n += 1
        out.append(n)
    return sorted(out, reverse=True)
def tableaux(shape):
    n = sum(shape)
    if n == 0: yield []; return
    for i in range(len(shape)):
        if shape[i] > (shape[i+1] if i+1 < len(shape) else 0):
            s = list(shape); s[i] -= 1
            for t in tableaux([v for v in s if v]):
                t = [list(r) for r in t]
                if i == len(t): t.append([n])
                else: t[i].append(n)
                yield t
def grid_falls(t):
    row = {v: i for i, r in enumerate(t) for v in r}; return [i for i in range(1, len(row)) if row[i+1] > row[i]]

@check('opac-011')
def _(f):
    for q, c in zip(f['qs'], f['counts']):
        n = Counter(0 if not any(m) else 2 if (-m[1]*m[2]) % q else 1 for m in ((0, a, b, d) for a, b, d in product(range(q), repeat=3)))
        assert c == [n[0], n[1], n[2]] and c[1] == (q-1)*(2*q+1) and c[2] == (q-1)**2*q
    inv = lambda w: [[i, w[j]-1] for i in range(len(w)) for j in range(i+1, len(w)) if w[j] < w[i]]; assert f['forced'] == [inv([2, 1]), inv([2, 1, 4, 3])] == [[[0, 0]], [[0, 0], [2, 2]]]
    def full(q):                                             # invertible 4 x 4 grids with zeros at (0,0) and (2,2)
        rows = list(product(range(q), repeat=4)); total = 0
        minor = lambda a, b, c, k: (lambda x: x[0][0]*(x[1][1]*x[2][2]-x[1][2]*x[2][1])-x[0][1]*(x[1][0]*x[2][2]-x[1][2]*x[2][0])+x[0][2]*(x[1][0]*x[2][1]-x[1][1]*x[2][0]))([[r[j] for j in range(4) if j != k] for r in (a, b, c)]) % q
        for a in rows:
            if a[0]: continue
            for b in rows:
                for d in rows:
                    m = [minor(a, b, d, k) for k in range(4)]
                    if any(m): total += q**3-(q**3 if not any(m[k] for k in (0, 1, 3)) else q**2)
        return total
    value = lambda q: sum(c*q**i for i, c in enumerate(f['four']))
    k = [round(math.log(full(q)/(q-1)**4/value(q), q), 9) for q in (2, 3)]; assert k[0] == k[1] == int(k[0]) and f['four'] == [0, 0, 1, 4, 5, 3, 1]

@check('opac-012')
def _(f):
    from sympy import Poly, symbols, binomial, prod
    q = symbols('q'); fac = lambda n: prod([sum(q**i for i in range(k)) for k in range(1, n+1)]+[Poly(1, q).as_expr()]); co = lambda e: [int(v) for v in reversed(Poly(e, q).all_coeffs())]
    wave = lambda m, k: co(sum((-1)**i*binomial(k, i)*fac(m-i) for i in range(k+1))); pad = lambda a, b: a == b+[0]*(len(a)-len(b))
    assert f['facts'] == [co(fac(n)) for n in (2, 3, 4)] and pad(f['two'], wave(4, 2)) and pad(f['three'], wave(6, 3)) and pad(f['five'], wave(5, 3)) and pad(f['four'], wave(4, 3)) and sum(f['facts'][1]) == 6 and sum(f['facts'][2]) == 24
    for k, row in enumerate(f['map'], 1):
        for m, ok in enumerate(row, 1):
            if m < k: assert ok is None
            else: assert ok == (min(wave(m, k)) >= 0) and (ok or m < 2*k-1) and (k < 3 or ok == (m >= 2*k-1))
    assert pad(f['rest'], co(Poly(sum((-1)**i*binomial(2, i)*fac(4-i) for i in range(3)), q).div(Poly(1+q, q))[0].as_expr())) and all(min(wave(2*n, n)) >= 0 for n in range(1, 9))

@check('opac-013')
def _(f):
    w = f['w']; u = undo(w); assert f['undo'] == u == [3, 1, 4, 2] and f['drops'] == [falls(w), ring_falls(w), falls(u), ring_falls(u)] == [[2], [2, 4], [1, 3], [1, 3]]
    P, Q = [], []                                            # row insertion
    for t, v in enumerate(w, 1):
        i = 0
        while True:
            if i == len(P): P.append([v]); Q.append([t]); break
            big = [x for x in P[i] if x > v]
            if not big: P[i].append(v); Q[i].append(t); break
            j = P[i].index(min(big)); P[i][j], v = v, P[i][j]; i += 1
    assert (P, Q) == (f['P'], f['Q']) and f['tableaux'] == [grid_falls(Q), grid_falls(P)] == [falls(w), falls(u)]
    key = lambda a: ''.join(map(str, a)); c = Counter((key(ring_falls(p)), key(ring_falls(undo(p)))) for p in permutations(range(1, 5)))
    assert len(f['keys']) == 14 and f['table'] == [[c[a, b] for b in f['keys']] for a in f['keys']] and sum(map(sum, f['table'])) == 24

@check('opac-014')
def _(f):
    key = lambda a: ''.join(map(str, a)); c = Counter(key(ring_falls(p)) for p in permutations(range(1, 5)))
    assert f['count'] == [c[k] for k in f['keys']] and sum(f['count']) == 24 and f['count'] == [a+b for a, b in zip(f['grid'], f['side'])] and f['hit'] == [key(p) for p in permutations(range(1, 5)) if ring_falls(p) == [2, 4]]
    for t, k in f['square']: assert t in list(tableaux((2, 2))) and [i for i in map(int, k) if i < 4] == grid_falls(t)
    turn = lambda k: key(sorted(int(v) % 4+1 for v in k)); assert {turn(k) for _, k in f['square']} == {k for _, k in f['square']}      # the marks turn into each other
    col, row = f['beside']; assert sorted(col+row) == [1, 2, 3, 4] and [i for i in (1, 2, 3, 4) if i % 4+1 in col] == [2, 4]
    assert sum(f['side'][i] for i, k in enumerate(f['keys']) if len(k) == 2) == 12

@check('opac-015')
def _(f):
    for (fam, grids), (kind, shapes) in zip(zip(f['families'], f['grids']), (([3], [(2, 1)]), ([2, 2], [(2, 2), (1, 1, 1, 1)]), ([4], [(3, 1), (2, 1, 1)]))):
        n = sum(kind); assert sorted(w for w, _ in fam) == sorted(''.join(map(str, p)) for p in permutations(range(1, n+1)) if loops(p) == kind) and all(falls(list(map(int, w))) == d for w, d in fam)
        assert sorted(t for t, _ in grids) == sorted(t for s in shapes for t in tableaux(s)) and all(grid_falls(t) == d for t, d in grids) and sorted(d for _, d in fam) == sorted(d for _, d in grids)
    assert f['same'] == [True]*3

@check('opac-016')
def _(f):
    def valley(p): t = p.index(1); return all(p[i] > p[i+1] for i in range(t)) and all(p[i] < p[i+1] for i in range(t, len(p)-1))
    def counts(n):
        out = {' + '.join(map(str, p)): [0]*n for p in parts(n)}
        for p in permutations(range(1, n+1)):
            if valley(p): out[' + '.join(map(str, loops(p)))][p.index(1)] += 1
        return out
    assert sorted(map(tuple, f['four'])) == sorted((''.join(map(str, p)), valley(p)) for p in permutations(range(1, 5)) if loops(p) == [4]) and f['c4'] == counts(4)['4'] == [0, 1, 1, 0] and f['c41'] == counts(5)['4 + 1'] == [0, 1, 2, 1, 0]
    assert f['eight'] == counts(8) and len(f['eight']) == 22 and f['nine'] == [0, 1, 3, 6, 8, 6, 3, 1, 0] and f['hills']
    for a in f['eight'].values(): t = a.index(max(a)); assert a[:t+1] == sorted(a[:t+1]) and a[t:] == sorted(a[t:], reverse=True)
    nine = Counter(len(L) for r in range(9) for L in combinations(range(2, 10), r) if loops(list(reversed(L))+[1]+[v for v in range(2, 10) if v not in L]) == [9]); assert f['nine'] == [nine[i] for i in range(9)]

@check('opac-017')
def _(f):
    for fam, kind in ((f['three'], [2, 1]), (f['six'], [2, 1, 1])):
        n = sum(kind); assert sorted(w for w, _, _ in fam) == sorted(''.join(map(str, p)) for p in permutations(range(1, n+1)) if loops(p) == kind)
        for w, d, m in fam: assert falls(list(map(int, w))) == d == [v for v in m if v < n] and 0 < len(m) < n
        turn = lambda m: tuple(sorted(v % n+1 for v in m)); assert Counter(tuple(m) for _, _, m in fam) == Counter(turn(m) for _, _, m in fam)
    marks = [m for _, _, m in f['six']]; nxt = lambda m: sorted(v % 4+1 for v in m); assert [nxt(m) for m in marks[:4]] == marks[1:4]+marks[:1] and [nxt(m) for m in marks[4:]] == marks[5:]+marks[4:5]
    assert [nxt3 for nxt3 in (sorted(v % 3+1 for v in m) for _, _, m in f['three'])] == [m for _, _, m in f['three'][1:]]+[f['three'][0][2]]
    for a in ([2], [2, 3]):                                  # one loop of three: no marks turn
        for b in ([1], [1, 3]): assert Counter(map(tuple, (a, b))) != Counter(tuple(sorted(v % 3+1 for v in m)) for m in (a, b))
    assert f['square'] == [[n, all(n % (p*p) for p in range(2, n+1))] for n in range(1, 13)]

@check('opac-019')
def _(f):
    star = {'A2': [(math.radians(60*i), 1) for i in range(6)], 'B2': [(math.radians(45*i), math.sqrt(2) if i % 2 else 1) for i in range(8)], 'G2': [(math.radians(30*i), math.sqrt(3) if i % 2 else 1) for i in range(12)]}
    for n, S in star.items():                                # shadows on the lines through one arrow
        k = max(max(r*math.cos(a-b) for a, r in S)/q for b, q in S); assert abs(k-f['kappa'][n]) < 1e-9 and abs(k-{'A2': 1, 'B2': 1, 'G2': 1.5}[n]) < 1e-9
    e8 = [v for v in product((-1, 0, 1), repeat=8) if sum(map(abs, v)) == 2]; assert len(e8)+2**7 == 240 and 240 == 30*8 and Fraction(2)-Fraction(59, 30) == Fraction(1, 30)
    assert sum(1 for v in product((-1, 0, 1), repeat=4) if sum(map(abs, v)) == 2) == 24 and [r[1:3] for r in f['table']] == [[6, 2], [12, 2], [24, 4], [240, 8]] and all(Fraction(r[3])+Fraction(r[4]) == 2 for r in f['table'])
    def det(M): return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in M[1:]]) for j, v in enumerate(M[0]) if v) if M else 1
    wires = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)}; C = [[2 if i == j else -((i, j) in wires or (j, i) in wires) for j in range(8)] for i in range(8)]
    minor = [det([[C[i][j] for j in range(8) if j != s] for i in range(8) if i != s]) for s in range(8)]; assert det(C) == 1 and max(minor) == minor[2] == 30 == math.prod(f['arms'])      # the formula at E8

@check('opac-020')
def _(f):
    def fixed(n, p): return sum(1 for m in product(range(n), repeat=2) if m[0] <= m[1] and tuple(sorted(p[i] for i in m)) == m)
    assert [fixed(2, (0, 1)), fixed(2, (1, 0))] == [3, 1] and f['two'] == {'stay': 2, 'flip': 1}
    t = {'all': fixed(3, (0, 1, 2)), 'swap': fixed(3, (1, 0, 2)), 'turn': fixed(3, (1, 2, 0))}; assert t == f['traces'] and f['three'] == {'stay': 2, 'flat': 2, 'flip': 0} and 2+2*2 == 6
    assert (t['all']+3*t['swap']+2*t['turn'], 2*t['all']-2*t['turn'], t['all']-3*t['swap']+2*t['turn']) == (12, 12, 0)
    assert all(len(l) < 2 or l[1] == 1 for l in f['hooks']) and all(l[0] <= 3 for l in f['narrow']) and all(l[0] > 3 and l[1] > 1 for l in f['open'])

def pick_scores(w):
    """Best total of rises plus one with 1, 2, … disjoint picks, by trying who takes each number."""
    out = []
    for k in range(1, len(w)+1):
        states = {(0,)*k: 0}
        for v in w:
            new = {}
            for ends, s in states.items():
                for q in range(-1, k):
                    e = list(ends); t = s
                    if q >= 0: t += (e[q] == 0 or e[q] < v); e[q] = v
                    e = tuple(sorted(e)); new[e] = max(new.get(e, -1), t)
            states = new
        out.append(max(states.values()))
        if out[-1] == len(w): return out
def fall_length(u): return max((len(c) for r in range(len(u)+1) for c in combinations(u, r) if all(a > b for a, b in zip(c, c[1:]))), default=0)
def block_scores(w):
    out = []
    for k in range(1, len(w)+1):
        out.append(max(sum(fall_length(w[a:b]) for a, b in zip((0,)+c, c+(len(w),))) for c in combinations(range(1, len(w)), k-1)))
        if out[-1] == len(w): return out
steps = lambda a: [y-x for x, y in zip([0]+a, a)]
flip = lambda l: [sum(v > i for v in l) for i in range(l[0])]

@check('opac-021')
def _(f):
    assert f['rises'] == pick_scores(f['w']) == [3, 4] and f['blocks'] == block_scores(f['w']) == [2, 3, 4] and f['r7'] == pick_scores(f['big']) and f['b7'] == block_scores(f['big'])
    for n in range(1, 6):
        for w in permutations(range(1, n+1)):
            a, b = pick_scores(w), block_scores(w); assert flip(steps(a)) == steps(b) and all(x+y <= n+v*p for v, x in enumerate(a, 1) for p, y in enumerate(b, 1))
    assert flip(steps(f['r7'])) == steps(f['b7'])
    now = set(f['balls'][0])
    for nxt in f['balls'][1:]:
        for p in sorted(now):
            j = p+1
            while j in now: j += 1
            now.remove(p); now.add(j)
        assert sorted(now) == nxt and max(nxt) < 12

@check('opac-022')
def _(f):
    p = list(enumerate(f['w'])); up = lambda a, b: a[0] < b[0] and a[1] < b[1]
    fam = lambda ok: [set(c) for r in range(5) for c in combinations(p, r) if all(ok(a, b) for a, b in combinations(c, 2))]
    best = lambda F: [max(map(len, F)), max(len(a | b) for a in F for b in F)]
    assert f['chains'] == best(fam(up)) == [2, 4] and f['antichains'] == best(fam(lambda a, b: not up(a, b))) == [2, 4] and f['ups'] == [[i, j] for i, j in combinations(range(4), 2) if up(p[i], p[j])] and pick_scores(f['w']) == [3, 4]

@check('opac-023')
def _(f):
    T = list(tableaux((3, 1))); assert sorted(t for t, _, _ in f['fill']) == sorted(T) and all(grid_falls(t) == m and w == ''.join(str(1+next(i for i, r in enumerate(t) if v in r)) for v in (1, 2, 3, 4)) for t, m, w in f['fill'])
    # Fixed directions of a swap in the space of (3,1): the character on a swap is 1, so (3 + 1) / 2 = 2.
    assert (3+chi((3, 1), (2, 1, 1)))//2 == 2 and f['fixed'] == [2, 2, 2]
    for shape in parts(5):                                   # the fact behind the marks, for every group of blocks and every shape of 5
        G = [grid_falls(t) for t in tableaux(shape)]
        for r in range(5):
            for cuts in combinations(range(1, 5), r):
                sizes = [b-a for a, b in zip((0,)+cuts, cuts+(5,))]; total = Fraction(0)
                for ps in product(*[list(permutations(range(s))) for s in sizes]): total += chi(shape, tuple(sorted((c for q in ps for c in loops([x+1 for x in q])), reverse=True)))
                assert total/math.prod(map(math.factorial, sizes)) == sum(set(g) <= set(cuts) for g in G)

@check('opac-024')
def _(f):
    sh = [tuple(l) for l in f['shapes']]; assert sh == list(parts(4))
    assert f['sums'] == [sorted(sum(grid_falls(t)) for t in tableaux(l)) for l in sh]
    fix = lambda G, l: sum(Fraction(chi(l, tuple(loops([x+1 for x in g])))) for g in G)/len(G); turn = [[(i+k) % 4 for i in range(4)] for k in range(4)]
    assert f['turn'] == [fix(turn, l) for l in sh] == [sum(v % 4 == 0 for v in s) for s in f['sums']] and f['flip'] == [fix(turn+[[3-x for x in g] for g in turn], l) for l in sh] and f['pair'] == [fix([[0, 1, 2, 3], [1, 0, 2, 3], [0, 1, 3, 2], [1, 0, 3, 2]], l) for l in sh] == [sum(set(grid_falls(t)) <= {2} for t in tableaux(l)) for l in sh]
    for n in (3, 5, 6):
        G = [[(i+k) % n for i in range(n)] for k in range(n)]
        for l in parts(n): assert fix(G, l) == sum(sum(grid_falls(t)) % n == 0 for t in tableaux(l))

@check('opac-025')
def _(f):
    def necks(n, k): return {min(tuple(w[i:]+w[:i]) for i in range(n)) for c in combinations(range(n), k) for w in [tuple(1 if i in c else 2 for i in range(n))]}
    for n, k, s, N, T in ((4, 2, f['strings'], f['necks'], f['table']), (6, 3, f['strings6'], f['necks6'], f['table6'])):
        assert s == math.comb(n, k) and sorted(N) == sorted(''.join(map(str, w)) for w in necks(n, k)) and sum(t[1] for t in T) == s and sum(t[2] for t in T) == len(N)
        assert [t[0] for t in T] == [list(l) for l in parts(n) if len(l) < 3 and (l[1] if len(l) > 1 else 0) <= k] and all(t[1] == len(list(tableaux(t[0]))) and t[2] == sum(sum(grid_falls(x)) % n == 0 for x in tableaux(t[0])) for t in T)
    w, P, Q = f['rsk']; p, q = [], []
    for t, v in enumerate(w, 1):
        i = 0
        while True:
            if i == len(p): p.append([v]); q.append([t]); break
            j = next((j for j, x in enumerate(p[i]) if x > v), None)
            if j is None: p[i].append(v); q[i].append(t); break
            p[i][j], v = v, p[i][j]; i += 1
    assert (p, q) == (P, Q)

@check('opac-026')
def _(f):
    from sympy import symbols, Poly, simplify, Rational
    a = symbols('a')
    # Jack polynomials of size 2 and 3 in the monomial basis, from their known expansions, checked with the product rule.
    P2 = {(2,): 1, (1, 1): 2/(1+a)}; P11 = {(1, 1): 1}; P3 = {(3,): 1, (2, 1): 3/(1+2*a), (1, 1, 1): 6/((1+a)*(1+2*a))}; P21 = {(2, 1): 1, (1, 1, 1): 6/(a+2)}; P111 = {(1, 1, 1): 1}
    def inner(u, v):                                         # power sums are perpendicular, with length z * a^(number of parts): check that the blocks are perpendicular
        n = sum(next(iter(u))); pow_ = {p: Counter() for p in parts(n)}
        for p in parts(n):
            for m in parts(n):
                if len(m) <= len(p): pow_[p][m] = sum(1 for way in product(range(len(m)), repeat=len(p)) if [sum(x for x, w in zip(p, way) if w == i) for i in range(len(m))] == list(m))
        from sympy import Matrix
        ps = list(parts(n)); M = Matrix([[pow_[p][m] for m in ps] for p in ps]).inv(); z = [math.prod(i**c*math.factorial(c) for i, c in Counter(p).items()) for p in ps]
        coef = lambda w: [sum(w.get(m, 0)*M[ps.index(m), k] for m in ps) for k in range(len(ps))]; x, y = coef(u), coef(v)
        return simplify(sum(x[k]*y[k]*z[k]*a**len(p) for k, p in enumerate(ps)))
    assert inner(P2, P11) == 0 and inner(P3, P21) == 0 and inner(P3, P111) == 0 and inner(P21, P111) == 0
    c11 = simplify(2-P2[1, 1]); assert simplify(c11-2*a/(1+a)) == 0 and all(abs(float(c11.subs(a, v))-w) < 1e-12 and Rational(r) == c11.subs(a, v) for v, w, r in f['weights'])
    c21 = simplify(1+P2[1, 1]-P3[2, 1])                      # one box times a row of two: the amount of 21
    hook = lambda l, s: math.prod([a*(l[i]-j-1)+sum(v > j for v in l[i+1:])+(a if s else 1) for i in range(len(l)) for j in range(l[i])])
    poly = lambda e: [int(v) for v in reversed(Poly(simplify(e), a).all_coeffs())]
    assert [poly(hook((2,), 1)), poly(hook((1, 1), 1)*c11)] == f['scaled']['two'] and [poly(hook((3,), 1)*hook((2,), 0)), poly(hook((2, 1), 1)*hook((2,), 0)*c21)] == f['scaled']['three']

@check('opac-027')
def _(f):
    fits = lambda x, y: all(v <= (y[i] if i < len(y) else 0) for i, v in enumerate(x)); assert f['fits'] == [fits((2,), (1, 1, 1)), fits((2,), (2, 1))] == [False, True]
    assert all(n == sum(l) and q == n*n == m+n for l, n, q, m in f['rows']) and f['scaled'] == [2, 2, 1]

@check('opac-028')
def _(f):
    assert f['fill'] == [list(p) for p in product((1, 2), repeat=2) if p[0] <= p[1]]
    pad = lambda l: l+[0]*(3-len(l))
    for (a, b), (c, d) in zip(zip(f['inner'], f['outer']), zip(f['inner'][1:], f['outer'][1:])): assert all(x <= y for x, y in zip(pad(a), pad(b))) and (sum(c)-sum(a), sum(b)-sum(d)) in ((1, 0), (0, 1)) and all(x <= y for x, y in zip(pad(a), pad(c))) and all(x >= y for x, y in zip(pad(b), pad(d)))
    assert f['inner'][-1] == f['outer'][-1]

def stair_paths(n):
    """Labelled staircase paths: walk step by step, then label the steps up so that labels grow up each column."""
    for ups in combinations(range(2*n), n):
        h = c = 0; rows = []; ok = True
        for t in range(2*n):
            if t in ups: rows.append((h, c)); h += 1
            else: c += 1
            ok &= h >= c
        if ok:
            for l in permutations(range(1, n+1)):
                if all(l[i] < l[i+1] for i in range(n-1) if rows[i][1] == rows[i+1][1]): yield [[r-c for r, c in rows], list(l)]
def stair_scores(p):
    a, l = p; k = range(len(a)); near = [(i, j) for i, j in combinations(k, 2) if (a[i], 1) == (a[j], 1) and l[i] < l[j] or a[i]-a[j] == 1 and l[i] > l[j]]
    return [sum(a), len(near)], [list(x) for x in near]

@check('opac-029')
def _(f):
    T = Counter(tuple(stair_scores(p)[0]) for p in stair_paths(3)); assert f['three'] == sum(T.values()) == 16 and f['table'] == [[T[i, j] for j in range(4)] for i in range(4)]
    assert sorted(f['two']) == sorted([p, stair_scores(p)[0]] for p in stair_paths(2)) and [s for _, s in f['two']] == [[1, 0], [0, 1], [0, 0]]
    for p, s, near in (f['ones'], f['twos']): assert p in list(stair_paths(3)) and (s, near) == stair_scores(p)
    assert f['ones'][1] == [1, 2] and f['twos'][1] == [2, 1]
    for n in (2, 3, 4): U = Counter(tuple(stair_scores(p)[0]) for p in stair_paths(n)); assert sum(U.values()) == (n+1)**(n-1) and all(U[a, b] == v for (b, a), v in U.items())

def fill_scores(T):
    """Rows from the top down. Statistics of Haglund, Haiman and Loehr, straight from the definition in the problem."""
    h = len(T); val = {(h-1-i, j): v for i, r in enumerate(T) for j, v in enumerate(r)}       # (height, column)
    arm = lambda u: sum(w[0] == u[0] and w[1] > u[1] for w in val); leg = lambda u: sum(w[1] == u[1] and w[0] > u[0] for w in val)
    drop = [u for u in val if u[0] and val[u] > val[u[0]-1, u[1]]]; order = sorted(val, key=lambda u: (-u[0], u[1])); inv = 0
    for u, v in combinations(order, 2): inv += (u[0] == v[0] or u[0] == v[0]+1 and v[1] < u[1]) and val[u] > val[v]
    return [inv-sum(map(arm, drop)), sum(leg(u)+1 for u in drop)]

@check('opac-030')
def _(f):
    def fills(shape):                                        # rows from the top down
        for p in permutations(range(1, sum(shape)+1)): it = iter(p); yield [[next(it) for _ in range(v)] for v in shape]
    w, a, b = f['ex']; assert a == fill_scores([w]) == [2, 0] and b == fill_scores([[v] for v in w]) == [0, 1]
    assert sorted(w for w, _ in f['rows']) == sorted(w for w, _ in f['cols']) == [list(p) for p in permutations((1, 2, 3))]
    assert all(s == fill_scores([w]) for w, s in f['rows']) and all(s == fill_scores([[v] for v in w]) for w, s in f['cols']) and [s[::-1] for _, s in f['rows']] == [s for _, s in f['cols']]
    for shape, T in (([1, 3], f['long']), ([1, 1, 2], f['tall'])): C = Counter(tuple(fill_scores(x)) for x in fills(shape)); assert sum(map(sum, T)) == 24 and all(C[i, m] == v for m, r in enumerate(T) for i, v in enumerate(r))
    assert [list(r) for r in zip(*f['long'])] == f['tall'] and all(s == fill_scores(a) and t == fill_scores(b) and s == t[::-1] and sorted(sum(a, [])) == sorted(sum(b, [])) for a, s, b, t in f['two'])

@check('opac-031')
def _(f):
    P = 32003
    def left(n):                                             # pieces left over, by number of θ and of x, by linear algebra
        def mul(m, k):
            if m[1] & k[1]: return 0, None
            s = sum(1 for i in range(n) for j in range(i) if m[1] >> i & 1 and k[1] >> j & 1); return (-1)**s, (tuple(a+b for a, b in zip(m[0], k[0])), m[1] | k[1])
        def xs(d, k=n):
            if k == 1: yield (d,); return
            for a in range(d+1):
                for r in xs(d-a, k-1): yield (a,)+r
        mons = lambda d, t: [(e, m) for e in xs(d) for m in range(2**n) if bin(m).count('1') == t]
        def average(m):
            out = Counter()
            for p in permutations(range(n)):
                q = [p[i] for i in range(n) if m[1] >> i & 1]; s = (-1)**sum(a > b for a, b in combinations(q, 2)); e = [0]*n
                for i in range(n): e[p[i]] = m[0][i]
                out[tuple(e), sum(1 << i for i in q)] += s
            return {k: v for k, v in out.items() if v}
        table = {}
        for t in range(n+1):
            for d in range(n*(n-1)//2+2):
                M = mons(d, t); at = {m: i for i, m in enumerate(M)}; piv = {}
                for a in range(d+1):
                    for b in range(t+1):
                        if a+b == 0: continue
                        for I in {tuple(sorted(average(m).items())) for m in mons(a, b)}:
                            if not I: continue
                            for k in mons(d-a, t-b):
                                row = {}
                                for m, v in I:
                                    s, r = mul(m, k)
                                    if s: row[at[r]] = (row.get(at[r], 0)+s*v) % P
                                while row:
                                    row = {i: v for i, v in row.items() if v}
                                    if not row: break
                                    i = min(row)
                                    if i not in piv: inv = pow(row[i], -1, P); piv[i] = {j: v*inv % P for j, v in row.items()}; break
                                    c = row[i]
                                    for j, v in piv[i].items(): row[j] = (row.get(j, 0)-c*v) % P
                if len(M) > len(piv): table[t, d] = len(M)-len(piv)
        return table
    two, three = left(2), left(3); assert two == {(0, 0): 1, (0, 1): 1, (1, 0): 1} and three == {(k, d): v for k, r in enumerate(f['three']) for d, v in enumerate(r)} and sum(three.values()) == 13
    a = [1]                                                  # ways to finish a race with ties
    for n in range(1, 6): a.append(sum(math.comb(n, k)*a[n-k] for k in range(1, n+1)))
    assert a[1:] == f['races'] == [1, 3, 13, 75, 541] and f['byTies'] == [sum(r) for r in f['three']] == [6, 6, 1]

@check('opac-032')
def _(f):
    from sympy import symbols, groebner, Poly, expand
    out = lambda E, I: sum((a in I) != (b in I) for a, b in E)
    assert all(out(f['tri'], I) == d for I, d in f['out']) and all(out(f['leaf'], I) == d for I, d in f['leafOut']) and f['out'] == [[[1], 2], [[2], 2], [[1, 2], 2]] and f['leafOut'][0] == [[3], 1]
    def size(E, n):                                          # number of pieces: monomials outside the leading terms
        x = symbols('x1:%d' % n); G = groebner([expand(sum(x[i-1] for i in I)**out(E, I)) for r in range(1, n) for I in combinations(range(1, n), r)], *x, order='grevlex')
        lead = [Poly(p, *x).monoms(order='grevlex')[0] for p in G.exprs]; return sorted(m for m in product(range(4), repeat=n-1) if not any(all(a <= b for a, b in zip(l, m)) for l in lead)), G, x
    a, _, _ = size(f['tri'], 3); b, G, x = size(f['leaf'], 4); assert len(a) == len(b) == 3 == f['trees'][0] == f['trees'][1] and G.contains(x[2]) and G.contains(x[0]*x[1])
    def loops_of(E):                                         # sets of links that make one loop: every dot has 0 or 2 of them, and they are joined
        L = []
        for r in range(1, len(E)+1):
            for S in combinations(E, r):
                if set(Counter(v for e in S for v in e).values()) == {2}: L.append(r)
        return L
    def trees(E, n): return sum(1 for S in combinations(E, n-1) if len(tidy_parts(n, S)) == 1)
    def tidy_parts(n, S):
        c = list(range(n))
        for a, b in S: c = [c[a] if v == c[b] else v for v in c]
        return set(c)
    assert [trees(f['tri'], 3), trees(f['leaf'], 4)] == f['trees'] and all(loops_of(E) == [3] and len(E) == 5 and trees(E, 5) == 3 for E in f['pair'])
    degrees = [sorted(Counter(v for e in E for v in e).values()) for E in f['pair']]; assert degrees[0] != degrees[1]

def rewired(arrows, k):
    """Quiver mutation with a matrix: b[i,j] = arrows from i to j minus arrows from j to i."""
    V = sorted(set(''.join(arrows))); b = Counter()
    for i, j in arrows: b[i, j] += 1; b[j, i] -= 1
    new = {(i, j): -b[i, j] if k in (i, j) else b[i, j]+(abs(b[i, k])*b[k, j]+b[i, k]*abs(b[k, j]))//2 for i in V for j in V}
    return sorted(i+j for (i, j), v in new.items() for _ in range(max(v, 0)))
def runs_round(arrows):
    left = set(''.join(arrows))
    while True:
        out = {v for v in left if not any(e[0] in left and e[1] == v for e in arrows)}
        if not out: return bool(left)
        left -= out
def ends(arrows, e):
    """True if every trip with this arrow has a start or an end."""
    def far(v, step):
        seen, now = set(), {v}
        while now: seen |= now; now = {w for x in now for w in step(x)}-seen
        return seen
    fwd = lambda x: [f[1] for f in arrows if f[0] == x]; bwd = lambda x: [f[0] for f in arrows if f[1] == x]
    loops_from = lambda S: any(v in far(w, fwd) for v in S for w in fwd(v)); return not (loops_from(far(e[1], fwd)) and loops_from(far(e[0], bwd)))

@check('opac-033')
def _(f):
    assert f['add'] == ['CB'] and sorted(f['done']) == rewired(f['tri'], 'A') == ['AC', 'BA'] and not runs_round(f['done']) and runs_round(f['tri'])
    assert ends(f['kite'], 'DA') and not any(ends(f['kite'], e) for e in f['tri']) and dict((d, a) for d, a in f['cut']) == {'D': ['AB', 'BC', 'CA'], 'A': ['BC'], 'DA': ['BC']} and not runs_round(['BC'])

@check('opac-034')
def _(f):
    assert sorted(f['flip']) == rewired(f['line'], 'A') == ['BA', 'BC', 'CD'] and all(ends(f['line'], e) for e in f['line']) and ends(f['loop'], 'CD') and not any(ends(f['loop'], e) for e in ('AB', 'BC', 'CA'))
    for d, a, b in f['cut']: assert a == [e for e in f['line'] if d not in e] and sorted(b) == sorted(e for e in f['flip'] if d not in e) and (rewired(a, 'A') if any('A' in e for e in a) else sorted(a)) == sorted(b)
    assert rewired(['CA', 'AB'], 'A') == ['AC', 'BA', 'CB'] and not any(e[1] == 'B' for e in f['flip'])

@check('opac-035')
def _(f):
    assert f['add'] == ['AC'] and sorted(f['tri']) == rewired(f['line'], 'B') == ['AC', 'BA', 'CB'] and runs_round(f['tri']) and ends(['AB', 'BC', 'CD', 'DB'], 'AB') and not runs_round(f['net'])
    left = set('ABCD')
    for d in f['peel']: assert not any(e[1] == d and e[0] in left for e in f['net']); left.remove(d)

def corner_counts(A): n = len(A); return tuple(tuple(sum(A[a][b] for a in range(i+1) for b in range(j, n)) for j in range(n)) for i in range(n))
def under(p, q): return all(x <= y for r, s in zip(p, q) for x, y in zip(r, s))
def filled(items):
    """How many points there are when all gaps are filled: every way to cut out 'all items below these'."""
    down = [sum(1 << i for i, p in enumerate(items) if under(p, q)) for q in items]; full = (1 << len(items))-1; cuts = {full}; new = {full}
    while new: new = {c & d for c in new for d in down}-cuts; cuts |= new
    return cuts
def signed(n):
    at = lambda v: v+n if v < 0 else v+n-1
    for p in permutations(range(1, n+1)):
        for s in product((1, -1), repeat=n):
            w = {i+1: s[i]*p[i] for i in range(n)}; w.update({-i: -v for i, v in w.items()}); M = [[0]*(2*n) for _ in range(2*n)]
            for i, v in w.items(): M[at(i)][at(v)] = 1
            yield [s[i]*p[i] for i in range(n)], M
def sign_grids(n):
    rows = [r for r in product((0, 1, -1), repeat=n) if [v for v in r if v] == [(-1)**i for i in range(sum(map(abs, r)))] and sum(r) == 1]
    def grow(M, col):
        if len(M) == n: yield M; return
        for r in rows:
            c = [a+b for a, b in zip(col, r)]
            if set(c) <= {0, 1} and (len(M) < n-1 or set(c) == {1}): yield from grow(M+[list(r)], c)
    yield from grow([], [0]*n)
half = lambda A: [r[::-1] for r in A][::-1]

@check('opac-036')
def _(f):
    M = lambda w: [[int(v == j) for j in range(3)] for v in w]; R = {tuple(w): corner_counts(M(w)) for w in f['three']}
    assert len(R) == 6 and [[list(r) for r in R[tuple(w)]] for w in f['three']] == f['corners'] and list(f['three'][0]) == [0, 1, 2]
    below = {(a, b) for a in R for b in R if a != b and under(R[a], R[b])}; cover = {(a, b) for a, b in below if not any((a, c) in below and (c, b) in below for c in R)}
    assert cover == {(tuple(a), tuple(b)) for a, b in f['links']} and len(filled(list(R.values()))) == 7
    J = [[max(x, y) for x, y in zip(r, s)] for r, s in zip(R[1, 0, 2], R[0, 2, 1])]; assert J == f['joinCounts'] == [list(r) for r in corner_counts(f['join'])] and f['join'] == [[0, 1, 0], [1, -1, 1], [0, 1, 0]]
    assert sorted(f['seven']) == sorted(sign_grids(3)) and len(f['seven']) == 7 and f['signed'] in [m for _, m in signed(2)] and half(f['signed']) == f['signed'] and [w for w, m in signed(2) if m == f['signed']] == [[-2, 1]]
    items = [corner_counts(m) for _, m in signed(3)]; cuts = filled(items); all_ = [A for A in sign_grids(6) if half(A) == A]
    used = {tuple(tuple(max(items[i][a][b] for i in range(48) if c >> i & 1) for b in range(6)) for a in range(6)) for c in cuts}
    assert [len(items), len(cuts), len(all_), len(all_)-len(used)] == f['counts'] and used <= {corner_counts(A) for A in all_} and f['extra'] in all_ and corner_counts(f['extra']) not in used

@check('opac-037')
def _(f):
    S = {tuple(w): corner_counts(m) for w, m in signed(2)}; rows = [[tuple(w) for w in r] for r in f['rows']]
    assert sorted(tuple(w) for w in f['ways']) == sorted(S) == sorted(sum(rows, [])) and all(under(S[a], S[b]) == (a == b or i < j) for i, r in enumerate(rows) for j, s in enumerate(rows) for a in r for b in s)
    assert [len(filled([corner_counts(m) for _, m in signed(n)])) for n in (1, 2, 3, 4)] == f['filled'] and f['signed'] == [2**n*math.factorial(n) for n in (1, 2, 3, 4)]
    F = math.factorial; assert f['plain'] == [math.prod(F(3*k+1) for k in range(n))//math.prod(F(n+k) for k in range(n)) for n in range(1, 7)] and F(4)*F(7)*F(10) == 42*F(4)*F(5)*F(6)*F(7)
    assert all(math.prod(p) == n and all(q % d for q in p for d in range(2, q)) for n, p in f['primes']) and dict((n, p) for n, p in f['primes'])[4824] == [2, 2, 2, 3, 3, 67]

def h_row(counts):
    """h-vector of a mesh from its counts, by expanding sum f(i-1) (x-1)^(d-i)."""
    d = len(counts); out = [0]*(d+1)
    for i, f in enumerate([1]+list(counts)):
        for k in range(d-i+1): out[d-k] += f*math.comb(d-i, k)*(-1)**(d-i-k)   # coefficient of x^k goes to h(d-k)
    return out
def counted(top):
    """How many pieces of each size a mesh has, from its biggest pieces ('nothing' first)."""
    F = {s for t in top for k in range(len(t)+1) for s in combinations(sorted(t), k)}; return F, [n for _, n in sorted(Counter(map(len, F)).items())]
def hull(points):
    """Corners, edges and sides of a solid that bulges out, from its corners."""
    sides = set()
    for a, b, c in combinations(points, 3):
        u, v = [y-x for x, y in zip(a, b)], [y-x for x, y in zip(a, c)]; n = (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
        if not any(n): continue
        s = [sum(x*(y-z) for x, y, z in zip(n, p, a)) for p in points]
        if all(x >= 0 for x in s) or all(x <= 0 for x in s): sides.add(frozenset(p for p, x in zip(points, s) if x == 0))
    edges = {a & b for a, b in combinations(sides, 2) if len(a & b) == 2}; return len(points), len(edges), len(sides), sides
CUBE, OCTA = list(product((-1, 1), repeat=3)), [tuple(s*(i == j) for j in range(3)) for i in range(3) for s in (1, -1)]
def holes(F):
    """Reduced holes of a mesh with fractions: how many in each dimension."""
    P = 1000003; by = {}
    for s in F: by.setdefault(len(s), []).append(tuple(sorted(s)))
    def rank_of(k):
        at = {s: i for i, s in enumerate(by.get(k-1, []))}; piv = {}
        for s in by.get(k, []):
            row = {at[s[:i]+s[i+1:]]: (-1)**i % P for i in range(k)}
            while row:
                i = min(row)
                if i not in piv: q = pow(row[i], -1, P); piv[i] = {j: v*q % P for j, v in row.items()}; break
                c = row[i]
                for j, v in piv[i].items():
                    w = (row.get(j, 0)-c*v) % P
                    if w: row[j] = w
                    else: row.pop(j, None)
        return len(piv)
    r = {k: rank_of(k) if k else 0 for k in range(max(by)+2)}; return {k-1: len(by[k])-r[k]-r[k+1] for k in by}
def around(F, p): return {tuple(x for x in s if x not in p) for s in F if set(p) <= set(s)}
def lean_lists(path, start, stop, brackets):
    import re
    t = (Path(__file__).resolve().parents[2]/path).read_text(); t = t[t.index(start):]; t = t[:t.index(stop)]
    return [tuple(map(int, x.split(','))) for x in re.findall(brackets, t)], t

@check('stanley-01')
def _(f):
    c, e, s, sides = hull(OCTA); assert [c, e, s] == f['octa'] and all(len(x) == 3 for x in sides) and h_row(f['octa']) == f['tower'][-1] == [1, 3, 3, 1]
    T = f['tower']; assert all(T[i][j] == T[i-1][j]-T[i-1][j-1] for i in range(2, len(T)) for j in range(1, len(T[i-1])))
    cross = [t for t in product((1, -1), repeat=4)]; top = [tuple(i+1 if v > 0 else -i-1 for i, v in enumerate(t)) for t in cross]; assert counted(top)[1][1:] == f['cross'] and h_row(f['cross']) == f['h4'] == [1, 4, 6, 4, 1]
    assert sorted(f['pairs']) == sorted(a+b for a, b in product('abc', repeat=2) if a <= b); assert len(f['pairs']) == 6 and f['range'] == [4, 10]

@check('stanley-02')
def _(f):
    c, e, s, sides = hull(CUBE); assert [c, e, s] == f['counts'] and all(len(x) == 4 for x in sides) and h_row(f['counts']) == f['bad'] == f['tower'][-1] == [1, 5, -1, 1]
    # Toric h-vector of a solid: 1, corners - 3, corners - 3, 1. The repair adds (corners - 3) for each side.
    assert f['good'] == [1, c-3, c-3, 1] == [1, 5, 5, 1] and f['bad'][2]+sum(len(x)-3 for x in sides) == f['good'][2] and all(h == [1, n-2, 1] == h_row([n, n]) for n, h in f['polygons'])
    pent = [(1, 5), (4, 5), (6, 2), (3, 0), (0, 2)]; turn = [(b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0]) for a, b, c in zip(pent, pent[1:]+pent[:1], pent[2:]+pent[:2])]; assert len({x > 0 for x in turn}) == 1 and 0 not in turn

@check('stanley-03')
def _(f):
    q = f['sums']; assert q['cube'] == list(hull(CUBE)[:3])+[1] and q['octahedron'] == list(hull(OCTA)[:3])+[1] and [sum(q[k]) for k in ('square', 'cube', 'hexagon', 'octahedron', 'triangle')] == [9, 27, 13, 27, 7]
    assert f['grid2'][::-1] == q['square'] and f['grid3'][::-1] == q['cube'] and [3**d for d in range(1, 6)] == [3, 9, 27, 81, 243]

@check('stanley-04')
def _(f):
    score = lambda h: (-1)**((len(h)-1)//2)*sum((-1)**i*v for i, v in enumerate(h))
    loop = lambda n, m=0: [(m+i, m+(i+1) % n) for i in range(n)]
    for n, h, s in f['loops']: assert h == h_row(counted(loop(n))[1][1:]) and s == score(h) == n-4
    assert f['hollow'] == [[1, 1, 1], -1]
    F, c = counted([a+b for a in loop(5) for b in loop(6, 10)]); assert h_row(c[1:]) == f['join'] and score(f['join']) == f['joinScore'] == 2 and len(c) == 5 and holes(F) == {-1: 0, 0: 0, 1: 0, 2: 0, 3: 1}
    V = sorted({v for s in F for v in s}); E = {s for s in F if len(s) == 2}; assert not any(all(p in E for p in combinations(t, 2)) and t not in F for k in (3, 4, 5) for t in combinations(V, k))

@check('stanley-05')
def _(f):
    F, _ = counted(['ABC']); assert sorted(''.join(s) for s in F) == sorted(f['faces']) and sorted(sum(f['groups'], [])) == sorted(f['faces']) and all(sorted(g) == sorted(g[0]+x for x in ('', 'A', 'B', 'AB')) or sorted(map(sorted, g)) == sorted(sorted(g[0]+x) for x in ('', 'A', 'B', 'AB')) for g in f['groups'])
    data = 'research/stanley-05/project/Stanley05/Data.lean'; top, _ = lean_lists(data, 'def omegaL', '\n\n', r'\[(\d+(?:, *\d+)*)\]'); _, t = lean_lists(data, 'def posCodes', ']\n', r'\[(\d+)\]')
    import re
    plus = set(map(int, re.findall(r'\d+', t[t.index(':='):]))); F, c = counted(top); w = {s: 1 if sum(1 << v for v in s) in plus else -1 for s in F}
    assert c == f['shape'] == [1, 20, 136, 216, 99] and sum(c) == f['total'] == 472 == 4*118 and [sum(v > 0 for v in w.values()), sum(v < 0 for v in w.values())] == f['weights'] == [235, 237]
    groups = [w[s]+sum(w[tuple(x for x in s if x not in d)] for d in ((a,), (b,), (a, b))) for s in F for a, b in combinations(s, 2)]; assert min(groups) == 0 and set(groups) >= {0, 2, 4}
    assert not any(holes(F).values()) and not any(v for p in range(20) for v in holes(around(F, (p,))).values())

@check('stanley-06')
def _(f):
    F, _ = counted(['AB', 'BC']); assert sorted(''.join(s) for s in F) == sorted(sum(f['path']['groups'], [])) and [g[-1] for g in f['path']['groups']] == f['path']['edges']
    top, _ = lean_lists('research/stanley-06/Stanley06/Example.lean', 'def facets', 'def C3', r'\{(\d+(?:, *\d+)*)\}'); F, c = counted(top); assert c == f['shape'] == [1, 16, 71, 98, 42]
    for p in F:                                              # no bad holes, in the shape or around any piece
        H = holes(around(F, p)); assert all(v == 0 for k, v in H.items() if k < 3-len(p))
    copies = [top[14*i:14*i+14] for i in range(3)]; A = counted(copies[0])[0] & counted(copies[1])[0] & counted(copies[2])[0]
    # One copy without A cannot be shared out: try all starts, always for the piece with the fewest groups left.
    X = counted(copies[0])[0]-A; opts = [[frozenset(s for s in X if set(r) <= set(s) <= set(t)) for k in range(5) for r in combinations(t, k) if r in X] for t in copies[0]]
    def share(left, used):
        if not left: return len(used) == 14
        best = min(((s, [(i, o) for i in range(14) if i not in used for o in opts[i] if s in o and o <= left]) for s in left), key=lambda x: len(x[1])); return any(share(left-o, used | {i}) for i, o in best[1])
    assert not share(frozenset(X), frozenset())

@check('stanley-07')
def _(f):
    def words(levels, on):                                   # levels: pieces of each dimension, on(a, b): a lies on b. Gives the number for each word.
        n = len(levels); many = {}
        for S in product((0, 1), repeat=n):
            chains = [()]
            for i in range(n):
                if S[i]: chains = [c+(x,) for c in chains for x in levels[i] if not c or on(c[-1], x)]
            many[S] = len(chains)
        return many, {S: sum((-1)**(sum(S)-sum(T))*v for T, v in many.items() if all(a <= b for a, b in zip(T, S))) for S in many}
    def expand(code):                                        # write c = a + b and d = ab + ba back out
        out = Counter()
        for w, k in code.items():
            for way in product(*[[(0,), (1,)] if x == 'c' else [(0, 1), (1, 0)] for x in w]): out[sum(way, ())] += k
        return out
    for n, k in f['polygons']:
        many, w = words([[(i,) for i in range(n)], [tuple(sorted((i, (i+1) % n))) for i in range(n)]], lambda a, b: set(a) <= set(b)); assert w == expand({'cc': 1, 'd': k}) and k == n-2
        if n == 4: assert [many[S] for S in ((0, 0), (1, 0), (0, 1), (1, 1))] == f['flags'] and [w[S] for S in ((0, 0), (1, 0), (0, 1), (1, 1))] == f['tidy'] and f['words'] == ['aa', 'ba', 'ab', 'bb']
    sides = hull(CUBE)[3]; edges = {a & b for a, b in combinations(sides, 2) if len(a & b) == 2}
    _, w = words([[frozenset([p]) for p in CUBE], edges, sides], lambda a, b: a <= b); assert w == expand({'ccc': 1, 'dc': f['cube'][0], 'cd': f['cube'][1]}) and f['cube'] == [6, 4]

@check('stanley-08')
def _(f):
    def adin(corners):                                       # (1+x) h(x) = 4 + x (sum of the corner rows) + 4 x^4 for a sphere made of squares
        mid = [sum(m*h_row([n, n])[i] for m, n in corners) for i in range(3)]; run = [4]+mid+[4]; out = []
        for v in run: out.append(v-(out[-1] if out else 0))
        assert out.pop() == 0; return mid, run, out
    for g, corners in (('one', [(8, 3)]), ('two', [(8, 3), (4, 4)])): mid, run, out = adin(corners); assert [f[g]['mid'], f[g]['run'], f[g]['out'], f[g]['end']] == [mid, run, out, 0]
    assert f['one']['out'] == [4]*4 and f['two']['out'] == [4, 8, 8, 4] and f['two']['out'][1] == f['points']-4 == 8 and f['faces'] == 10
    P = list(product((-1, 0, 1), (0, 1), (0, 1))); squares = [s for d in range(3) for s in combinations(P, 4) if len({p[d] for p in s}) == 1 and all(max(p[e] for p in s)-min(p[e] for p in s) == 1 for e in range(3) if e != d) and (d != 0 or s[0][0] != 0)]
    assert len(squares) == 10 and Counter(sum(p in s for s in squares) for p in P) == {3: 8, 4: 4}

@check('stanley-09')
def _(f):
    def splits(P, k):
        if not P: yield frozenset(); return
        for q in combinations(P[1:], k-1): yield from (r | {frozenset((P[0],)+q)} for r in splits([x for x in P[1:] if x not in q], k))
    for k, n, got in ((2, 'pairs', 'inPairs'), (3, 'triples', 'inTriples')):
        X = list(splits(list(range(6)), k)); fixed = Counter(); assert len(X) == f[n]
        for w in permutations(range(6)): fixed[tuple(loops([x+1 for x in w]))] += sum(frozenset(frozenset(w[v] for v in b) for b in q) == q for q in X)
        M = [[list(l), int(Fraction(sum(v*chi(l, m) for m, v in fixed.items()), 720)), chi(l, (1,)*6)] for l in parts(6)]; assert [r for r in M if r[1]] == f[got]
    assert f['inPairs'] == [[[6], 1, 1], [[4, 2], 1, 9], [[2, 2, 2], 1, 5]] and f['inTriples'] == [[[6], 1, 1], [[4, 2], 1, 9]]

def class_size(mu): n = sum(mu); return math.factorial(n)//math.prod(i**c*math.factorial(c) for i, c in Counter(mu).items())
def kronecker(a, b, c): n = sum(a); return Fraction(sum(class_size(m)*chi(a, m)*chi(b, m)*chi(c, m) for m in parts(n)), math.factorial(n))
def swaps(w): return sum(a > b for a, b in combinations(w, 2))
def layered(n):
    """All orders with a line for every swap of two numbers that adds exactly one to the count of pairs in the wrong order."""
    P = list(permutations(range(1, n+1))); up = {w: [] for w in P}
    for w in P:
        for i, j in combinations(range(n), 2):
            v = list(w); v[i], v[j] = v[j], v[i]; v = tuple(v)
            if swaps(v) == swaps(w)+1: up[w].append(v)
    return P, up
def kl_polynomials(n):
    """Kazhdan–Lusztig polynomials for the orders of 1 … n by the usual induction, as lists of numbers for 1, q, q², …"""
    P, up = layered(n); P.sort(key=swaps); below = {w: {w} for w in P}
    for w in P:
        for v in up[w]: below[v] |= below[w]
    turn = lambda w, i: w[:i]+(w[i+1], w[i])+w[i+2:]; K = {}; add = lambda a, b, c=1, s=0: [(a[i] if i < len(a) else 0)+c*(b[i-s] if 0 <= i-s < len(b) else 0) for i in range(max(len(a), len(b)+s))]
    get = lambda x, w: K.get((x, w), [])
    for w in P:
        if swaps(w) == 0: K[w, w] = [1]; continue
        i = next(i for i in range(n-1) if w[i] > w[i+1]); v = turn(w, i)
        for x in below[w]:
            y = turn(x, i); lo, hi = (y, x) if swaps(y) < swaps(x) else (x, y); p = add(get(lo, v), get(hi, v), 1, 1)
            for z in below[v]:
                d = swaps(v)-swaps(z)
                if d % 2 and swaps(turn(z, i)) < swaps(z) and x in below[z]:
                    m = get(z, v); m = m[(d-1)//2] if len(m) > (d-1)//2 else 0
                    if m: p = add(p, get(x, z), -m, (d+1)//2)
            while p and p[-1] == 0: p.pop()
            K[x, w] = p
    return K, below
def moved_type(w): return tuple(loops([x+1 for x in w]))

@check('stanley-10')
def _(f):
    rows = [[1, 1, 1], [1, -1, 1], [3-1, 1-1, 0-1]]; assert f['rows'] == rows == [[chi(l, m) for m in ((1, 1, 1), (2, 1), (3,))] for l in ((3,), (1, 1, 1), (2, 1))]
    L = [(3,), (1, 1, 1), (2, 1)]; assert f['ss'] == [[1, 1, 1], [int(kronecker(L[1], L[1], c)) for c in L]] == [[1, 1, 1], [1, 0, 0]] and f['tt'] == [[4, 0, 1], [int(kronecker(L[2], L[2], c)) for c in L]] == [[4, 0, 1], [1, 1, 1]]
    assert max(kronecker(a, b, c) for a in parts(6) for b in parts(6) for c in parts(6)) == f['six']
    for n in range(3, 8):
        for l in parts(n): assert kronecker(l, (n-1, 1), l) == len(set(l))-1
    assert f['corners'] == [[3, 2, 1], 3, 2] and all(kronecker(a, b, c).denominator == 1 and kronecker(a, b, c) >= 0 for a in parts(6) for b in parts(6) for c in parts(6))

@check('stanley-11')
def _(f):
    from sympy import symbols, cancel, expand, sympify
    x, y, z = v = symbols('x y z'); read = lambda s: sympify(s.replace('x²y', 'x**2*y').replace('x²', 'x**2').replace('xy', 'x*y'), locals={'x': x, 'y': y, 'z': z}); G = {w: read(p) for w, p in f['all']}
    assert len(G) == 6 and G['321'] == x**2*y and G['123'] == 1 and expand(G['213']*G['132']-G['312']-G['231']) == 0 and expand(read(f['product'])-G['312']-G['231']) == 0
    for a, b, i in f['ways']: s = {v[i]: v[i+1], v[i+1]: v[i]}; assert b == a[:i]+a[i+1]+a[i]+a[i+2:] and a[i] > a[i+1] and cancel((G[a]-G[a].subs(s, simultaneous=True))/(v[i]-v[i+1])-G[b]) == 0
    for w, c in f['smaller']: assert c == [sum(q < p for q in w[i+1:]) for i, p in enumerate(w)] and G[w] == math.prod(v[i]**k for i, k in enumerate(c))
    assert {(a, b) for a, b, _ in f['ways']} == {(a, a[:i]+a[i+1]+a[i]+a[i+2:]) for a in map(''.join, permutations('123')) for i in (0, 1) if a[i] > a[i+1]} and len(f['ways']) == 6

@check('stanley-12')
def _(f):
    assert f['three'] == [[1, 1, 1], [1, -1, 1], [2, 0, -1]] and f['sums3'] == [sum(r) for r in f['three']] == [3, 1, 1]
    P = list(parts(4)); assert f['four'] == [[chi(l, m) for m in P[::-1]] for l in P] and f['sums4'] == [sum(r) for r in f['four']] == [5, 2, 3, 2, 1]
    moved = lambda m: sum(v for v in m if v > 1); far = [chi((4, 2), m) for m in parts(6) if moved(m) > 3]
    assert sorted(v for v, _ in f['rule']) == sorted(far) and all(abs(v) <= b for v, b in f['rule']) and sum(b for _, b in f['rule']) == 10 and sum(chi((4, 2), m) for m in parts(6) if moved(m) <= 3) == 12 and sum(chi((4, 2), m) for m in parts(6)) == 15 == 2+sum(v+b for v, b in f['rule'])
    for w, u in f['renamed']: t = [1, 0, 2]; assert [t[w[t[i]]] for i in range(3)] == u
    for n in (3, 4, 5):                                      # how often each row is in the moving around of the shuffles
        S = list(permutations(range(n))); same = Counter()
        for w in S: same[moved_type(w)] += sum(all(w[u[i]] == u[w[i]] for i in range(n)) for u in S)
        for l in parts(n): assert Fraction(sum(v*chi(l, m) for m, v in same.items()), math.factorial(n)) == sum(chi(l, m) for m in parts(n))

@check('stanley-13')
def _(f):
    def blocks(rows):                                        # weights of Schur's blocks, from fillings: take off the biggest shapes first
        n = sum(rows); W = {}
        for l in parts(n):
            entries = [i+1 for i, v in enumerate(l) for _ in range(v)]; C = Counter()
            for w in set(permutations(entries)): it = iter(w); C[tuple(fill_scores([[next(it) for _ in range(v)] for v in rows[::-1]]))] += 1
            for m in W:
                k = len([1 for _ in fillings_of(m, l)])
                for e, c in W[m].items(): C[e] -= k*c
            W[l] = {e: c for e, c in C.items() if c}
        return W
    def fillings_of(shape, content):                         # rows never go down, columns go up
        cells = [(i, j) for i, v in enumerate(shape) for j in range(v)]
        def go(T, left):
            if len(T) == len(cells): yield T; return
            i, j = cells[len(T)]
            for v, c in enumerate(left, 1):
                if c and (j == 0 or T[i, j-1] <= v) and (i == 0 or T[i-1, j] < v): yield from go({**T, (i, j): v}, left[:v-1]+(c-1,)+left[v:])
        yield from go({}, tuple(content))
    for rows, got in (((2, 1), f['corner']), ((2, 2), f['square'])):
        W = blocks(rows); assert [tuple(l) for l, _ in got] == list(parts(sum(rows))) and all(Counter(map(tuple, w)) == W[tuple(l)] for l, w in got)
    assert f['values'] == [1, 5, 6] and f['sizes'] == [len(list(tableaux(l))) for l in parts(3)] == [1, 2, 1]
    from sympy import symbols, Matrix, Poly, diff, expand
    X, Y = symbols('x1:4'), symbols('y1:4'); D = expand(Matrix(3, 3, lambda i, j: (1, X[i], Y[i])[j]).det()); space, new = [D], [D]   # all slopes, again and again
    while new: new = [d for p in new for v in X+Y for d in [diff(p, v)] if d != 0]; space += new
    def degree(p): m = Poly(p, *X, *Y).monoms()[0]; return sum(m[:3]), sum(m[3:])
    size = {}
    for d in {degree(p) for p in space}:
        P = [Poly(p, *X, *Y).as_dict() for p in space if degree(p) == d]; M = sorted({m for p in P for m in p}); size[d] = Matrix([[p.get(m, 0) for m in M] for p in P]).rank()
    assert size == Counter(map(tuple, f['pieces'])) and sum(size.values()) == 6

@check('stanley-14')
def _(f):
    # Fill the square's four cells with two dominoes in every way, then number them by the rules.
    cells = [(0, 0), (0, 1), (1, 0), (1, 1)]; ways = [(a, b) for a, b in combinations([frozenset(c) for c in combinations(cells, 2) if sum(abs(p-q) for p, q in zip(*c)) == 1], 2) if not a & b]; assert len(ways) == 2
    def score(top):
        out = []
        for w in ways:
            for l in product(range(1, top+1), repeat=2):
                at = {c: l[i] for i, d in enumerate(w) for c in d}; tile = {c: i for i, d in enumerate(w) for c in d}
                if all(tile[0, j] == tile[1, j] or at[0, j] < at[1, j] for j in (0, 1)) and all(tile[i, 0] == tile[i, 1] or at[i, 0] <= at[i, 1] for i in (0, 1)): out.append([sum(Fraction(len({c[0] for c in d})-1, 2) for d in w)]+[l.count(v) for v in range(1, top+1)])
        return out
    two = score(2); assert sorted(two) == sorted(f['scores']) and len(two) == 4 and sorted([q, b, a] for q, a, b in two) == sorted(two)
    assert [t for t in f['tiles']] == [['flat', [1, 2]], ['tall', [1, 1]], ['tall', [1, 2]], ['tall', [2, 2]]]
    three = score(3); assert [sum(s[0] == q for s in three) for q in (0, 1)] == f['many'] == [3, 6] and all(Counter(map(tuple, three)) == Counter((s[0],)+tuple(s[i] for i in p) for s in three) for p in permutations((1, 2, 3)))

@check('stanley-15')
def _(f):
    P, up = layered(4); K, below = kl_polynomials(4); t = lambda w: tuple(map(int, w)); assert f['layers'] == [sum(swaps(w) == h for w in P) for h in range(7)] and f['links'] == sum(map(len, up.values()))
    way = [t(w) for w in f['way']]; assert [swaps(w) for w in way] == [0, 1, 2, 3, 4] and all(sum(a != b for a, b in zip(u, v)) == 2 and any(v == u[:i]+(u[i+1], u[i])+u[i+2:] for i in range(3)) for u, v in zip(way, way[1:]))
    values = Counter(tuple(p) for p in K.values()); assert set(values) == {(1,), (1, 1)} and values[1, 1] == f['special'] == 6 and values[1,] > 100 and K[t(f['pair'][0]), t(f['pair'][1])] == f['pair'][2]
    five, _ = kl_polynomials(5); assert all(c >= 0 for p in five.values() for c in p) and max(max(p) for p in five.values()) > 1

@check('stanley-16')
def _(f):
    t = lambda w: tuple(map(int, w))
    for n, a, b in ((3, '123', '231'), (4, '1234', '3412')):
        P, up = layered(n); K, below = kl_polynomials(n); mid = {w for w in P if t(a) in below[w] and w in below[t(b)]}
        if n == 3: assert f['layers'] == [sum(swaps(w) == h for w in P) for h in range(4)] == [1, 2, 2, 1] and mid == set(map(t, f['diamond'])) and {(t(p), t(q)) for p, q in f['routes']} == {(p, q) for p in mid for q in up[p] if q in mid} and len(mid) == 4
        else: assert len(mid)-2 == f['middle'] == 12
        assert [a, b, K[t(a), t(b)]] in f['polys']
    assert all(p[0] == 1 for p in kl_polynomials(4)[0].values())

@check('stanley-17')
def _(f):
    def det(M): return M[0][0] if len(M) == 1 else sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)))
    M = f['three']; small = [[list(r), list(c), det([[M[i][j] for j in c] for i in r])] for k in (1, 2, 3) for r in combinations(range(3), k) for c in combinations(range(3), k)]; assert small == f['subs'] and len(small) == 19 and min(s[2] for s in small) >= 0 and det(f['two']) == 3
    # The weights: write the sum of all x_i² x_j (or x_i²) with power sums. m21 = p2 p1 − p3 and m2 = p2. The weight on a type is its number times the size of its centre.
    centre = lambda mu: math.prod(i**c*math.factorial(c) for i, c in Counter(mu).items()); w3 = {(1, 1, 1): 0, (2, 1): centre((2, 1)), (3,): -centre((3,))}; assert w3 == {(1, 1, 1): 0, (2, 1): 2, (3,): -3} and centre((2,)) == 2
    x = (2, 5, 11); p = lambda k: sum(v**k for v in x); assert p(2)*p(1)-p(3) == sum(a*a*b for a, b in permutations(x, 2))
    for w, v, k in f['products']: assert v == math.prod(M[i][j] for i, j in enumerate(w)) and k == w3[moved_type(w)]
    assert len(f['products']) == 6 and f['swaps'] == 17 and f['turns'] == 6 and f['total'] == sum(v*k for _, v, k in f['products']) == 16

def kostka(l, mu):
    """Fillings of the shape l with mu[0] ones, mu[1] twos …: take the biggest number off, never two in one column."""
    l = [v for v in l if v]; mu = [v for v in mu if v]
    if not mu: return int(not l)
    low = l[1:]+[0]; return sum(kostka([a-t for a, t in zip(l, take)], mu[:-1]) for take in product(*(range(a-b+1) for a, b in zip(l, low))) if sum(take) == mu[-1])
def real_roots(c):
    """How many different real roots, by Sturm's rule. c: the numbers for 1, x, x² …"""
    def cut(p):
        while p and p[-1] == 0: p.pop()
        return p
    def rest(a, b):
        a = a[:]
        while len(a) >= len(b): t = a[-1]/b[-1]; a = [v-t*b[i-len(a)+len(b)] if i >= len(a)-len(b) else v for i, v in enumerate(a)][:-1]
        return cut(a)
    p = cut([Fraction(v) for v in c]); row = [p, cut([i*v for i, v in enumerate(p)][1:])]
    while row[-1]: row.append([-v for v in rest(row[-2], row[-1])])
    row.pop(); turns = lambda s: sum(a*b < 0 for a, b in zip(s, s[1:])); return turns([q[-1]*(-1)**(len(q)-1) for q in row])-turns([q[-1] for q in row])
def colour_sum(n, edges, x):
    """Add the product of the letters over all colourings where joined dots differ."""
    total = 0
    for c in product(range(len(x)), repeat=n):
        if all(c[a] != c[b] for a, b in edges): total += math.prod(x[i] for i in c)
    return total
def blocks_e(x): return [sum(math.prod(c) for c in combinations(x, k)) for k in range(len(x)+1)]

@check('stanley-18')
def _(f):
    def mixed(l, weight):
        out = Counter()
        for w in permutations(range(len(l))):
            mu = [l[i]-i+w[i] for i in range(len(l))]; k = weight[moved_type(w)]
            if min(mu) >= 0 and k:
                for s in parts(sum(l)): out[s] += k*kostka(s, mu)
        return {s: k for s, k in out.items() if k}
    assert f['two'] == [[1, 2], [0, 1]] and mixed((1, 1), {(1, 1): 1, (2,): -1}) == {(1, 1): 1} and f['grid'] == [[3, 4, 5], [1, 2, 3], [-1, 0, 1]]
    assert mixed((3, 2, 1), {(1, 1, 1): 0, (2, 1): 2, (3,): -3}) == {tuple(s): k for s, k in f['result']}
    for l in parts(5): assert mixed(l, {t: (-1)**(len(l)-len(t)) for t in parts(len(l))}) == {l: 1}      # signs give back the shape itself

@check('stanley-19')
def _(f):
    # The shuffles with a dial q act on words, such as aab. Mixing the sums of their diagonals gives the 'monomial' recipe for a shape.
    def diagonal(w, q, mu):
        w = list(w); word = []; start = sorted(set(permutations([i for i, v in enumerate(mu) for _ in range(v)]))); total = 0
        while falls(w): i = falls(w)[0]-1; w[i], w[i+1] = w[i+1], w[i]; word.append(i)
        for b in start:
            v = {b: 1}
            for i in word:
                new = Counter()
                for c, x in v.items():
                    s = c[:i]+(c[i+1], c[i])+c[i+2:]
                    if c[i] == c[i+1]: new[c] += q*x
                    elif c[i] < c[i+1]: new[s] += x
                    else: new[s] += q*x; new[c] += (q-1)*x
                v = new
            total += v.get(b, 0)
        return total
    for l, name, row, first in f['examples']:
        w = tuple(map(int, name)); K, below = kl_polynomials(len(w)); n = len(w)
        for q in (1, 2, 3, 4):
            whole = lru_cache(None)(lambda mu: sum(sum(c*q**i for i, c in enumerate(K[u, w]))*diagonal(u, q, mu) for u in below[w]))
            def pure(s):
                out = 0
                for p in permutations(range(len(s))):
                    mu = [s[i]-i+p[i] for i in range(len(s))]
                    if min(mu) >= 0: out += (-1)**swaps(p)*whole(tuple(sorted((v for v in mu if v), reverse=True)))
                return out
            monomial = lru_cache(None)(lambda s: pure(s)-sum(kostka(s, m)*monomial(m) for m in parts(n) if m < s and kostka(s, m)))
            assert monomial(tuple(l)) == sum(c*q**(i+first) for i, c in enumerate(row)), name
        assert row == row[::-1]
    assert f['counts'] == [[n, len(list(parts(n))), math.factorial(n)] for n in range(2, 11)] and f['cases'] == 42*math.factorial(10) == 152409600 and f['eleven'] == [56, 11]

@check('stanley-20')
def _(f):
    A = [w for w in permutations(range(1, 5)) if w.index(1) < w.index(2) and w.index(3) < w.index(4)]; assert sorted(map(tuple, f['orders'])) == sorted(A) and f['drops'] == [len(falls(w)) for w in f['orders']] and f['piles'] == [1, 4, 1]
    @lru_cache(None)
    def merge(a, b, last, rule):                               # drops when two lines of 11 jobs are put together; rule: job 12 before job 11
        if a == b == 11: return (1,)
        out = Counter()
        if a < 11 and not (rule and a == 10 and b == 0):
            for d, c in enumerate(merge(a+1, b, 0, rule)): out[d+last] += c
        if b < 11:
            for d, c in enumerate(merge(a, b+1, 1, rule)): out[d] += c
        return tuple(out[d] for d in range(max(out)+1))
    big, less = merge(0, 0, 0, 0), merge(0, 0, 0, 1); assert list(big) == f['big'] and less == (0,)+big[1:] and real_roots([1, 4, 1]) == real_roots([0, 4, 1]) == 2
    assert real_roots(big) == 11 and real_roots(less) == 9 and [w for w in A if w.index(3) > w.index(2)] == [(1, 2, 3, 4)]
    at = lambda c, x: sum(v*x**i for i, v in enumerate(c)); x, top = f['hill']; assert abs(at(big, x)-top) < 1e-9 and round(top, 2) == .92 and round(x, 3) == -.109 and abs(at(less, x)-f['less']) < 1e-9 and f['less'] < 0 and at(big, x-.001) < top > at(big, x+.001)
    assert all(abs(at([1, 4, 1], r)) < 1e-9 for r in f['roots']) and at(big, -.17) < 0 and max(at(less, -.17+i*.0001) for i in range(1040)) < 0

@check('stanley-21')
def _(f):
    path, claw = [(0, 1), (1, 2)], [(0, 1), (0, 2), (0, 3)]; C = [c for c in product(range(3), repeat=3) if c[0] != c[1] != c[2]]
    assert len(C) == f['colourings'] == 12 and [sum(len(set(c)) == k for c in C) for k in (3, 2)] == [f['all'], f['two']]
    for x in product((1, 2, 5), (3, 7), (4, 11), (6, 13)):
        e = blocks_e(x); assert colour_sum(3, path, x) == f['path']['2,1']*e[2]*e[1]+f['path']['3']*e[3]
        assert colour_sum(4, claw, x) == e[2]*e[1]**2+f['claw']['2,2']*e[2]**2+5*e[3]*e[1]+4*e[4]
    S = f['sticks']; assert f['joins'] == [[i, j] for i, j in combinations(range(len(S)), 2) if S[j] < S[i]+f['length']] == [[0, 1], [1, 2], [2, 3], [3, 4]]
    # The pictures from rules: join two things that no rule compares.
    assert {frozenset(p) for p in combinations('abc', 2)}-{frozenset('ac')} == {frozenset('ab'), frozenset('bc')} and {frozenset(p) for p in combinations('abcd', 2)}-{frozenset(p) for p in combinations('abc', 2)} == {frozenset('ad'), frozenset('bd'), frozenset('cd')}

def ups(l):
    """All fillings of a shape with 1, 2, 3 that never fall along a row and rise down a column, for a shape with at most 3 rows."""
    cells = [(i, j) for i, v in enumerate(l) for j in range(v)]; return [t for t in (dict(zip(cells, c)) for c in product((1, 2, 3), repeat=len(cells))) if all((i, j-1) not in t or t[i, j-1] <= t[i, j] for i, j in cells) and all((i-1, j) not in t or t[i-1, j] < t[i, j] for i, j in cells)]
def permanent(M): return sum(math.prod(M[i][j] for i, j in enumerate(w)) for w in permutations(range(len(M))))
def with_x(M):
    """The numbers for 1, x, x² … in the permanent after x is added everywhere: pick the places that keep their number."""
    n = len(M); out = [0]*(n+1)
    for w in permutations(range(n)):
        for k in range(n+1): out[n-k] += sum(math.prod(M[i][w[i]] for i in c) for c in combinations(range(n), k))
    return out

@check('stanley-22')
def _(f):
    path, claw = [(0, 1), (1, 2)], [(0, 1), (0, 2), (0, 3)]; assert f['colourings'] == 12 and sorted(map(tuple, f['fillings'])) == sorted((t[0, 0], t[0, 1], t[1, 0]) for t in ups((2, 1))) and len(f['fillings']) == 8 and len(ups((1, 1, 1))) == 1
    def sum_of(n, E, k):                                        # colourings with k colours, sorted by how often each colour comes
        return Counter(tuple(c.count(i) for i in range(k)) for c in product(range(k), repeat=n) if all(c[a] != c[b] for a, b in E))
    assert in_shapes(sum_of(3, path, 3), 3) == {(2, 1): 1, (1, 1, 1): 4} == {tuple(map(int, s.split(','))): k for s, k in f['path'].items()} and in_shapes(sum_of(4, claw, 4), 4)[2, 2] == f['claw']['2,2'] == -1
    H = [tuple(e) for e in f['start']]; deg = Counter(v for e in H for v in e); assert len(H) == 12 and len(deg) == 10 and sorted(deg.values()) == [1, 1, 2, 2, 2, 2, 3, 3, 4, 4]
    J = {(i, j) for i, j in combinations(range(12), 2) if set(H[i]) & set(H[j])}; assert J == set(map(tuple, f['joins'])); near = [{j for j in range(12) if (min(i, j), max(i, j)) in J} for i in range(12)]
    assert not any(all((a, b) not in J for a, b in combinations(t, 2)) for i in range(12) for t in combinations(sorted(near[i]), 3))      # no claw
    free = [set(c) for k in range(1, 6) for c in combinations(range(12), k) if all(p not in J for p in combinations(c, 2))]
    @lru_cache(None)
    def ways_to(left, c): return int(not left) if not c else sum(ways_to(left-frozenset(S), c[1:]) for S in free if len(S) == c[0] and S <= left)
    terms = {}
    for w in permutations(range(4)):
        c = tuple(3-i+v for i, v in enumerate(w)); n = ways_to(frozenset(range(12)), tuple(v for v in c if v)) if min(c) >= 0 else 0
        if n: terms[c] = (-1)**swaps(w)*n
    assert max(map(len, free)) == 4 and terms == {tuple(c): n for c, n in f['terms']} and f['total'] == sum(terms.values()) == -64 and terms[3, 3, 3, 3] == 768 and len(terms) == 5
    e = f['example']; assert Counter(e) == {0: 3, 1: 3, 2: 3, 3: 3} and all(e[a] != e[b] for a, b in J)

@check('stanley-23')
def _(f):
    def apart(n, E): c = [sum(all(p not in E and p[::-1] not in E for p in combinations(s, 2)) for s in combinations(range(n), k)) for k in range(n+1)]; return c[:max(i for i, v in enumerate(c) if v)+1]
    path, claw, ring = {(0, 1), (1, 2)}, {(0, 1), (0, 2), (0, 3)}, {(i, (i+1) % 6) for i in range(6)}
    assert [apart(3, path), apart(4, claw), apart(6, ring)] == [f['path'], f['claw'], f['ring']] == [[1, 3, 1], [1, 4, 3, 1], [1, 6, 9, 2]] and [real_roots(c) for c in (f['path'], f['claw'], f['ring'])] == [2, 1, 3] == [len(r) for r in f['roots']]
    at = lambda c, x: sum(v*x**i for i, v in enumerate(c)); assert all(abs(at(f[k], x)) < 1e-6 for k, r in zip(('path', 'claw', 'ring'), f['roots']) for x in r) and [round(x, 2) for x in f['roots'][0]] == [-2.62, -.38]
    a, b = f['split']; assert [x+y for x, y in zip(a+[0], b)] == f['path'] and a == apart(2, {(0, 1)}) and b == [0]+apart(1, set()) and all(real_roots([x+t*y for x, y in zip(a+[0], b)]) == 2 for t in (Fraction(1, 9), 1, 2, 4, 50))
    p, q = f['risky']; assert p == [2, -3, 1] and q == [2, 3, 1] and real_roots(p) == real_roots(q) == 2 and real_roots([x+y for x, y in zip(p, q)]) == 0

@check('stanley-24')
def _(f):
    A, B, D = f['two'], f['bad'], f['big']; climbs = lambda M: all(x <= y for r, s in zip(M, M[1:]) for x, y in zip(r, s)); assert climbs(A) and climbs(D) and not climbs(B) and [with_x(M) for M in (A, B, D)] == f['polys'] and f['polys'][:2] == [[2, 6, 2], [6, 6, 2]]
    assert permanent(A) == 2 and sum(f['products']) == permanent(D) == permanent(D[::-1]) == 11 and len(f['products']) == 6 and [real_roots(c) for c in f['polys']] == [2, 0, 3] and [len(r) for r in f['roots']] == [2, 3]
    at = lambda c, x: sum(v*x**i for i, v in enumerate(c)); assert all(abs(at(c, x)) < 1e-6 for c, r in zip((f['polys'][0], f['polys'][2]), f['roots']) for x in r)
    for z, w in f['dials']:
        z, w = complex(*z), complex(*w); assert abs(permanent([[2+w, 3+z], [w, 1+z]])) < 1e-9 and z.imag > 0 > w.imag
    for i in range(60): z = complex(-1.6+.5*math.sin(i*.2), .3+i/60); w = -(z+1)/(z+2); assert w.imag < 0

@check('stanley-25')
def _(f):
    def pieces(n, E):
        r = list(range(n))
        for a, b in E: x, y = r[a], r[b]; r = [y if v == x else v for v in r]
        return r
    def three(n):
        E = list(combinations(range(n), 2)); S = [c for k in range(len(E)+1) for c in combinations(E, k)]; rank = lambda c: n-len(set(pieces(n, c)))
        no_loop = [sum(len(c) == rank(c) == k for c in S) for k in range(n)]; full = [sum(rank(c) == k and all(rank(c+(e,)) > k for e in E if e not in c) for c in S) for k in range(n)]
        colours = [0]*(n+1)
        for c in S: colours[len(set(pieces(n, c)))] += (-1)**len(c)      # count all colourings, take away the ones with a wrong line, and so on
        for t in range(6): assert sum(v*t**i for i, v in enumerate(colours)) == sum(len(set(c)) == n for c in product(range(t), repeat=n))
        return [no_loop, colours[:0:-1], full]
    assert three(3) == f['lists']['triangle'] == [[1, 3, 3], [1, -3, 2], [1, 3, 1]] and three(4) == f['lists']['four'] == [[1, 6, 15, 16], [1, -6, 11, -6], [1, 6, 7, 1]]
    smooth = lambda l: all(b*b >= abs(a*c) for a, b, c in zip(l, l[1:], l[2:])); peak = lambda l: not any(l[i] > l[j] < l[k] for i, j, k in combinations(range(len(l)), 3))
    assert all(smooth(l) for v in f['lists'].values() for l in v) and [smooth(l) for l in f['smooth']] == [True, False] and all(map(peak, f['smooth'])) and not peak(f['sketch'])

# ---------------------------------------------------------------- Simon's Six
from six_text import records as SIX
def six_table(k): return [[float(str(x).strip('%').replace(',', '')) if str(x).strip('%').replace(',', '').replace('.', '').isdigit() else x for x in r] for r in SIX[k]['table'][1:]]

@check('ss-01')
def _(f):
    # The table again, from fixed points: characters of S4 as products and sums of permutation characters.
    mus = [(1, 1, 1, 1), (2, 1, 1), (2, 2), (3, 1), (4,)]; size = [1, 6, 3, 8, 6]; T = f['table']
    fix = [m.count(1) for m in mus]; sign = [(-1)**sum(k-1 for k in m) for m in mus]; two = [m.count(1)*(m.count(1)-1)//2+m.count(2) for m in mus]
    assert T[0] == [1]*5 and T[1] == [a-1 for a in fix] and T[2] == [a-b for a, b in zip(two, fix)] and T[3] == [(a-1)*b for a, b in zip(fix, sign)] and T[4] == sign
    assert all(sum(s*a*b for s, a, b in zip(size, T[i], T[j])) == 24*(i == j) for i in range(5) for j in range(5))
    kept = sum(all(T[i][j] for i in r for j in c) for r in combinations(range(5), 2) for c in combinations(range(5), 2))
    assert kept == f['kept'] == 48 and f['all'] == 100 and [any(T[i][j] == 0 for i in r for j in c) for r, c in f['picks']] == [True, False]
    assert f['runs'] == six_table(0) and f['total'] in SIX[0]['introdata']

@check('ss-02')
def _(f):
    def sizes(E, cut):
        G = defaultdict(list); [(G[a].append(b), G[b].append(a)) for i, (a, b) in enumerate(E) if i not in cut]; seen = set(); out = []
        for v in range(10):
            if v not in seen:
                todo = [v]; seen.add(v); n = 0
                while todo: u = todo.pop(); n += 1; new = [w for w in G[u] if w not in seen]; seen.update(new); todo += new
                out.append(n)
        return ' + '.join(map(str, sorted(out)))
    deck = lambda E, k: Counter(sizes(E, c) for c in combinations(range(9), k)); a, b = f['a'], f['b']
    assert sizes(a, ()) == sizes(b, ()) == '10'
    assert [deck(a, 3)[f['key']], deck(b, 3)[f['key']]] == f['three'] == [21, 20] and deck(a, 3) != deck(b, 3) and deck(a, 4) == deck(b, 4) and f['same']
    assert sorted(deck(a, 4).items()) == [tuple(x) for x in f['four']] and f['ways'] == [84, 126] and f'{f["tested"]:,}' in SIX[1]['introdata']

@check('ss-03')
def _(f):
    ok = [''.join(p) for p in permutations('ABCDEX') if max(p.index(x) for x in 'ABC') < p.index('D') < p.index('E')]
    assert sorted(ok) == sorted(f['orders']) and len(ok) == 36 and sum(o.index('X') < o.index('A') for o in ok) == f['xa'] == 12 and sum(o.index('B') < o.index('C') for o in ok) == f['bc'] == 18
    assert [[int(x) for x in r] for r in six_table(2)] == f['rows'] and all(b == a//2 for a, b, _ in f['rows']) and f['rows'][-1][1:] == [4, 4]

@check('ss-04')
def _(f):
    base = [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (1, -1, 1), (1, -1, 2), (1, 0, 3), (1, 0, 4)]; data = json.loads((ROOT/'simons-six/experiments/hats.json').read_text())
    for n in (4, 6, 8):
        assert f['pack'][str(n)] == data[str(n)]; used = []
        for q in f['pack'][str(n)]:
            w, r = divmod(q, n*n); a, b = divmod(r, n)
            for i, j, k in base:
                if w >= 6: i, j, k = i, -i-j, -k
                for _ in range(w % 6): i, j, k = -j, i+j, k+1
                used.append(((i+a) % n, (j+b) % n, k % 6))
        assert len(set(used)) == len(used) and [len(used)//8, len(used), 6*n*n-len(used)] == f['num'][str(n)]
    assert [[n, h, 6*n*n-8*h] for n, h, _ in f['known']] == f['known'] and len(data['12']) == 106 and [r[2] for r in SIX[3]['table'][1:]] == [h for _, h, _ in f['known']]
    F = [1, 1]
    while len(F) < 7: F.append(F[-1]+F[-2])
    assert f['sides'] == [4*x for x in F[1:7]] and all(6*n*n % 8 == 0 for n in range(2, 60, 2))

@check('ss-05')
def _(f):
    for R, L, odd in ((f['six'], f['links6'], f['odd6']), (f['seven'], f['links7'], f['odd7'])):
        n = len(R); assert all(len(set(r)) == n for r in R) and all(len(set(c)) == n for c in zip(*R)); links = []
        def loops(p):
            seen = set(); k = 0
            for v in range(n):
                k += v not in seen
                while v not in seen: seen.add(v); v = p[v]
            return k
        for i, j in combinations(range(n), 2):
            p = [0]*n
            for a, b in zip(R[i], R[j]): p[int(a)-1] = int(b)-1
            if loops(p) == 1: links.append([i, j])
        assert links == L and [(n-loops([int(x)-1 for x in r])) % 2 for r in R] == odd and all((odd[a] != odd[b]) == (n == 6) for a, b in L)
    a, b = (f['six'][i] for i in f['pair']); t = f['trip']; assert len(set(t)) == 6 and all(b[a.index(t[i])] == t[(i+1) % 6] for i in range(6))
    assert abs(f['rho']-(1-math.exp(-math.e*f['rho']))) < 1e-9 and round(100*f['rho']) == 92 and round(50*f['rho']) == 46 and f['sim'] == six_table(4)[2:]

@check('ss-06')
def _(f):
    W = [p for p in permutations(range(8)) if len({p[i]+i for i in range(8)}) == len({p[i]-i for i in range(8)}) == 8]; near = lambda p: [[i, j] for i, j in combinations(range(8), 2) if {j-i, abs(p[i]-p[j])} == {1, 2}]
    H = Counter(len(near(p)) for p in W); assert len(W) == f['ways'] == 92 and [H[i] for i in range(max(H)+1)] == f['hist'] and abs(sum(k*v for k, v in H.items())/92-f['mean']) < 1e-9 and tuple(f['best']) in W and near(f['best']) == f['bestLinks']
    T = six_table(5); assert T[0][1:] == f['at16'] and T[2][1:] == f['at240'] and f'{f["ways16"]:,}' in SIX[5]['introdata'] and all(abs(v-math.exp(-4)*4**k/math.factorial(k)) < 1e-12 for k, v in enumerate(f['rain']))


if __name__ == '__main__':
    js = r'''const fs=require('fs'),vm=require('vm'),d=process.argv[1],window={},page=vm.createContext({window});vm.runInContext(fs.readFileSync(d+'kit.js','utf8'),page);page.films=window.films;
    for(const n of fs.readdirSync(d))if(!['kit.js','list.js','stage.js'].includes(n))vm.runInContext(fs.readFileSync(d+n,'utf8'),page,{filename:n});
    console.log(JSON.stringify(Object.fromEntries(Object.entries(window.films.FILMS).filter(([,f])=>!f.logic).map(([k,f])=>[k,f.facts??null]))))'''
    r = subprocess.run(['node', '-e', js, str(ROOT/'assets/films')+'/'], text=True, capture_output=True); assert r.returncode == 0, r.stderr[-900:]
    facts = json.loads(r.stdout); wanted = sys.argv[1:] or sorted(facts)
    left = [n for n in wanted if n not in CHECKS or facts[n] is None]
    global one
    def one(name): CHECKS[name](facts[name]); return name
    with multiprocessing.get_context('fork').Pool(4) as pool:
        for name in pool.imap(one, [n for n in wanted if n not in left], chunksize=1): print('ok  ', name)
    print(len(wanted)-len(left), 'films agree with their own calculation'); assert not left, 'no check for '+' '.join(left)
