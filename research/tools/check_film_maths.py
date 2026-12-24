#!/usr/bin/env python3
"""Checks the numbers and pictures in the films (assets/films).

Each film hands out the facts that it shows. For every one of them, this file works out the answer again
from the definitions, in its own way, and compares. Usage: check_film_maths.py [id ...]
The first five films (OPAC-001, 018, 038, Other-01, 13) have their own check, check_play.py.
"""
import json, math, subprocess, sys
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

if __name__ == '__main__':
    js = r'''const fs=require('fs'),vm=require('vm'),d=process.argv[1],window={},page=vm.createContext({window});vm.runInContext(fs.readFileSync(d+'kit.js','utf8'),page);page.films=window.films;
    for(const n of fs.readdirSync(d))if(!['kit.js','list.js'].includes(n))vm.runInContext(fs.readFileSync(d+n,'utf8'),page,{filename:n});
    console.log(JSON.stringify(Object.fromEntries(Object.entries(window.films.FILMS).filter(([,f])=>!f.logic).map(([k,f])=>[k,f.facts??null]))))'''
    r = subprocess.run(['node', '-e', js, str(ROOT/'assets/films')+'/'], text=True, capture_output=True); assert r.returncode == 0, r.stderr[-900:]
    facts = json.loads(r.stdout); wanted = sys.argv[1:] or sorted(facts); left = []
    for name in wanted:
        if name not in CHECKS or facts[name] is None: left.append(name); continue
        CHECKS[name](facts[name]); print('ok  ', name)
    print(len(wanted)-len(left), 'films agree with their own calculation'); assert not left, 'no check for '+' '.join(left)
