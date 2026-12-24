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
