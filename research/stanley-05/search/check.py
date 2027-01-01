#!/usr/bin/env python3
"""Checks the two small complexes again, without Lean and without extra packages.

    python3 check.py

For each complex: the face numbers; that it and its vertex links have no homology
(ranks over four prime fields, and an explicit collapse); that every edge lies in an
empty triangle, which is the whole reason why no splitting exists; an exhaustive search for a
partition into rank-two intervals, with and without the rule that the lower ends form
a subcomplex. For the second complex also: that it is a 3-ball, and that the integer
coordinates place it in space without overlaps.
"""
import itertools, sys
sys.setrecursionlimit(10000)
SMALL = [tuple(map(int, t)) for t in '0123 0126 0137 0167 0236 0256 0347 0567 1237 1246 1357 1567 2346 2347'.split()]
BALL = [tuple(map(int, t)) for t in '0157 0358 0478 0578 1268 1278 1568 1578 2347 2356 2367 2678 3456 3458 3467 4568 4678'.split()]
POINTS = [(2, -1, 2), (0, 2, -1), (0, 2, -2), (-2, -1, -1), (1, -2, -2), (-1, 1, 2), (0, 0, -1), (2, 0, -2), (1, -1, 0)]

def closure(F): return {frozenset(s) for f in F for r in range(len(f) + 1) for s in itertools.combinations(f, r)}
def link(S, v): return {f - {v} for f in S if v in f}

def rank(M, p):
    piv = {}
    for r in M:
        while r:
            c = min(r)
            if c not in piv:
                i = pow(r[c], -1, p); piv[c] = {j: v * i % p for j, v in r.items()}; break
            t = r[c]
            for j, v in piv[c].items():
                w = (r.get(j, 0) - t * v) % p
                if w: r[j] = w
                else: r.pop(j, None)
    return len(piv)

def acyclic(S):
    by = {}
    for f in S: by.setdefault(len(f), []).append(f)
    for p in (2, 3, 5, 1000003):
        rk = {}
        for k in by:
            if k:
                ix = {f: i for i, f in enumerate(by[k - 1])}
                rk[k] = rank([{ix[f - {v}]: (-1) ** i % p for i, v in enumerate(sorted(f))} for f in by[k]], p)
        if any(len(by[k]) != rk.get(k, 0) + rk.get(k + 1, 0) for k in by): return False
    return True

def collapses(S):
    S = set(S)
    while S:
        for f in sorted(S, key=lambda f: (-len(f), sorted(f))):
            up = [g for g in S if f < g]
            if len(up) == 1 and len(up[0]) == len(f) + 1: S -= {f, up[0]}; break
        else: return False
    return True

def partition(S, closed):
    """Exhaustive search. Returns a list of intervals or None, and the number of positions visited."""
    V = frozenset().union(*S); B = []
    for f in S:
        for a, b in itertools.combinations(sorted(V - f), 2):
            if f | {a, b} in S: B.append((f, frozenset({f, f | {a}, f | {b}, f | {a, b}})))
    def ok(I, J):
        if I[1] & J[1]: return False
        return not closed or not (any(h != J[0] and h <= I[0] for h in J[1]) or any(h != I[0] and h <= J[0] for h in I[1]))
    good = {I: {J for J in B if ok(I, J)} for I in B}; visited = 0
    def go(left, alive, got):
        nonlocal visited; visited += 1
        if not left: return got
        by = {h: 0 for h in left}
        for I in alive:
            for h in I[1]: by[h] += 1
        h = min(left, key=lambda h: (by[h], len(h), sorted(h)))
        for I in sorted((I for I in alive if h in I[1]), key=lambda I: sorted(map(sorted, I[1]))):
            r = go(left - I[1], alive & good[I], got + [I])
            if r: return r
        return None
    return go(frozenset(S), frozenset(B), []), visited

def empty_triangles(S):
    """For each edge uv a vertex x joined to u and to v such that xuv is not a face, or None."""
    V = sorted(frozenset().union(*S))
    return {(u, v): next((x for x in V if x not in (u, v) and {x, u} in S and {x, v} in S and {x, u, v} not in S), None)
            for u, v in itertools.combinations(V, 2) if {u, v} in S}

def is_ball(F):
    """Every triangle in at most two tetrahedra, vertex links are discs, the boundary is a sphere; with a collapse this gives a ball."""
    tri = {}
    for f in F:
        for t in itertools.combinations(f, 3): tri[t] = tri.get(t, 0) + 1
    def surface(T):
        e = {}
        for t in T:
            for x in itertools.combinations(sorted(t), 2): e[x] = e.get(x, 0) + 1
        X = closure(T); nb = {}
        for a, b in e: nb.setdefault(a, set()).add(b); nb.setdefault(b, set()).add(a)
        def joined(nb):
            st = [next(iter(nb))]; seen = set(st)
            while st:
                for b in nb[st.pop()] - seen: seen.add(b); st.append(b)
            return len(seen) == len(nb)
        for v in nb:
            l = {}
            for t in T:
                if v in t: a, b = set(t) - {v}; l.setdefault(a, set()).add(b); l.setdefault(b, set()).add(a)
            if not joined(l): return None
        chi = sum((-1) ** (len(f) - 1) for f in X if f)
        return joined(nb) and max(e.values()) <= 2, chi, sum(v == 1 for v in e.values())
    if max(tri.values()) > 2: return False
    if surface([t for t in tri if tri[t] == 1]) != (True, 2, 0): return False
    for v in {v for f in F for v in f}:
        s = surface([tuple(set(f) - {v}) for f in F if v in f])
        if not s or not s[0] or s[1] != 1 or not s[2]: return False
    return True

def embeds(F, P):
    """Faces without a common vertex must not meet. For five points, that is read from their one affine relation."""
    S = closure(F)
    def det(a, b, c, d):
        x, y, z = ([P[q][i] - P[a][i] for i in range(3)] for q in (b, c, d))
        return (x[0] * (y[1] * z[2] - y[2] * z[1]) - x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0]))
    if any(det(*f) == 0 for f in F): return False
    for five in itertools.combinations(range(len(P)), 5):
        l = [(-1) ** i * det(*(five[:i] + five[i + 1:])) for i in range(5)]
        pos = frozenset(v for v, t in zip(five, l) if t > 0); neg = frozenset(v for v, t in zip(five, l) if t < 0)
        if not pos: # all five points in one plane: not decided by this test
            return None
        if pos in S and neg in S: return False
    return True

for name, F in (('8 vertices', SMALL), ('9 vertices', BALL)):
    S = closure(F); n = max(map(max, F)) + 1
    print(name, '- faces by size', [sum(len(f) == k for f in S) for k in range(5)], 'total', len(S))
    two = [S] + [link(S, v) for v in range(n)]
    print('  no homology in it and its vertex links:', all(map(acyclic, two)), ' all collapse:', all(map(collapses, two)))
    e = empty_triangles(S); print('  edges in an empty triangle: %d of %d' % (sum(x is not None for x in e.values()), len(e)), ' '.join('%d%d:%s' % (*a, x) for a, x in e.items()))
    r, k = partition(S, True); print('  partition with lower ends a subcomplex:', 'found' if r else 'none', '(%d positions searched)' % k)
    r, k = partition(S, False); print('  partition without that rule:', 'found, %d intervals' % len(r) if r else 'none')
    print('  a 3-ball:', is_ball(F))
print('coordinates give straight tetrahedra without overlaps:', embeds(BALL, POINTS))
