"""Checks for the Stanley-21 page: Hikita's box-dropping formula for colourings of interval graphs.
Run: python3 research/tools/originals/checks/stanley_21.py"""
from fractions import Fraction as Fr
from itertools import product, permutations, combinations
from math import factorial, prod
import sys

def parts(n, m=None):
    m = n if m is None else m
    if n == 0: return [()]
    return [(k,)+r for k in range(min(n, m), 0, -1) for r in parts(n-k, k)]
def qi(k, q): return Fr(k) if q == 1 else (Fr(q)**k-1)/(Fr(q)-1)
def qf(k, q): return prod((qi(i, q) for i in range(1, k+1)), start=Fr(1))
def hess(n):
    out = [()]
    for i in range(1, n+1): out = [e+(v,) for e in out for v in range(e[-1] if e else 0, i)]
    return out
def phi(red, W, c, q):
    return prod((qi(c-b, q) for b in red), start=Fr(1))/prod((qi(c-a, q) for a in W if a != c), start=Fr(1))
def step(state, r, q):
    """state: tuple of columns, each a tuple of labels. Returns [(new state, probability)]."""
    n = sum(map(len, state))+1; k = len(state)
    d = lambda i: 1 if i <= 0 else 0 if i > k or not state[i-1] else int(state[i-1][-1] > r)
    W = [i for i in range(1, k+3) if not d(i) and d(i-1)]; R = [i for i in range(1, k+3) if d(i) and not d(i-1)]
    out = []
    for c in W:
        s = list(state)
        while len(s) < c: s.append(())
        s[c-1] += (n,); out.append((tuple(s), phi(R, W, c, q)))
    assert sum(p for _, p in out) == 1 and (q <= 0 or all(p > 0 for _, p in out))
    return out
def run(e, q):
    D = {(): Fr(1)}
    for r in e:
        N = {}
        for s, p in D.items():
            for t, x in step(s, r, q): N[t] = N.get(t, 0)+p*x
        D = N
    return D
def shape(s):
    h = sorted(map(len, s), reverse=True); assert h == list(map(len, s))  # standard shape
    for a, b in zip(s, s[1:]): assert all(x < y for x, y in zip(a, b))
    return tuple(sum(1 for x in h if x > i) for i in range(h[0]))
def law(e, q):
    out = {}
    for s, p in run(e, q).items(): out[shape(s)] = out.get(shape(s), 0)+p
    return out
def mono(e, q):
    """coefficients of the chromatic function on monomials x^mu"""
    n = len(e); E = [(i, j) for j in range(1, n+1) for i in range(e[j-1]+1, j)]; out = {}
    for mu in parts(n):
        t = Fr(0)
        def rec(v, left, col, asc):
            nonlocal t
            if v > n: t += Fr(q)**asc; return
            nb = col[e[v-1]:v-1]
            for c, l in enumerate(left):
                if l and c not in nb:
                    rec(v+1, left[:c]+(l-1,)+left[c+1:], col+[c], asc+sum(1 for x in nb if x < c))
        rec(1, mu, [], 0); out[mu] = t
    return out
MEM = {}
def e2m(la, mu):
    """0-1 matrices with row sums la, column sums mu"""
    key = (la, tuple(sorted(mu)))
    if key in MEM: return MEM[key]
    if not la: r = int(not any(mu))
    else:
        r = 0
        idx = [i for i, x in enumerate(mu) if x]
        for S in combinations(idx, la[0]):
            r += e2m(la[1:], tuple(x-(i in S) for i, x in enumerate(mu)))
    MEM[key] = r; return r
def coeffs(e, q):
    n = len(e); M = mono(e, q); P = parts(n); c = {}
    # e_la has leading monomial la' ; solve by elimination, from mu largest in dominance = lex order
    conj = lambda l: tuple(sum(1 for x in l if x > i) for i in range(l[0]))
    for mu in P:
        la = conj(mu); c[la] = M[mu]  # e2m(la,mu)=1
        for m in P: M[m] -= c[la]*e2m(la, m)
    assert not any(M.values()); return c

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6; tot = 0
    for n in range(1, N+1):
        for q in ([1, 2, Fr(1, 3)] if n < 6 else [1, 2]):
            for e in hess(n):
                L = law(e, q); c = coeffs(e, q)
                for la in parts(n): assert c[la] == L.get(la, 0)*prod(qf(x, q) for x in la), (e, q, la)
                assert sum(c[la]/prod(qf(x, q) for x in la) for la in c) == 1
                assert all(x >= 0 for x in c.values()); tot += 1
        print('n', n, 'graphs', len(hess(n)), 'formula confirmed')
    print('graph and q pairs', tot)
    # modular triples and the uniqueness theorem (rank)
    for n in range(2, 8):
        H = hess(n); ix = {e: i for i, e in enumerate(H)}; q = Fr(2); rows = []; t1 = t2 = 0
        for e in H:
            for i in range(1, n+1):
                if i < n and e[i] == e[i-1]+1 and i not in e:
                    a = list(e); a[i] = e[i-1]; b = list(e); b[i-1] = e[i]
                    if tuple(b) in ix: rows.append((e, tuple(a), tuple(b))); t1 += 1
                r = e[i-1]
                if r >= 1 and e[r-1] == e[r]:
                    a = list(e); a[i-1] = r-1; b = list(e); b[i-1] = r+1
                    if tuple(a) in ix and tuple(b) in ix: rows.append((e, tuple(a), tuple(b))); t2 += 1
        if n <= 6:
            for q0 in (1, 2):
                C = {e: law(e, q0) for e in H}
                for e, a, b in rows:
                    for la in parts(n): assert (1+q0)*C[e].get(la, 0) == C[a].get(la, 0)+q0*C[b].get(la, 0)
        pr = [e for e in H if all(r == 0 or e[r] == r for r in e)]; assert len(pr) == 2**(n-1)
        # unknowns non-parabolic; does d=0 on parabolic force d=0?
        p = 1000003; piv = {}; un = {e: i for i, e in enumerate(x for x in H if x not in set(pr))}
        for e, a, b in rows:
            v = {}
            for x, w in ((e, 3), (a, -1), (b, -2)):
                if x in un: v[un[x]] = (v.get(un[x], 0)+w) % p
            v = {k: x for k, x in v.items() if x}
            while v:
                k = min(v)
                if k in piv:
                    f = v[k]
                    for kk, x in piv[k].items():
                        y = (v.get(kk, 0)-f*x) % p
                        if y: v[kk] = y
                        else: v.pop(kk, None)
                else:
                    iv = pow(v[k], p-2, p); piv[k] = {a: x*iv % p for a, x in v.items()}; break
        print('n', n, 'graphs', len(H), 'parabolic', len(pr), 'type I', t1, 'type II', t2, 'determined', len(piv) == len(un))
    for e in [(0, 0, 1), (0, 0, 1, 2), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 1, 1)]:
        print(e, {k: str(v) for k, v in coeffs(e, 1).items() if v}, {k: str(v) for k, v in law(e, 1).items()})
    # the three identities for h at random points
    import random
    for _ in range(300):
        q = Fr(random.randint(2, 9), random.randint(1, 5))
        if q == 1: continue
        a, b, z = random.sample(range(-7, 9), 3); h = lambda x, y: qi(x-y-1, q)/qi(x-y, q)
        assert h(a, b)+h(b, a) == (1+q)/q
        assert h(a, b)*h(z, a)+h(b, a)*h(z, b) == 1/q+h(z, a)*h(z, b)
        assert h(a, b)*h(b, z)+h(b, a)*h(a, z) == 1/q+h(a, z)*h(b, z)
    print('identities hold')
    # claw: vertex 0 joined to 1,2,3
    M = {}
    for mu in parts(4):
        t = 0
        for w in set(permutations([c for c, m in enumerate(mu) for _ in range(m)])): t += all(w[0] != w[i] for i in (1, 2, 3))
        M[mu] = t
    c = {}
    for mu in parts(4):
        la = tuple(sum(1 for x in mu if x > i) for i in range(mu[0])); c[la] = M[mu]
        for m in M: M[m] -= c[la]*e2m(la, m)
    print('claw', c)
if __name__ == '__main__': main()
