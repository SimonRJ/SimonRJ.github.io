"""Independent checks of every number drawn in the two-minute OPAC-001 solution film.
Written from the rules in the paper, not from its programs."""
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
import sys, json
sys.setrecursionlimit(10000)
def parts(n, m=None):
    if n == 0: yield (); return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
rank = lambda x: x[0]-len(x)
conj = lambda x: tuple(sum(a > i for a in x) for i in range(x[0]))
# ---- recap: 30 partitions of 9, six in each hour
for n,p in ((4,5),(9,5),(14,5),(19,5),(5,7),(12,7),(19,7)):
    c = Counter(rank(x)%p for x in parts(n)); assert len(set(c.values())) == 1 and len(c) == p
assert Counter(rank(x)%5 for x in parts(9)) == {h:6 for h in range(5)}
# ---- Way 2: the boundary rule of the paper, section "Ferrers boundary bijections"
def way2(n, p):
    d = 2*n+1
    def word(x):
        w, b = '', n
        for a in x: w += '0'*(b-a)+'1'; b = a
        return w+'0'*(d-len(w))
    allw = {x: word(x) for x in parts(n)}
    assert all(len(w) == d for w in allw.values())
    cnt = [Counter() for _ in range(p)]
    for x,w in allw.items():
        for i in range(d+1): cnt[rank(x)%p][w[:i]] += 1
    dec = {w:x for x,w in allw.items()}
    def T(r, t, x):
        A, B = cnt[r], cnt[t]
        @lru_cache(None)
        def M(u, v):
            if not u: return B[v]
            if not v: return A[u]
            m = M(u[:-1], v[:-1])
            if m == 0: return 0
            z = M(u, v[:-1])*M(u[:-1], v)
            return z//m if u[-1] == v[-1] else -(-z//m)
        w, v, trace = allw[x], '', []
        while len(v) < d:
            trace.append(B[v]); v += '1' if M(w, v+'1') == 1 else '0'
        assert M(w, v) == 1
        return dec[v], trace
    h = (p-1)//2
    J = conj
    seeds = [x for x in parts(n) if rank(x)%p == 0]
    out, traces = {}, {}
    for s in seeds:
        orb = {0:s}
        for i in range(1,h+1):
            orb[i], tr = T(0,i,s); traces[s,i] = tr
            orb[-i%p] = J(T(0,i,J(s))[0])
        for r in range(p):
            assert rank(orb[r])%p == r
            out[orb[r]] = orb[(r+1)%p]
    assert len(out) == len(set(out.values())) == len(allw)
    for x in out: assert out[J(out[J(x)])] == x
    return out, traces
g, tr = way2(9,5)
x = (7,2); orb = [x]
while g[orb[-1]] != x: orb.append(g[orb[-1]])
print('way 2 orbit', orb, [rank(y) for y in orb]); assert [rank(y) for y in orb] == [5,-4,-8,-2,-6]
assert g[x] == (2,2,2,1,1,1)
print('trace', tr[x,1])
g12,_ = way2(12,7); y = (4,4,4); o = [y]
while g12[o[-1]] != y: o.append(g12[o[-1]])
assert [rank(q) for q in o] == [1,-5,-4,4,5,-1,0]   # the second orbit printed in the paper
V = lambda f: sum(abs(rank(f[z])-rank(z)) for z in f)
print('total movement of way 2 at 9:', V(g)); assert V(g) == 108
H1 = [z for z in parts(9) if rank(z)%5 == 1]
print('hour 1 rows and how many fit under each wall', H1, [sum(z[0] <= 9-k for z in H1) for k in range(8)])
assert [sum(z[0] <= 9-k for z in H1) for k in range(8)] == [6,6,5,5,5,4,2,1]
# ---- Way 3: strip rule
def way3(x, p):
    """The direct strip move, or None if the partition has no selected block."""
    h = (p-1)//2
    D = sum(a > i for i,a in enumerate(x)); c = conj(x)
    for i in range(1, D+1):
        # columns of height i right of the square; rows of length i below it
        a = sum(1 for q in c[D:] if q == i); b = sum(1 for q in x[D:] if q == i)
        L = a+b+1; k = L//(2*p); starts = [p*j for j in range(k)]+[L-p*(j+1) for j in range(k)]
        mid = L-2*p*k
        if mid%2 and mid >= p: starts.append(p*k+(mid-p)//2)
        for j in starts:
            if j <= a < j+p:
                a2 = j+(a-j+h+1)%p; b2 = a+b-a2
                cols = [q for q in c[D:] if q != i]+[i]*a2
                rows = [q for q in x[D:] if q != i]+[i]*b2
                y = tuple(D+sum(q > r for q in cols) for r in range(D))+tuple(sorted(rows, reverse=True))
                moved = sum(max(0, u-v) for u,v in zip(x, y+(0,)*len(x)))
                return y, moved
    return None
z = (5,1,1,1,1); o = [z]; mv = []
while True:
    y,m = way3(o[-1],5); mv.append(m)
    if y == z: break
    o.append(y)
print('way 3 orbit', o, [rank(y) for y in o], 'dots moved', mv)
assert o == [(5,1,1,1,1),(3,)+(1,)*6,(6,1,1,1),(4,)+(1,)*5,(7,1,1)] and mv == [2,3,2,3,2]
for n,p in ((9,5),(14,5),(19,5),(24,5),(29,5),(19,7),(26,7)):
    P = list(parts(n)); U = {x:way3(x,p) for x in P}; dom = {x for x in U if U[x]}
    assert {U[x][0] for x in dom} == dom
    for x in dom:
        assert sum(U[x][0]) == n and (rank(U[x][0])-rank(x))%p == 1
        w = x
        for _ in range(p): w = U[w][0]
        assert w == x
    print('direct share', n, p, len(dom), len(P), round(100*len(dom)/len(P),4))
def share(N, p):
    """Residual series of the paper's appendix, all sizes up to N."""
    r = lambda L: (L%(2*p)) - (p if L%(2*p) >= p and L%2 else 0)
    P = [1]+[0]*N
    for k in range(1,N+1):
        for n in range(k,N+1): P[n] += P[n-k]
    R = [0]*(N+1); cur = [1]+[0]*N; i = 0; R[0] = 1
    while (i+1)**2 <= N:
        i += 1; new = [0]*(N+1)
        for j in range(2*p):
            c = r(j+1)
            if c:
                for n in range(i*j, N+1): new[n] += c*cur[n-i*j]
        for n in range(2*p*i, N+1): new[n] += new[n-2*p*i]
        cur = new
        for n in range(i*i, N+1): R[n] += cur[n-i*i]
    return P, R
P,R = share(504,5); S5 = {n: 100-100*R[n]/P[n] for n in range(4,505,5)}
P7,R7 = share(705,7); S7 = {n: 100-100*R7[n]/P7[n] for n in range(5,706,7)}
print({n:round(S5[n],4) for n in (4,9,14,19,24,29,54,104,154,204,254,304,504)}, {n:round(S7[n],4) for n in (75,355,705)})
assert round(S5[54],4) == 83.1751 and round(S5[254],4) == 99.2820 and round(S7[355],4) == 97.6807
print('share list', [round(S5[n],2) for n in range(4,305,10)])
# ---- General theory at size 9: brute force that 72 is the least total movement with the mirror
hist = Counter(rank(x) for x in parts(9)); print('ranks', sorted(hist.items()))
E = lambda c: [c-4,c-2,c-1,c,c+1,c+2,c+4][0:0] or [c-3,c-1,c,c+1,c+3]
Iv = lambda c: [c-2,c-1,c,c+1,c+2]
tiles = [E(-5),Iv(-2),Iv(0),E(0),Iv(2),E(5)]
assert Counter(r for t in tiles for r in t) == hist
def cost(t):
    t = sorted(t, key=lambda r: r%5); return sum(abs(t[(i+1)%5]-t[i]) for i in range(5))
print('tiles', tiles, [cost(t) for t in tiles], sum(map(cost,tiles))); assert sum(map(cost,tiles)) == 72
# lower bound without the mirror or the cap: cheapest way of splitting the ranks into circles.
import functools
def least():
    classes = [sorted(r for r in hist.elements() if r%5 == h) for h in range(5)]
    best = [10**9]
    @functools.lru_cache(None)
    def rec(state):
        if not state[0]: return 0
        a = state[0][0]; b = 10**9
        for q1 in set(state[1]):
            for q2 in set(state[2]):
                for q3 in set(state[3]):
                    for q4 in set(state[4]):
                        c = cost((a,q1,q2,q3,q4)); rest = []
                        for s,q in zip(state,(a,q1,q2,q3,q4)):
                            s = list(s); s.remove(q); rest.append(tuple(s))
                        b = min(b, c+rec(tuple(rest)))
        return b
    return rec(tuple(map(tuple,classes)))
print('least total without asking for the mirror:', least())
# ---- words with three ones in five places
W = [tuple(1 if i in c else 0 for i in range(5)) for c in combinations(range(5),3)]
wt = lambda w: sum(i-2 for i in range(5) if w[i])
print('words', [(w,wt(w)) for w in W]); print(sorted(Counter(map(wt,W)).items()))
# ---- crank
def crank(x):
    u = x.count(1); return x[0] if not u else sum(a > u for a in x)-u
for n,p in ((9,5),(12,7),(6,11),(17,11)):
    c = Counter(crank(x)%p for x in parts(n)); assert len(c) == p and len(set(c.values())) == 1, (n,p)
print('crank ok; 17 mod 11 class size', sum(1 for _ in parts(17))//11)
