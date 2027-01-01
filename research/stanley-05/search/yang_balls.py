"""The balls of Yirong Yang, arXiv:2612.45827, Examples 3.3, 3.8, 3.9: not partitionable, 2-fold acyclic, but with a partition into rank-two intervals."""
import itertools,collections
import higher_k as H
from pysat.solvers import Cadical153
Fr=[(0,3,7,20),(0,7,19,20),(0,7,12,19),(1,7,12,19),(1,7,19,21),(1,2,19,21),(3,7,19,20),(3,7,19,21),(3,19,20,21),(2,19,20,21),(1,2,19,20),(1,12,19,20),(1,2,12,20),(0,3,7,12),(1,2,7,12)]
V=(0,1,2,3,7,12,19,20,21); pa=dict(zip(V,(1,0,12,7,3,2,9,17,18))); pb=dict(zip(V,(0,1,7,12,2,3,9,17,18)))
C=[(2,3,7,12)]
a=Fr+C+[tuple(pa[v] for v in f) for f in Fr]; b=Fr+C+[tuple(pb[v] for v in f) for f in Fr]
Q=[tuple(map(int,x)) for x in '1249 1269 1569 1589 1489 1458 1457 4578 1256 0125 0256 0123 1234 1347'.split()]
ph=[tuple(range(10)),(0,10,2,3,4,11,6,7,8,12),(9,13,8,5,7,14,4,1,3,15),(9,16,6,5,0,17,2,1,3,18),(12,19,8,11,7,20,4,10,3,21),(12,22,6,11,0,23,2,10,3,24)]
c25=[tuple(p[v] for v in f) for p in ph for f in Q]
def split2(S,facettop=False):
    vs=set().union(*S); bl=[]; fac=[f for f in S if len(f)==4]
    if facettop: bl=[(frozenset(g),f) for f in fac for r in range(5) for g in itertools.combinations(f,r)]
    else: bl=[(f,f|{x,y}) for f in S for x,y in itertools.combinations(sorted(vs-f),2) if f|{x,y} in S]
    cov=collections.defaultdict(list)
    for i,(f,g) in enumerate(bl,1):
        for r in range(len(g-f)+1):
            for A in itertools.combinations(sorted(g-f),r): cov[f|set(A)].append(i)
    with Cadical153() as s:
        for h in S:
            s.add_clause(cov[h])
            for x,y in itertools.combinations(cov[h],2): s.add_clause([-x,-y])
        return s.solve()
def ball(F):
    S=H.faces(F); t=collections.Counter(frozenset(x) for f in F for x in itertools.combinations(f,3)); bd=[tuple(x) for x in t if t[x]==1]; B=H.faces(bd)
    return max(t.values())==2, sorted(collections.Counter(map(len,B)).items()), set().union(*S)==set().union(*B)
if __name__=='__main__':
    for n,F in (('B12a',a),('B12b',b),('B25',c25)):
        S=H.faces(F); print(n,sorted(collections.Counter(map(len,S)).items()),'2-fold',H.kfold(S,2),'ball/all vertices on boundary',ball(F),'partitionable',split2(S,True),'rank-2 decomposition',split2(S),flush=True)
