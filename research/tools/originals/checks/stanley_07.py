"""Checks for the Stanley-07 page: the cd-index from chains and from the operations C and D."""
import itertools,sys,os
from collections import defaultdict
sys.argv=['x']
def faces(facets):
    S={frozenset(f) for f in facets};A=set(S)
    while True:
        N={a&b for a in A for b in S}|A
        if N==A: break
        A=N
    A.add(frozenset());d={}
    for f in sorted(A,key=len): d[f]=0 if not f else 1+max(d[x] for x in A if x<f)
    return d
def cubef(n): P=list(itertools.product((0,1),repeat=n));return [[i for i,p in enumerate(P) if p[a]==s] for a in range(n) for s in (0,1)]
def cross(n): return [[2*i+b for i,b in enumerate(c)] for c in itertools.product((0,1),repeat=n)]
pyr=lambda fs:[list(f)+['a'] for f in fs]+[sorted(set().union(*fs),key=str)]
prism=lambda k:[[i,(i+1)%k,i+k,(i+1)%k+k] for i in range(k)]+[list(range(k)),list(range(k,2*k))]
def words(m):
    if m==0: return ['']
    return [w+'c' for w in words(m-1)]+([w+'d' for w in words(m-2)] if m>1 else [])
def E(d,f,m): return {s:sum((-1)**(m-d[t])*f[t] for t in f if t>=s) for s in f}
def C(d,f,m): return {s:v for s,v in f.items() if d[s]<=m-1}
def D(d,f,m):
    g=C(d,f,m);e=E(d,g,m-1);assert all(e[s]==g[s] for s in g if d[s]==m-1);return {s:e[s]-g[s] for s in g if d[s]<=m-2}
def cd(d,n):
    r={}
    for w in words(n):
        f={s:1 for s in d};m=n
        for x in reversed(w): f,m=(C(d,f,m),m-1) if x=='c' else (D(d,f,m),m-2)
        assert all(v>=0 for v in f.values());r[w]=f[frozenset()]
    return r
def hT(d,n):
    F=defaultdict(int);L=sorted((s for s in d if s),key=len)
    cnt={}
    for s in L:
        cnt[s]=defaultdict(int);cnt[s][(d[s],)]=1
        for t in L:
            if t<s:
                for k,v in cnt[t].items(): cnt[s][k+(d[s],)]+=v
        for k,v in cnt[s].items(): F[k]+=v
    F[()]=1
    sub=lambda T:[c for r in range(len(T)+1) for c in itertools.combinations(T,r)]
    return F,{T:sum((-1)**(len(T)-len(S))*F[S] for S in sub(T)) for T in sub(tuple(range(1,n+1)))}
def expand(r,n):
    P=defaultdict(int)
    for w,v in r.items():
        t=[()];i=1
        for x in w:
            if x=='c': t=[a+b for a in t for b in ((),(i,))];i+=1
            else: t=[a+(b,) for a in t for b in (i,i+1)];i+=2
        for a in t: P[a]+=v
    return P
S={'hexagon':([[i,(i+1)%6] for i in range(6)],2),'tetrahedron':(cross(0) and [[0,1,2],[0,1,3],[0,2,3],[1,2,3]],3),'square pyramid':(pyr(cubef(2)),3),'octahedron':(cross(3),3),'cube':(cubef(3),3),'triangular prism':(prism(3),3),'hexagonal prism':(prism(6),3),'4-cube':(cubef(4),4),'4-cross':(cross(4),4),'pyramid over cube':(pyr(cubef(3)),4)}
if __name__=='__main__':
    for k,(f,n) in S.items():
        d=faces(f);r=cd(d,n);F,h=hT(d,n);P=expand(r,n)
        assert all(P[T]==h[T] for T in h) and all(h[T]==h[tuple(i for i in range(1,n+1) if i not in T)] for T in h)
        if n==3: assert r['dc']==F[(1,)]-2 and r['cd']==F[(3,)]-2
        print(k,{w:v for w,v in r.items()},'chains of full length',F[tuple(range(1,n+1))],'h' if n<4 else '',h if n==3 and k=='cube' else '')
