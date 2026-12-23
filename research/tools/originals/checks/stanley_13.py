"""Checks for the Stanley-13 explanation: derivatives of determinants, their symmetry, and small polygraphs."""
import itertools, sys
from math import factorial, comb
import numpy as np
P=1000003
def rank(rows):
    """Rank mod P of a list of dicts."""
    piv={}
    for r in rows:
        r=dict(r)
        while r:
            k=max(r)
            if k in piv:
                c=r[k]; q=piv[k]
                for j,v in q.items():
                    x=(r.get(j,0)-c*v)%P
                    if x: r[j]=x
                    else: r.pop(j,None)
            else:
                i=pow(r[k],-1,P); piv[k]={j:v*i%P for j,v in r.items()}; break
    return piv
def reduce(r,piv):
    r=dict(r); out={}
    while r:
        k=max(r); c=r.pop(k)
        if k in piv:
            out[k]=c
            for j,v in piv[k].items():
                if j!=k:
                    x=(r.get(j,0)-c*v)%P
                    if x: r[j]=x
                    else: r.pop(j,None)
        else: raise ValueError
    return out
def det(cells,sets=2):
    n=len(cells); o={}
    for p in itertools.permutations(range(n)):
        s=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        e=[0]*(sets*n)
        for i in range(n):
            for a in range(sets): e[sets*i+a]=cells[p[i]][a]
        o[tuple(e)]=(o.get(tuple(e),0)+s)%P
    return o
def diff(f,v):
    o={}
    for e,c in f.items():
        if e[v]: g=e[:v]+(e[v]-1,)+e[v+1:]; o[g]=c*e[v]%P
    return {k:c for k,c in o.items() if c}
def space(f,sets=2):
    """Bases of all derivatives, by degree in each set of variables."""
    nv=len(next(iter(f))); deg=lambda g:tuple(sum(next(iter(g))[a::sets]) for a in range(sets))
    layers={deg(f):[f]}; res={}
    todo=sorted(layers,reverse=True)
    allgen={deg(f):[f]}
    for tot in range(sum(deg(f)),-1,-1):
        for d in [d for d in allgen if sum(d)==tot]:
            piv=rank(allgen[d]); res[d]=piv
            for b in piv.values():
                for v in range(nv):
                    g=diff(b,v)
                    if g: allgen.setdefault(deg(g),[]).append(g)
    return res
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def cells(mu): return [(i,j) for i,r in enumerate(mu) for j in range(r)]
def ctype(p):
    n=len(p); seen=set(); t=[]
    for i in range(n):
        if i not in seen:
            k=0;j=i
            while j not in seen: seen.add(j); j=p[j]; k+=1
            t.append(k)
    return tuple(sorted(t,reverse=True))
def chars(n):
    """Character table by Murnaghan-Nakayama."""
    from functools import lru_cache
    @lru_cache(None)
    def chi(lam,mu):
        if not mu: return 1
        k=mu[0]; L=len(lam); beta=[lam[i]+L-1-i for i in range(L)]; s=0
        for i,b in enumerate(beta):
            if b-k>=0 and b-k not in beta:
                sign=(-1)**sum(b-k<c<b for c in beta); nb=sorted([c for j,c in enumerate(beta) if j!=i]+[b-k],reverse=True)
                s+=sign*chi(tuple(x for x in (nb[j]-(L-1-j) for j in range(L))),mu[1:])
        return s
    return {l:{m:chi(l,m) for m in parts(n)} for l in parts(n)}
def kostka(mu):
    n=sum(mu); S=space(det(cells(mu))); T=chars(n); perms={}
    for p in itertools.permutations(range(n)): perms.setdefault(ctype(p),[]).append(p)
    out={}
    for d,piv in S.items():
        tr={}
        for t,ps in perms.items():
            p=ps[0]; s=0
            for k,b in piv.items():
                g={}
                for e,c in b.items():
                    f=[0]*(2*n)
                    for i in range(n): f[2*p[i]]=e[2*i]; f[2*p[i]+1]=e[2*i+1]
                    g[tuple(f)]=c
                s+=reduce(g,piv).get(k,0)
            s%=P; tr[t]=s if s<P/2 else s-P
        for l in T:
            m=sum(len(perms[t])*tr[t]*T[l][t] for t in tr); assert m%factorial(n)==0; m//=factorial(n); assert m>=0
            if m: out.setdefault(l,{})[d]=m
    return S,out
def show(c): return '+'.join((str(v) if v>1 or k==(0,0) else '')+('t^%d'%k[0] if k[0] else '')+('q^%d'%k[1] if k[1] else '') for k,v in sorted(c.items()))
def mons(v,d):
    for c in itertools.combinations_with_replacement(range(v),d):
        e=[0]*v
        for i in c: e[i]+=1
        yield tuple(e)
def polygraph(n,l,d,e):
    """Dimension of the part of the polygraph ring of x-degree d and y-degree e."""
    F=list(itertools.product(range(n),repeat=l)); rows=[]
    for A in mons(n+l,d):
        for B in mons(n+l,e):
            r={}
            for k,f in enumerate(F):
                x=list(A[:n]); y=list(B[:n])
                for i in range(l): x[f[i]]+=A[n+i]; y[f[i]]+=B[n+i]
                r[(k,tuple(x),tuple(y))]=1
            rows.append(r)
    return len(rank(rows))
if __name__=='__main__':
    for n in (1,2,3,4,5):
        for mu in parts(n):
            S=space(det(cells(mu))); assert sum(map(len,S.values()))==factorial(n),mu
        print('all shapes of size',n,': derivatives span',factorial(n))
    for n in (2,3,4):
        for mu in parts(n):
            S,K=kostka(mu); print(mu,{l:show(c) for l,c in K.items()})
            assert all(sum(c.values())==chars(n)[l][(1,)*n] for l,c in K.items())
    f=det([(0,0,0),(1,0,0),(0,1,0),(0,0,1)],3); print('four points in space:',sum(map(len,space(f,3).values())))
    for n,l,dmax,emax in ((2,1,3,5),(2,2,3,5),(2,3,2,4),(3,1,2,4),(3,2,1,4)):
        for d in range(dmax+1):
            h=[polygraph(n,l,d,e) for e in range(emax+1)]
            for _ in range(n): h=[h[i]-(h[i-1] if i else 0) for i in range(len(h))]
            print('polygraph',n,l,'x-degree',d,'generators by y-degree',h,'expected total',n**l*comb(d+n-1,n-1)); assert min(h)>=0
