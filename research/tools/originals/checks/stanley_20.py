"""Checks for the Stanley-20 explanation: exact real-root counts for two chains with one extra rule."""
import itertools
from fractions import Fraction as F
from math import comb,gcd
from functools import reduce
def W(m,n): return [0]+[comb(m,k)*comb(n,k) for k in range(1,min(m,n)+1)]
def brute(m,n):
    c={}
    for S in itertools.combinations(range(m+n),m):
        p=[0]*(m+n); a=iter(range(1,m+1)); b=iter(range(m+1,m+n+1))
        for i in range(m+n): p[i]=next(a) if i in S else next(b)
        if p.index(m+1)<p.index(m): d=sum(x>y for x,y in zip(p,p[1:])); c[d]=c.get(d,0)+1
    return [c.get(k,0) for k in range(min(m,n)+1)]
def prim(p):
    while p and p[-1]==0: p=p[:-1]
    g=reduce(gcd,p,0); return [x//g for x in p] if g else []
def negrem(a,b):
    a=a[:]
    while len(a)>=len(b):
        q=a[-1]; s=b[-1]; a=[x*abs(s) for x in a]; q=a[-1]//s
        for i in range(len(b)): a[len(a)-len(b)+i]-=q*b[i]
        a.pop()
    return prim([-x for x in a])
def real(p):
    """number of different real zeros, by Sturm's theorem in whole numbers"""
    p=prim(p); S=[p,prim([k*x for k,x in enumerate(p)][1:])]
    while len(S[-1])>1:
        r=negrem(S[-2],S[-1])
        if not r: return None        # a repeated zero
        S.append(r)
    v=lambda sg: sum(1 for a,b in zip(sg,sg[1:]) if a*b<0)
    return v([s[-1]*(-1)**(len(s)-1) for s in S])-v([s[-1] for s in S])
if __name__=='__main__':
    for m in range(1,6):
        for n in range(1,6): assert brute(m,n)==W(m,n)
    print('counts agree with a list of all orders for m,n up to 5')
    for m,n in ((11,11),(36,6)): p=W(m,n); print(m,n,p if n==6 else '','zeros',min(m,n),'different real zeros',real(p[1:])+1)
    for m in range(1,16):
        for n in range(1,m+1):
            g=W(m,n); g[0]=1; assert real(g)==n
    print('with the extra order added back all zeros are real, m,n up to 15')
    first={}; best=[]
    for n in range(2,13):
        for m in range(n,130):
            r=real(W(m,n)[1:]); 
            if r is None or r+1<n: first[n]=(m,r); break
    print('smallest m for each n:',first)
    k=min(m+n for n,(m,r) in first.items()); print('smallest total',k,[(m,n) for n,(m,r) in first.items() if m+n==k])
    for n in (20,40,60,80): print(n,n,'non-real zeros',n-1-real(W(n,n)[1:]))
