# Independent re-implementation of the coefficient model (PDF p.2) + brute-force check.
import itertools, math, sys
from functools import lru_cache
from sympy import divisors, mobius

def F(r):
    # f_{r,j} = [x^j] (1/r) sum_{d|r} mu(d) (1 - (-x)^d)^{r/d}
    co=[0]*(r+1)
    for d in divisors(r):
        mu=mobius(d)
        if mu==0: continue
        e=r//d
        for k in range(e+1):
            c=math.comb(e,k)*(-1)**k*((-1)**d)**k  # (-( -x)^d)^k = (-1)^k (-1)^{dk} x^{dk}
            co[d*k]+=mu*c
    assert all(c%r==0 for c in co)
    return [c//r for c in co]

def polymul(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): o[i+j]+=x*y
    return o

def raw_block(r,s):
    f=F(r)
    # [y^s] prod_{j odd}(1+y x^j)^{f_j} / prod_{j even}(1-y x^j)^{f_j}; poly in x for each y-degree
    # dp over y-degree: list of x-polys
    dp=[[1]]+[[0] for _ in range(s)]
    for j,fj in enumerate(f):
        for _ in range(fj):
            new=[p[:] for p in dp]
            if j%2==1:
                for k in range(s,0,-1):
                    sh=[0]*j+dp[k-1]
                    new[k]=[ (new[k][i] if i<len(new[k]) else 0)+(sh[i] if i<len(sh) else 0) for i in range(max(len(new[k]),len(sh)))]
            else:
                # 1/(1-y x^j): new[k] = dp[k] + x^j new[k-1]
                for k in range(1,s+1):
                    sh=[0]*j+new[k-1]
                    new[k]=[ (dp[k][i] if i<len(dp[k]) else 0)+(sh[i] if i<len(sh) else 0) for i in range(max(len(dp[k]),len(sh)))]
            dp=new
    return dp[s]

def raw_type(lam):  # lam: dict r->s
    out=[1]
    for r,s in lam.items(): out=polymul(out,raw_block(r,s))
    while len(out)>1 and out[-1]==0: out.pop()
    return out

def hook_from_raw(E):
    M=[];prev=0
    for e in E:
        m=e-prev; M.append(m); prev=m
    while M and M[-1]==0: M.pop()
    return M

def cycle_type(p):
    n=len(p);seen=[0]*n;ct={}
    for i in range(n):
        if not seen[i]:
            l=0;j=i
            while not seen[j]: seen[j]=1;j=p[j];l+=1
            ct[l]=ct.get(l,0)+1
    return tuple(sorted(ct.items()))

def brute(n):
    res={}
    for p in itertools.permutations(range(n)):
        D=[i for i in range(n-1) if p[i]>p[i+1]]
        k=len(D)
        if D!=list(range(k)): continue
        ct=cycle_type(p)
        res.setdefault(ct,[0]*n)[k]+=1
    return res

def unimodal(M):
    i=0
    while i+1<len(M) and M[i]<=M[i+1]: i+=1
    while i+1<len(M) and M[i]>=M[i+1]: i+=1
    return i==len(M)-1

if __name__=='__main__':
    for n in range(1,10):
        B=brute(n)
        for ct,M in B.items():
            H=hook_from_raw(raw_type(dict(ct)))
            Mt=M[:]
            while Mt and Mt[-1]==0: Mt.pop()
            assert H==Mt,(n,ct,H,Mt)
        print('n=%d: model matches brute force on %d cycle types'%(n,len(B)))
