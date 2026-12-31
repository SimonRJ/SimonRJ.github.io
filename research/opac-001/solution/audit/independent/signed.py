"""Independent checks of Sections 5-6 and Appendices C-E, written from the paper's statements only."""
import collections,sys,time
from functools import lru_cache
T=lambda m:m*(m-1)//2
def parts(n,m=None):
    if m is None:m=n
    if n==0:yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a):yield (a,)+r
rk=lambda x:(x[0]-len(x)) if x else 0
sg=lambda m:-1 if m%2 else 1
Q=lambda a,b:(a*a+4*a*b+b*b+a+b)//2
D=lambda a,b:(3*a*a+3*b*b+a+b)//2
cone=lambda a,b:(a>=0 and b>=0)or(a<0 and b<0)
tags={1:[('Q','Q',lambda a,b:a-b,(-1,1),1)],
2:[('Q1','Q',lambda a,b:a+2*b+1,(1,0),1),('Q2','Q',lambda a,b:-a-2*b,(-1,0),1)],
3:[('C','D',lambda a,b:1+3*(a-b),(1,-1),2),('D+','D',lambda a,b:2+3*(a+b),(1,1),1),('Q+','Q',lambda a,b:2+3*(a+b),(1,1),1),('D-','D',lambda a,b:-3*(a+b),(-1,-1),1),('Q-','Q',lambda a,b:-3*(a+b),(-1,-1),1)]}
M=16
P={n:list(parts(n)) for n in range(M+1)}
RC={n:collections.Counter(map(rk,P[n])) for n in P}
def latt(k,N):
    B=2*N+2
    for t,f,pw,sh,c in tags[k]:
        for a in range(-B,B+1):
            for b in range(-B,B+1):
                if f=='Q':
                    if cone(a,b) and Q(a,b)==N:
                        s=sg(a+b) if a>=0 else -sg(a+b)
                        yield t,a,b,pw(a,b),-s*1,c
                elif D(a,b)==N:yield t,a,b,pw(a,b),-sg(a+b),c
def Ysum(k,N):
    c=collections.Counter()
    m=0
    while T(m)<=N:
        for r,ct in RC[N-T(m)].items():
            for i in range(r+k*m,r+k*(1-m)):c[i]+=sg(m)*ct*(2 if k==3 else 1)
        m-=1
    for t,a,b,i,s,cp in latt(k,N):c[i]+=s*cp
    return c
for k in(1,2,3):
    for N in range(M+1):
        z={i:v for i,v in Ysum(k,N).items() if v}
        assert not z,(k,N,z)
print('Theorem 5.x scalar form: signed sums of Y_k(i,N) vanish for all i, N<=',M)
# translations: energy, power, sign, cone exceptions
for k in(1,2,3):
    for t,f,pw,(u,v),c in tags[k]:
        F=Q if f=='Q' else D
        for a in range(-12,13):
            for b in range(-12,13):
                i=pw(a,b)
                assert F(a+u,b+v)-F(a,b)==i-1+T(k) and pw(a+u,b+v)-i==k*k-3 and (u+v)%2==(1-k)%2
print('Table 1 translations ok')
# boundary table
def chk(k,m,kind,j,tag,a,b):
    t,f,pw,sh,c=next(x for x in tags[k] if x[0]==tag)
    i0,N0=(k*m,T(m)) if kind=='Z' else (k*m+2,T(m)-1)
    assert cone(a,b)
    F=Q if f=='Q' else D
    # side 1 stores i'=i+k^2-3, N'=N+i-1+T(k)
    assert pw(a,b)-j*(k*k-3)==i0 and F(a,b)-j*(i0-1+T(k))==N0,(k,m,kind,j,tag,a,b)
    s=-(sg(a+b) if a>=0 else -sg(a+b))*(sg(k) if j else 1)
    e=sg(m) if kind=='Z' else -sg(m)
    assert s==-e,(k,m,kind,j)
seen=collections.defaultdict(list)
def add(k,m,kind,j,tag,a,b):chk(k,m,kind,j,tag,a,b);seen[k].append((j,tag,a,b))
R=range(-30,31)
for m in R:
    if m<=0:add(1,m,'Z',0,'Q',0,-m)
    elif m>=2:add(1,m,'Z',1,'Q',-1,1-m)
    if m<=-2:add(1,m,'W',0,'Q',m+1,-1)
    elif m>=0:add(1,m,'W',1,'Q',m,0)
    add(2,m,'Z',0,'Q2',0,-m) if m<=0 else add(2,m,'Z',1,'Q2',-1,-m)
    add(2,m,'W',0,'Q1',-1,m+1) if m<-1 else add(2,m,'W',1,'Q1',0,m+1)
    if m<0:L=[(0,'Q-',0,-m),(0,'Q-',-m,0)]
    elif m>0:L=[(1,'Q-',-1,-m-1),(1,'Q-',-m-1,-1)]
    else:L=[(0,'Q-',0,0),(1,'Q-',-1,-1)]
    for x in L:add(3,m,'Z',*x)
    if m<-2:L=[(0,'Q+',-1,m+1),(0,'Q+',m+1,-1)]
    elif m>-2:L=[(1,'Q+',0,m+2),(1,'Q+',m+2,0)]
    else:L=[(0,'Q+',-1,-1),(1,'Q+',0,0)]
    for x in L:add(3,m,'W',*x)
# exposed lattice terms: exactly those whose translate leaves its half
for k in(1,2,3):
    ex=[]
    for t,f,pw,(u,v),c in tags[k]:
        if f!='Q':continue
        for a in range(-25,26):
            for b in range(-25,26):
                if cone(a,b):
                    for j,s in((0,1),(1,-1)):
                        x,y=a+s*u,b+s*v
                        if not(cone(x,y) and (x>=0)==(a>=0)):ex.append((j,t,a,b))
    ex=set(ex);S=set(z for z in seen[k] if max(abs(z[2]),abs(z[3]))<=25)
    assert len(seen[k])==len(set(seen[k])) and ex==S,(k,len(ex),len(S),list(ex^S)[:5])
print('Table 2 is a bijection onto the exposed lattice terms')
# partition move
for n in range(0,13):
    for x in P[n]:
        for c in range(rk(x),rk(x)+9):
            if not x and c==0:continue
            w=len(x)+c-1;assert w>=0
            y=tuple(a-1 for a in x if a>1);assert not y or y[0]<=w
            mu=((w,) if w else ())+y
            assert sum(mu)==n+c-1 and rk(mu)>=c-2,(x,c,mu)
            w2=mu[0] if mu else 0;z=[a+1 for a in mu[1:]];q=w2-c+1;assert q>=len(z);z+= [1]*(q-len(z))
            assert tuple(z)==x
print('column/row move invertible with stated exceptions')
