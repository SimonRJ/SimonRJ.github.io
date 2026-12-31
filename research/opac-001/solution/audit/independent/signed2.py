import sys;sys.argv=['x']
exec(open('signed.py').read().split("M=16")[0]);import itertools
conj=lambda x:tuple(sum(1 for a in x if a>i) for i in range(x[0])) if x else ()
# ---- Lemma bridge as an algorithm
def franklin(A):
    h=len(A)
    if h==0:return A
    s=A[-1];v=1
    while v<h and A[v]==A[v-1]-1:v+=1
    if s<=v and s<h:
        B=[a+1 for a in A[:s]]+list(A[s:-1]);return tuple(B)
    if s>v and (v<h or s>v+1):return tuple([a-1 for a in A[:v]]+list(A[v:])+[v])
    return A
def exc(A):
    h=len(A)
    if h==0:return 0
    if A==tuple(range(2*h-1,h-1,-1)):return -h
    assert A==tuple(range(2*h,h,-1));return h
def E(a):h=abs(a);return tuple(range(2*h,h,-1)) if a>0 else tuple(range(2*h-1,h-1,-1)) if a<0 else ()
def fwd(m,j,lam):
    t=m if j<0 else 1-m
    L=lambda v:lam[v-1] if v<=len(lam) else 0
    d=0
    while L(d+1)+t-(d+1)>=0:d+=1
    c=d-t;assert c>=0
    mu=lam[d:];assert not mu or mu[0]<=c
    U=tuple(L(v)+t-v for v in range(1,d+1));J=conj(mu)
    B=tuple((J[v-1] if v<=len(J) else 0)+c+1-v for v in range(1,c+1))
    z=int(0 in U);A=tuple(u for u in U if u);return A,B,z,j
def back(A,B,z,j):
    U=A+((0,) if z else ());d=len(U);c=len(B);t=d-c
    mu=conj(tuple(x for x in (B[v-1]-(c+1-v) for v in range(1,c+1)) if x))
    lam=tuple(x for x in tuple(U[v-1]+v-t for v in range(1,d+1))+mu if x)
    m=min(t,1-t);assert all(a>=b for a,b in zip(lam,lam[1:]))
    assert j in range(min(0,t),max(0,t));return m,j,lam
def bridge(o):
    if o[0]=='pt':a,b=o[1:];A,B=E(a),E(b)
    else:
        A,B,z,j=fwd(*o[1:]);u=len(A)-len(B)
        if j!=u:return ('tr',)+back(A,B,1-z,j)
        assert z==(0 if u<0 else 1)
        A2=franklin(A);B2=B
        if A2==A:B2=franklin(B)
        if (A2,B2)==(A,B):return ('pt',exc(A),exc(B))
        A,B=A2,B2
    u=len(A)-len(B);return ('tr',)+back(A,B,0 if u<0 else 1,u)
tot=0
for N in range(15):
    obs=[];m=0
    while T(m)<=N:
        for l in parts(N-T(m)):
            for j in range(m,-m+1):obs.append(('tr',m,j,l))
        m-=1
    obs+=[('pt',a,b) for a in range(-N-2,N+3) for b in range(-N-2,N+3) if D(a,b)==N]
    sig=lambda o:sg(o[1]) if o[0]=='tr' else -sg(o[1]+o[2])
    S=set(obs);assert len(S)==len(obs)
    for o in obs:
        q=bridge(o);assert q in S and q!=o and bridge(q)==o and sig(q)==-sig(o),(o,q)
    tot+=len(obs)
print('Lemma bridge: involution verified on',tot,'objects, N<15')
# ---- weighted groups
for k in(2,3):
  for n in range(9):
    for lam in parts(n):
      r=rk(lam)
      for m in range(-6,1):
        for h in range(r+k*m,r+k*(1-m)):
          h2,m2=(h-k*m,m+1) if h<r else (h+k*(m-1),m-1)
          assert r+k*m2<=h2<r+k*(1-m2) and k*T(m)+h==k*T(m2)+h2 and (m-m2)%2==1
          h3,m3=(h2-k*m2,m2+1) if h2<r else (h2+k*(m2-1),m2-1)
          assert (h3,m3)==(h,m)
pts={};
for a in range(-40,41):
  for b in range(-40,41):
    if cone(a,b):
      u=a+2*b if b>=0 else -a-2*b-1
      assert u>=2*abs(b)
      s=-(sg(a+b) if a>=0 else -sg(a+b))
      E2=(u*u+u-3*b*b-b);assert E2%2==0 and E2//2==Q(a,b) and s==sg(u+b+1)
      pw={a+2*b+1,-a-2*b};assert pw=={u+1,-u}
      assert (a+2*b+1==u+1)==(b>=0);pts[u,b]=1
assert all((u,j) in pts for j in range(-15,16) for u in range(2*abs(j),35))
for j in range(-20,21):
  e=lambda u:(u*u+u-3*j*j-j)//2
  for u in range(2*abs(j),60):assert 2*e(u+1)-(u+1)==2*e(u)+u+1
  assert e(2*abs(j))-abs(j)==T(j) and T(1-j)==T(j)
for a in range(-15,16):
  for b in range(-15,16):
    assert D(-1-a,b)-D(a,b)==2*a+1 and Q(-1-a,-1-b)-Q(a,b)==2*(a+b+1)
    assert (1+3*(-1-a-b))-(1+3*(a-b))==-3*(2*a+1) and (2+3*(-2-a-b))-(2+3*(a+b))==-6*(a+b+1)
    if cone(a,b):assert cone(-1-a,-1-b) and (a>=0)!=(-1-a>=0)
print('weighted groups ok')
# finiteness inequality
for k in(2,3):
  for n in range(9):
    for lam in parts(n):
      for m in range(-7,1):
        h=rk(lam)+k*m
        assert k*(T(m)+n)+h>=k*(T(m)+m)+(k-1)*n
# descent chains
for i in range(-20,21):
  if i%3:
    r=(i-1)%3;assert r in(0,1)
    sol=[(b,u) for b in(r-3,r) for u in range(-9,10) if i==1+b+6*u];assert len(sol)==1
for r in(0,1):
  im,ip=r-2,1+r;C=lambda b,u:u*(3*u+b)
  for u in range(-12,13):
    assert im+3*(2*u)==1+(r-3)+6*u and im+3*(2*u+1)==1+r+6*u
    assert C(r-3,u)+2*u==3*u*u+(r-1)*u and C(r,u)+2*u+1==3*u*u+(r+2)*u+1
    assert (C(r-3,u)+2*u>0 or u==0) and C(r,u)+2*u+1>0
    assert ip+3*(2*u-1)==1+(r-3)+6*u and C(r-3,u)==3*u*(u-1)+r*u>=0
    if C(r-3,u)==0:assert u==0 or (r,u)==(0,1)
    assert u==0 or C(r,u)>0
    for b in(r-3,r):assert C(b,u+1)-C(b,u)==6*u+b+3 and (1+b+6*u)+2==6*u+b+3
print('descent arithmetic ok')
# ---- Section 6
def red(d,p):
  v=[0]*p
  for e,c in d:v[e%p]+=c
  return v
def mul(a,b,p):
  v=[0]*p
  for i,x in enumerate(a):
    for j,y in enumerate(b):v[(i+j)%p]+=x*y
  return v
for p,h,Om,al in((5,2,[(1,-1),(2,2),(3,-1)],1),(7,3,[(0,1),(1,-2),(2,1)],2)):
  g=T(h);d={5:5,7:14}[p]
  X=lambda k,u:red([(k*u,1),(k*(1-u),-1)],p)
  for u in range(p):
    if p==5:U=[x-y for x,y in zip(mul(red([(0,1),(1,1)],p),X(1,u),p),X(2,u))]
    else:
      U=[-x+y+z for x,y,z in zip(mul(red([(4,1),(5,1)],p),X(1,u),p),mul(red([(3,1),(4,1),(5,1)],p),X(2,u),p),X(3,u))]
    e=[al*x for x in mul(red(Om,p),U,p)]
    dl=1 if u==h else -1 if u==(1-h)%p else 0
    assert e==red([(g-1,d*dl),(g,-d*dl)],p),(p,u,e)
    if u==h:print(p,'U_p(h)',U,'product',e)
  # surviving layers
  n0={5:4,7:5}[p]
  for m in range(-60,1):
    if m%p in(h,(1-h)%p):assert T(m)%p==g%p and (T(m)>g or m==1-h)
from collections import Counter
rr=[tuple(sorted(x)) for x in itertools.product(range(5),repeat=2) if (x[0]**2+4*x[0]*x[1]+x[1]**2+x[0]+x[1])%5==0]
print('five residues',sorted(set(rr)))
for a,b in set(rr):
  B=lambda a,b:red([(a-b,1),(a-b+1,1),(a+2*b+1,-1),(-a-2*b,-1)],5)
  assert [x+y for x,y in zip(B(a,b),B(b,a))]==[0]*5 and (a!=b or B(a,a)==[0]*5)
for f,nm in((lambda a,b:a*a+4*a*b+b*b+a+b,'Q'),(lambda a,b:3*a*a+3*b*b+a+b,'D')):
  rs=sorted({tuple(sorted(x)) for x in itertools.product(range(7),repeat=2) if f(*x)%7==2})
  def B(a,b):
    if nm=='Q':t=[(4+a-b,-2),(5+a-b,-2)]+[(e+f2,2) for e in(3,4,5) for f2 in(a+2*b+1,-a-2*b)]+[(2+3*(a+b),1),(-3*(a+b),1)]
    else:t=[(1+3*(a-b),2),(2+3*(a+b),1),(-3*(a+b),1)]
    return red(t,7)
  print(nm,rs,{tuple(x+y for x,y in zip(B(a,b),B(b,a))) for a,b in rs})
