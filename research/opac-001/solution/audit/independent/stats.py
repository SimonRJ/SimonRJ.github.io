"""Independent checks of Sections 7-17 and Appendices F, G from the statements."""
import collections,itertools,math,sys
from math import comb
M=16060
P=[0]*(M+1);P[0]=1
for n in range(1,M+1):
    s=0;i=1
    while True:
        a=n-i*(3*i-1)//2
        if a<0:break
        t=P[a]+(P[a-i] if a>=i else 0);s+=t if i%2 else -t;i+=1
    P[n]=s
p_=lambda n:P[n] if n>=0 else 0
S=[0]*(M+1);S[0]=1
for o in range(1,M+1,2):
    if o>300 and False:break
# self-conjugate via Durfee: sum q^{n^2}/prod(1-q^{2i})
S=[0]*(M+1);cur=[0]*(M+1);cur[0]=1;n=0
while n*n<=M:
    for k in range(0,M-n*n+1):
        if cur[k]:S[k+n*n]+=cur[k]
    n+=1
    for k in range(2*n,M+1):cur[k]+=cur[k-2*n]
g=lambda t:p_(t)-2*p_(t-1)+p_(t-2)
def rank(m,N):# ordinary, m>=0
    m=abs(m);t=0;j=1
    while True:
        w=N-j*m-j*(3*j-1)//2
        if w<0:break
        t+=(-1)**(j-1)*(p_(w)-p_(w-j));j+=1
    return t
def crank(m,N):
    m=abs(m);t=0;j=1
    while N-m*j-j*(j-1)//2>=0:
        t+=(-1)**(j-1)*(p_(N-m*j-j*(j-1)//2)-p_(N-m*j-j*(j-1)//2-j));j+=1
    return t
def parts(n,m=None):
    if m is None:m=n
    if n==0:yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a):yield (a,)+r
def ck(x):
    u=x.count(1)
    return x[0] if u==0 else sum(a>u for a in x)-u
for N in range(2,23):
    c=collections.Counter(x[0]-len(x) for x in parts(N));k=collections.Counter(map(ck,parts(N)))
    assert all(rank(m,N)==c[m] for m in range(-N,N+1)) and all(crank(m,N)==k[m] for m in range(-N,N+1)),N
print('rank/crank recurrences ok')
# Theorem interval
def quot(a,p,b=1):# a dict -> C dict, starts
    lo=min(a);hi=max(a);C={}
    for j in range(lo,hi+b*p+1):
        C[j]=a.get(j,0)-a.get(j-b,0)+C.get(j-b*p,0)
    assert all(C[j]==0 for j in range(hi-(p-1)*b+1,hi+b*p+1));return {j:v for j,v in C.items() if v}
res={}
for p,r in((5,4),(7,5)):
    h=(p-1)//2;mn=[];tb=[];cnt=0
    for N in range(r,16000,p):
        if N<39:
            a={m:rank(m,N) for m in range(-N,N+1)}
            a[N-1]-=1;a[1-N]-=1;a[N-2]=a.get(N-2,0)+1;a[2-N]=a.get(2-N,0)+1
            C=quot({m:v for m,v in a.items()},p);assert min(C.values())>0
            tb.append((N,S[N],C.get(-h,0)))
            k=(N-r)//p
            if k>=1:mn.append((N,min(C.get(2-N+p*t,0) for t in range(1,2*k))))
            assert N<9 or C[-h]-S[N]>=0
        else:
            cnt+=1;assert rank(h,N)-rank(h+1,N)>=S[N]+2,N
    print(p,tb,'terms checked',cnt,'width minima',mn)
for p in(5,7):print('P(p+1)-2P(p)+P(p-1)',p,g(p+1))
print(11,g(12))
# crank
for p,r,b in((5,4,1),(7,5,1),(11,6,1),(5,4,2)):
    h=(p-1)//2;de=[];eq=[];c1=c2=0;nb={}
    for N in range(r,16000,p):
        if N<130:
            c2+=1;a={m:crank(m,N) for m in range(-N,N+1)}
            if b==1:
                for sgn in(1,-1):a[sgn*N]-=1;a[sgn*(N-p)]=a.get(sgn*(N-p),0)+1
            C=quot(a,p,b);assert min(C.values())>0
            dlt=C.get(-b*h,0)-S[N]
            if dlt<=0:(de if dlt==-2 else eq).append(N);assert dlt in(0,-2)
            if dlt==-2:nb[N]=(C[-b*h-b],C[-b*h+b])
        else:
            c1+=1;m=b*h
            while 2*m<N:m+=b*p
            t=N-m;assert N/2-11<t<=N/2 and m+b<N-p and g(t)>S[N],(p,N)
    print('crank',p,r,b,'deficit',de,'equal',eq,'counts',c1,c2,'neighbours',nb)
# Lemma tail at large N sample
for N in range(16000,16040):assert all(g(t)>S[N] for t in range((N+1)//2-12,(N+1)//2+30))
# words
for p in(5,7,11,13,17,19,23,25,29,31,35):
    h=(p-1)//2;m=(p+1)//6;a=collections.Counter(sum(c) for c in itertools.combinations(range(-h,h+1),3))
    C=quot(dict(a),p);B=collections.defaultdict(int,{j+h:v for j,v in C.items()})
    s=h;assert sum(1 for c in itertools.combinations(range(-h,h+1),3) if tuple(-x for x in c[::-1])==c)==h
    assert B.get(1,0)==m and B[0]==(m-1 if p%6==5 else m) and B[0]+2*B[1]==h
    for i in range(-p,p+1):
        assert B.get(i,0)==sum(1 for y in range(p) if p-4-abs(i)-3*y>=0 and (p-4-abs(i)-3*y)%2==0)
    X=comb(p,3);assert X//p==(p-1)*(p-2)//6
    d0=max(0,-B[0],(s-B[0])//2);assert d0==m
print('three-one words ok')
