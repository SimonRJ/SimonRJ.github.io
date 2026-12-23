"""Checks for the Other-14 page: union-closed families, entropy, the golden inequality."""
import itertools as it,random
from math import log,sqrt,comb
random.seed(4)
phi=(sqrt(5)-1)/2
H=lambda x:0 if x<=0 or x>=1 else -x*log(x)-(1-x)*log(1-x)
print('1. all union-closed families on up to 4 elements')
for n in (1,2,3):
    S=range(1<<n);c=0;worst=1
    for bits in range(1,1<<(1<<n)):
        F=[s for s in S if bits>>s&1]
        if F==[0] or any((a|b) not in F for a in F for b in F): continue
        c+=1;worst=min(worst,max(sum(s>>i&1 for s in F) for i in range(n))/len(F))
    print('   n =',n,':',c,'families, smallest best share',worst)
# n = 4 with bit tricks: a family is a 16-bit mask
U=[[a|b for b in range(16)] for a in range(16)];c=0;worst=1
for bits in range(2,1<<16):
    F=[s for s in range(16) if bits>>s&1]
    ok=all(bits>>(a|b)&1 for a,b in it.combinations(F,2))
    if ok and F!=[0]: c+=1;worst=min(worst,max(sum(s>>i&1 for s in F) for i in range(4))/len(F))
print('   n = 4 :',c,'families, smallest best share',worst)
print('2. series of the entropy');m=0
for _ in range(300):
    z=random.random()*.97;s=-z*log(z)+z-sum(z**k/(k*(k-1)) for k in range(2,3000));m=max(m,abs(s-H(z)))
print('   largest error',m)
def F(mu): return sum(p*q*H(x*y) for x,p in mu for y,q in mu)-sum(p*H(x) for x,p in mu)
print('3. concavity and the minimum on two points');m=1;w=1
for _ in range(3000):
    # two laws with the same mean
    e=random.uniform(.05,.95)
    def law():
        while 1:
            x=sorted(random.random() for _ in range(3));
            if x[0]<e<x[2]:
                t=random.random()*.9;p=[t*0,0,0];q=random.random()
                # weights: q on middle, rest solves the mean
                r=(e-q*x[1]);s=1-q;a=(r-s*x[0])/(x[2]-x[0]) if s else 0
                if 0<=a<=s: return [(x[0],s-a),(x[1],q),(x[2],a)]
    A,B=law(),law();p=random.random();M=[(x,p*u) for x,u in A]+[(x,(1-p)*u) for x,u in B]
    m=min(m,F(M)-p*F(A)-(1-p)*F(B))
    if e>=phi: w=min(w,F(A))
print('   smallest concavity gap',m,'; smallest F for means above',round(phi,4),':',w)
G=lambda x:phi*H(x*x)-x*H(x)
print('4. golden inequality: min of G on a grid of [phi,1]',min(G(phi+(1-phi)*i/20000) for i in range(20001)),'G(0.8) =',G(.8),'max',max((G(phi+(1-phi)*i/2000),phi+(1-phi)*i/2000) for i in range(2001)))
f4=4*phi;P=lambda x:2-f4+3*x-f4*x*x-x**3
def G3(x,h=1e-3): return (G(x+2*h)-2*G(x+h)+2*G(x-h)-G(x-2*h))/(2*h**3)
print('   third derivative formula, largest relative error',max(abs(G3(x)-P(x)/(x*(1-x*x)**2))/(1+abs(G3(x))) for x in [i/20 for i in range(3,18)]))
def root(f,a,b):
    for _ in range(80):
        c=(a+b)/2
        if (f(a)>0)==(f(c)>0): a=c
        else: b=c
    return a
print('   zeros of the cubic in (0,1):',root(P,0,.5),root(P,.5,1),'values',P(0),P(.5),P(1))
G1=lambda x:2*x*phi*log((1-x*x)/x/x)+2*x*log(x)+(1-2*x)*log(1-x)
G2=lambda x:2*phi*log((1-x*x)/x/x)-4*phi/(1-x*x)+2*log(x)+2-2*log(1-x)-(1-2*x)/(1-x)
print("   zeros of G':",root(G1,.05,.5),G1(phi),root(G1,.7,.99),"; zeros of G'':",[round(root(G2,a,b),4) for a,b in ((.01,.2),(.2,.618),(.62,.95))],[G2(x) for x in (.01,.2,phi,.95)])
print('5. the barrier: F for two points 0 and x with mean below phi')
for e in (.6,.61,phi,.63): print('   mean',round(e,3),'smallest F',round(min((F([(x,e/x),(0,1-e/x)]),x) for x in [e+(1-e)*i/400 for i in range(1,400)])[0],6))
print('6. Gilmer: H(A or B) against H(A) for families')
def ent(d): return -sum(p*log(p) for p in d.values())
for name,F_ in (('{},1,2,12',[0,1,2,3]),('1,12,13,123',[1,3,5,7]),('chain',[0,1,3,7])):
    d={}
    for a in F_:
        for b in F_: d[a|b]=d.get(a|b,0)+1/len(F_)**2
    print('   ',name,'log|F| =',round(log(len(F_)),3),'entropy of the union',round(ent(d),3))
print('7. the stronger form: E H(xy) >= (m/phi) E H(x)');w=9
for _ in range(20000):
    n=random.randrange(1,6);x=[random.random()**random.choice((.3,1,3)) for _ in range(n)];p=[random.random()**2 for _ in range(n)];s=sum(p);p=[q/s for q in p]
    m=sum(a*b for a,b in zip(x,p));L=sum(p[i]*p[j]*H(x[i]*x[j]) for i in range(n) for j in range(n));R=m/phi*sum(b*H(a) for a,b in zip(x,p));w=min(w,L-R)
print('   20000 random laws, smallest difference',w)
print('8. union-closed families on 4 points: entropy of the union against log|F|');b=0;c=0
def closed():
    F=set(random.sample(range(16),random.randrange(2,6)))
    while 1:
        N=F|{a|b for a in F for b in F}
        if N==F: return F
        F=N
for _ in range(3000):
    F_=closed();d={};k=len(F_)
    for a in F_:
        for e in F_: d[a|e]=d.get(a|e,0)+1/k/k
    m=min(sum(1 for s in F_ if not s>>i&1)/k for i in range(4));assert ent(d)<=log(k)+1e-12 and ent(d)>=m/phi*log(k)-1e-12;c+=1
print('  ',c,'families: (m/phi) log|F| <= entropy of the union <= log|F|')
print('   n=100: C(100,38) =',comb(100,38)==comb(100,62))
