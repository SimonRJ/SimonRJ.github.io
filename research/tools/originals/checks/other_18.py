"""Checks for the Other-18 page: colourings of a circle from fields with 2^p elements."""
import itertools as it
import numpy as np
POLY={2:0b111,3:0b1011,5:0b100101,7:0b10000011,11:0b100000000101,13:0b10000000011011}
def seq(p):
    """colour n by the top bit of alpha^n"""
    x=1;out=[]
    for _ in range(2**p-1):
        out.append(x>>(p-1)&1);x<<=1
        if x>>p&1: x^=POLY[p]
    assert x==1 and len(out)==2**p-1;return np.array(out)
def order_ok(p):
    x=1;s=set()
    for _ in range(2**p-1):
        s.add(x);x<<=1
        if x>>p&1: x^=POLY[p]
    return len(s)==2**p-1
def colour(P):
    Q=1
    for p in P: Q*=2**p-1
    n=np.arange(Q);return sum(seq(p)[n%(2**p-1)] for p in P)%2
def longest(c):
    """longest one-coloured progression (terms may repeat) for each colour; step d and Q-d give the same"""
    Q=len(c);best=[0,0];i=np.arange(Q)
    for d in range(1,Q//2+1):
        for col in (0,1):
            ok=c==col;run=ok.copy();L=0
            while run.any():
                L+=1;run&=ok[(i+L*d)%Q]
                if L>60: return best,('whole circle',d,col)
            best[col]=max(best[col],L)
    return best,None
print('primitive polynomials',[(p,order_ok(p)) for p in POLY])
print('p=2',seq(2),' p=3',seq(3),' p=5',''.join(map(str,seq(5))))
for P in ((2,),(3,),(5,),(7,),(11,),(2,3),(2,5),(3,5),(2,7),(3,7),(2,3,5),(5,7),(2,3,7)):
    c=colour(P);b,bad=longest(c);s=sum(P);assert bad is None and b[1]<=s and b[0]<=s-1,(P,b,bad);print('  primes',P,'k =',s+1,'circle',len(c),'line',s*len(c),'; longest runs: colour 0',b[0],', colour 1',b[1])
c=colour((2,3));L=np.tile(c,5);n=len(L)
bad=[(a,d) for d in range(1,n) for a in range(n-5*d) if len(set(L[a+d*j] for j in range(6)))==1];print('line of',n,'numbers from 2+3: 6-term one-coloured progressions',bad)
# adding s more numbers: continue the pattern but flip the new numbers, with a good starting point
def line_ok(x,k):
    N=len(x)
    for d in range(1,(N-1)//(k-1)+1):
        i=np.arange(N-(k-1)*d);t=sum(x[i+j*d] for j in range(k))
        if ((t==0)|(t==k)).any(): return False
    return True
for P in ((2,),(3,),(5,),(2,3),(2,5),(3,5)):
    c=colour(P);s=sum(P);Q=len(c);found=[]
    for t in range(Q):
        for left in range(s+1):
            N=s*Q+s;x=np.array([c[(j-left+t)%Q] for j in range(N)]);x[:left]^=1;x[N-(s-left):]^=1 if s-left else 0
            if line_ok(x,s+1): found.append((t,left))
        if found: break
    print('  primes',P,': line of',s*Q+s,'numbers without a',s+1,'-term progression:',found[:3])
# sums of distinct primes
def primes(n): S=[1]*(n+1);S[:2]=[0,0];[S.__setitem__(slice(i*i,None,i),[0]*len(S[i*i::i])) for i in range(2,int(n**.5)+1) if S[i]];return [i for i in range(n+1) if S[i]]
pr=primes(3000);pset=set(pr)
def greedy(n):
    out=[]
    while n>1:
        p=max(q for q in pr if q<=n);out.append(p);n-=p
    return out,n
worst=9
for k in range(3,2000):
    out,r=greedy(k-1);assert len(set(out))==len(out) and sum(out)+r==k-1
    f=1
    for p in out: f*=1-2.0**-p
    worst=min(worst,(k-1)/k*f/2*2.0**-r)
print('greedy primes, k<2000: smallest value of (lower bound)/(k 2^k) =',round(worst,4))
gap=0
for N in range(18,2000):
    t=3 if N%2 else 4;best=None
    L=[p for p in pr if p<=N and p>2]
    if t==3:
        for a in [p for p in L if p<N/3][::-1]:
            for b in [p for p in L if p>a and N-a-p>p][::-1]:
                if N-a-b in pset: best=(a,b,N-a-b);break
            if best: break
        if best and N>1000: gap=max(gap,1-best[0]/(N/3))
print('odd numbers 1000..2000 as three distinct primes: smallest prime is at least',round(1-gap,3),'of N/3')
print('gcd(2^a-1,2^b-1)=2^gcd-1:',all(np.gcd(2**a-1,2**b-1)==2**int(np.gcd(a,b))-1 for a in range(1,25) for b in range(1,25)))
