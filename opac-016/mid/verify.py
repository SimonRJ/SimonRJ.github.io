"""Verify the full-row counts and scalar constants in Midpoint.tex, exactly."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,factorial

def exp_lower(x, n=60):
    return sum(F(x)**k/factorial(k) for k in range(n+1))
def exp_upper(x,n=20):
    assert 0<=x<1
    return exp_lower(x,n)+F(2)*x**(n+1)/factorial(n+1)

def rootupper(x,d):
    if d==2:
        return F(isqrt((x*10**48).__floor__())+1,10**24)
    lo,hi=0,10**24
    while hi>lo+1:
        m=(hi+lo)//2
        if F(m,10**24)**d >= x: hi=m
        else:lo=m
    assert F(hi,10**24)**d>=x
    return F(hi,10**24)

def mark(p):
    q=1-p;r=39;s=9*r
    D=lambda h:rootupper((p**h+q**h)**r,h)
    de=D(2)+D(3)+2*rootupper(F(r),2)*D(5)
    A=F(11,10)*r*D(2)**2
    rho=r*p*q**(r-1)
    U=lambda v:v*de+v*v*A/(2*(1-v*rho))
    assert 2*s*rho<1 and D(2)**2<F(82,100)**(2*r)
    assert U(s)<F(34,100) and U(2*s)<F(98,100)
    if p>=F(465,1000): assert U(s)<F(1,1000)
    print('Mark estimates passed at',p)

mark(F(232,1000));mark(F(465,1000))
assert F(444,1000)**2*F(4001,1000)/F(178,1000)*(exp_upper(F(34,100))-1)**2<F(86,100)**2
assert 3*rootupper(F(2*(9*39**2+1)),2)/2**20 < F(1,1000)
assert exp_lower(F(33,10))>F(9*39,13)
assert 10+2*F(33,10)+F(2,41)<F(43,100)*39
assert exp_lower(F(35,1000)**2*6144-F(3,1000))>400
tail=F(21,10)*(111/exp_lower(F(245,100000)*6144)+
  1/exp_lower(F(245,100000)*6150)/(1-1/exp_lower(F(245,100000)*41)))
assert tail<F(8,100000)
A=F(2*13**2,4**13)*(F(13**2,3)+1)/F(94,100)**2
rat=F(15,13)**4/16
assert A/(1-rat)<F(4,10000)
print('Excluded mass bounds passed')

rows={}
for line in Path('mid.log').read_text().splitlines():
    r,n,k=map(int,line.split()[:3])
    assert r not in rows and n==9*r
    cases=range(max(41,6144//r+1),n+1)
    assert k==sum((r-3)*s-2 if r%2 else (r-4)*s for s in cases)
    rows[r]=len(cases),k
assert set(rows)==set(range(27,39))
assert tuple(map(sum,zip(*rows.values())))==(1221,9195848)
print("Verified 1221 additional full rows and 9195848 required comparisons")
