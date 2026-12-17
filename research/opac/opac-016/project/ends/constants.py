from fractions import Fraction as F
from math import factorial,comb
from colors import conf,colors
def ex(x):return sum(x**j/factorial(j) for j in range(16))+2*x**16/factorial(16)
def sinc(x):return 1-x*x/6
def mob(d):return {1:1,2:-1,3:-1,6:1,17:-1}.get(d,0)
for r,rev in [(17,0),(18,0),(18,1),(17,1)]:
 nums=[sum(mob(d)*(-1)**(j+j//d)*comb(r//d,j//d) for d in range(1,r+1) if r%d==0 and j%d==0) for j in range(r+1)]
 assert [r*y for y in colors(r,rev)]==(nums[::-1] if rev else nums)
 e,m,g=conf(r,rev)
 f={-1:1,0:m+1} if e else {0:1}
 f.update(dict(enumerate(g,1)))
 L=[e+sum((1 if j%2==0 else -1)*(b-j)*n for j,n in f.items() if j<b) for b in range(0,len(g)+1,2)]
 assert all((2*k-(3 if e else 4))*1025+L[k]>1 for k in range(2 if e else 3,len(L)))
 assert L[1]>=-31
 print(r,rev,'knot offsets',L)
# Fourier weights and phase
assert F(15*12,390)<F(47,100)
assert (1-F(47,200)**2/2)**(-2)<F(107,100)
assert F(1,2)/(1-F(47,200)**2)<F(54,100)
assert sinc(F(47,200))**2/(2*(1+F(12,59)**2))>F(46,100)
assert F(107,100)**2<F(115,100)
assert sinc(F(12,2*390))**2>F(99,100)
# Integral comparison
assert F(21,100)**2/F(2,10)+F(7,100)<F(291,1000)
assert ex(F(291,1000))<F(134,100)
for a,lo,hi in [(54,110,120),(46,138,150),(41,150,170)]:
 assert F(lo,100)**2 < F(314,100)/(16*F(a,100)**3)
 assert F(hi,100)**2 > F(22,7)/(16*F(a,100)**3)
assert F(105,8)/F(46,100)**3*F(12,1000)**2/2 < F(1,100)
assert F(99,100)*F(110,100)+F(99,100)*F(138,100)-F(134,100)*F(170,100)>F(16,100)
# Cauchy constants
for m in (7,8):
 assert 2*3**14*factorial(m)*(F(251,100)/m)**m<10**8
assert F(8,13000)<F(1,1000)
assert F(8,860)<F(1,100)
assert F(101,100)+F(103,100)*F(3,5)<F(163,100)
assert F(163,100)*8<14
# Outside the near arc
assert F(7,10)*sinc(F(7,20))**2*1700>1000
assert 10**8*F(3400**2,24*998)*(1+F(12**2,3400))**(-998)<F(1,1000)
assert 4*(F(1,4)*sinc(F(1,4)))**2>F(24,100)
d=F(15,100)
for j in [6,8]:
 z=1-d
 assert d*d*z**j/(1-z**j)**2>F(11,1000)
assert 4*F(22,7)*10**8*(87/d)**3*(1+F(24,100)*F(11,1000)/d**2)**(-572)<F(1,1000)
assert (1-z**5)/(1+z**5)+F(1,4)+F(1,100)<F(7,10)
assert 4*F(22,7)*10**16*F(7,10)**700*87**3<F(1,1000)
assert F(15,100)*F(7,22)>F(4,100)
# Lower bound on F, use exp(−u) ≥ z ≥ 0.85
assert F(1,1)+F(17,100)>F(20,17)-F(17,100)**2/2
assert sum(F(1,factorial(j)) for j in range(8))>F(2718,1000)
print("Fourier and comparison constants passed.")
