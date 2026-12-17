"""Rational checks for the descending-length product argument."""
from sympy import symbols, Poly, expand, mobius, divisors
from fractions import Fraction as F
from math import comb

# Coefficients in a-6, allowing either divisibility at 3 and 5.
a,x = symbols('a x')
for e3 in [0,1]:
 for e5 in [0,1]:
  for v in [2,3,4]:
   b=(a*(2*a-1)-e3)/3
   c=a*(a-1)*(2*a-1)/6
   z=(a*(a-1)*(2*a-1)*(2*a-3)-6*e5)/30
   r2=b+a*(a-1)/2
   r3=c+a*b+int(v>=3)*a*(a-1)*(a-2)/6
   r4=z+a*c+b*(b+1)/2+int(v>=3)*a*(a-1)*b/2+int(v>=4)*a*(a-1)*(a-2)*(a-3)/24
   for g in [r2-a**2,a*(a-5)/6-r2+a**2,a*r2-r3-a*(a-1)/2,a*r3-r4-a**4/10,
             3*r3-a*r2,3*r4-a*r3]:
    q=Poly(expand(g.subs(a,x+6)),x)
    assert min(q.all_coeffs())>=0,(g,e3,e5,v,q)
print('Raw tail bounds passed for all parity and multiplicity cases.')

# Multilinear corner comparisons for rho of a product
for u in [F(1,2),F(7,6)]:
 for v in [F(1,2),F(7,6)]:
  assert u>=F(4,10) and v>=F(4,10) and u+v-u*v>=F(6,10)
print('Fourth coefficient product comparison passed.')

# Relative single-cycle colour estimate for the small odd lengths.
for r in range(19,40,2):
 for j in range(1,r):
  rf=sum(int(mobius(d))*(-1)**(j+j//d)*comb(r//d,j//d) for d in divisors(r) if j%d==0)
  assert (r-1)*abs(rf-comb(r,j))<=comb(r,j)
print('Short colour bounds passed at odd lengths 19 through 39.')

# Growth bounds, for a >= 12 and b >= 9, a <= 1.4 b.
assert F(19,17)*7*F(9,15)<F(47,10)
assert F(19,17)*6*F(3,5)<F(47,10)
assert F(19,17)/4<F(28,100)
assert F(3,5)*F(7,5)**2>F(7,6)
assert F(7,6)/6 < F(4,20)
# Error terms from summing unsuccessful moves and excess incoming multiplicity.
Z=F(7,6)
tail= F(1,9**4)*(4-3*F(1,9))/(1-F(1,9))**2
lost=2*Z*F(1,9**3)/(1-F(1,9))
up=F(9,4)*F(35,18)/12**2 + F(47,120)*Z*9*tail
down=F(28,100)*F(16,9)*Z*tail
assert lost<F(1,200) and up<F(1,25) and down<F(1,200)
assert F(47,10)/6<F(4,5) and F(28,100)*F(5,3)<F(4,5)
print('Transfer errors in millionths, rounded up:',*[1+int(10**6*c) for c in (lost,up,down)])
