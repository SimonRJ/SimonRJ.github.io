"""Check the scalar margins in the central argument with rational arithmetic."""
from fractions import Fraction as F
from math import factorial,isqrt
def below(x):
 assert 0<=x<=12
 return sum(x**j/factorial(j) for j in range(61))
def above(x):return below(x)+2*x**61/factorial(61)
def sqrt_hi(x):
 return F(isqrt((x*10**32).__floor__())+1,10**16)
pi=F('3.14159')
def mom(c,j):
 # upper bound on (1/pi) integral_0^infty y^j exp(-c y^2)dy
 if j==0:return sqrt_hi(1/(pi*c))/2
 if j==1:return 1/(2*c*pi)
 return (j-1)/(2*c)*mom(c,j-2)
def tail(c,j):
 return 4**j/(pi*below(16*c)*(8*c-F(j,4)))
assert F('.994')**2<F('.99') and F('1.006')**2>F('1.01')
assert F(1,8)/(1-F(8,2*38)**2/2)<F('.13')
for p,b in enumerate(['.0077','.018','.05']):
 c=F('.4')
 err=F('.005')*mom(c,p+2)+F('.002')*mom(c,p+4)
 err+=tail(F('.34'),p)+tail(F('.5'),p)+F('.000011')
 err+=F('.13')/38**2*mom(F('.34'),p+2)
 assert err<F(b)
 print(p,'total upper bound in millionths, rounded up',int(10**6*err)+1)
def lo(x):return 1/(sqrt_hi(2*F(22,7))*above(x*x/2))
def hi(x):return sqrt_hi(1/(2*pi))/below(x*x/2)
for x in [F('.06')*F('.994'),F('2.6')*F('1.006')]:
 assert x*lo(x)>F('.023')
x=F('.2')*F('1.006')
assert (1-x*x)*lo(x)>F('.37')
x=F('2.58')*F('.994')-F(1,38)
y=F('1.92')*F('1.006')+F(1,38)
assert lo(y)-2*hi(x)>F('.026')
assert F('2.6')**2-F('.09')**2>F('2.58')**2
assert F('.06')+F(3,2*38)<F('.11')
assert F('.06')+F(7,2*38)<F('.2')
print('Central signs and two-height comparison passed')
