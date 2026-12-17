"""Rational constant checks for sparse lengths and the Fourier assembly."""
from fractions import Fraction as F
from math import factorial
def ex(x):
 assert 0<=x<=50
 return sum(x**i/factorial(i) for i in range(181))
def upper(x):return ex(x)+2*x**181/factorial(181)
one=F(1)
# delta<=1.5*2^(-r/2), one divisor=2, others <= r*2^(-2r/3)
# r=40: 40*2^(-40/6)=0.39. Use 1.5.
assert 40**6*2**6 < 2**40
assert F(41,40)**6<2
assert F(41,40)**8<2
r=40;d=F(3,2*2**20);S=157
R=F(S*S*r,2**r)
assert r*d< F('.000058') and S*d<F('.000225')
assert R < F('.00096')**2
assert (1+d)**S*(1+R/(1-F('.00096'))) < F('1.001')
assert (6*S*d < F('.002') and 36*R<F('.00004'))
assert 1/(1-6*S*d)/(1-6*F('.00096')) < F('1.01')
# bound on sum W h² exp h, h≥1
assert 2*F('1.01')*(6*r*d+36*F(S*r*r,2**r)) < F('.0008')
assert F('1.001')*F(41,40)*F('.0008')*2 < F('.002')
assert 2*R/F(2**r,r)/(1-d)**2<F(1,10**12)
assert F(1,1)-F(1,2)*(F(8,38)/2)**2>F('.99')
assert F(32,41)*F('1.02')<1
assert F(64,12*6144*F('.99')**3)<F('.001')
assert upper(one)<3
assert F('.005')+F('.002')*64<F('.16')
assert F('.005')+F('.002')*16<F('.1')
# far decay
assert F(41,40)**3<2
assert 2**20 > (F(3,2)+S*7)*900
assert (F(1600,1)*(F(41,40)**2))**8<2**(41*40//4)
assert 3*1600 < 2**20
print('sparse comparisons passed')
assert (1+d)**S< F('1.001')
assert 1/(1-6*S*d)/(1-6*F('.00096'))<F('1.01')
assert F('1.001')*F('.0008')+ F('.001')<F('.002')
assert 2*d+F('.00096')<F('.001')
assert F('.001')*upper(F(3))*S < F('3.2')
assert F('.49')*64-F('3.2')-F('.01')>F('15.36')
assert ex(F('.75'))>2 and upper(F('.69'))<2
assert F(3,4)*F('.69')/5>F('.1')
assert S==157 and F(S,2**20)*7+d+F(1,2**20)<F('.0011')
assert F('1.001')*F(6144)**8<ex(F(50))**12
assert F(6144)**2>upper(F('15.36'))
assert 2*F('.999')*F(2**40,40)<2*F(2**40,40)*(1-d)
print('far comparisons passed')
