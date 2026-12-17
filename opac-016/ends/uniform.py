from fractions import Fraction as F
from math import factorial
def expLo(x):return sum(x**j/factorial(j) for j in range(61))
def expHi(x):return expLo(x)+2*x**61/factorial(61)
r=100
assert F(3,2)**r>4*r**7
assert F(3,2)>(F(r+1,r))**7
assert F(8,10)*F(4,10)>F(3,10)
assert F(11,10)*expHi(F(10))/10<2500
assert F(3,4)*r*r>2500
# probability terms
assert expHi(F(4,10))<F(3,2)
assert 4*F(11,1)/expLo(F(8))+F(100**2,3**100)<F(2,100)
assert F(1,2)*(1-1/expLo(F(50)))-F(4*100**2,1)*F(2,3)**100>F(4,10)
assert F(11,10)*sum(F(r**(k+1),factorial(k+2)) for k in range(1,5))<F(r**6,1000)
assert F(11,10)*F(4,3)*(sum(F(r**(k+1),2**k*factorial(k+2)) for k in range(1,4))+F(r**4,720))<F(r**4,200)
assert F(8,11)*F(93**2,56*10)*F(15,16)>1
# near integral
assert 8**2*F(205,1000)*F(2,r**2)<F(6,100)**2
assert 128*F(1,r**2)<F(13,1000)
assert 8**2*F(3,2)<r
assert F(12**2*3,2*r*r)<F(47,100)**2
assert F(6,9*r*r)<F(12,1000)**2
assert F(2,3*r*r)<F(1,59**2)
assert F(1,1-F(1,8))**2<F(14,10)
assert F(1,1-F(1,8))**4<2
assert F(1,2)*(1-F(1,24))**2/(1+F(4,9))>F(3,10)
assert F(21,100)*12+F(7,100)<F(2,100)*12**2
assert F(1,24)*F(1,1)**2/(F(28,100)**2)*(1+144*F(28,100))/expLo(144*F(28,100))<F(1,1000)
# Far integral
assert expLo(F(11,10))>3
assert 2<expLo(F(6*r,10))
assert F(4,9)*F(45,100)*F(9,16)>F(1,10)
assert F(49,100)/(1+F(49,400*r))-F(2*49,100**2*4)>F(45,100)
assert F(4,9)*F(8,10)*F(45,100)/F(22,10)>F(7,100)
assert 2*F(11,8)*F(4,3)<4
assert F(1,10)*(1-F(1,24))**2>F(9,100)
assert F(64,r**3)*(F(9*r**4,100)-2)/(1+F(64,r**3))>F(57*r,10)
assert F(8,100)*F(r,r+1)>F(11,200)
assert r**5//20>10**6
assert F(1,2)-F(2,10**6)>F(49,100)
assert F(49,100)*F(4,10)/(1+F(4,10*r*r))>F(1,10)
# All final power estimates after increasing L or i to their worst endpoint.
assert 200*1000<2**r and 10*r**4*1000<2**r
assert 16*(2*r**5)**2*1000<2**(7*r*r//100-4*r)
assert 100*r**20*1000<2**(r**3//200-4*r)
assert 1000*r**15*1000<2**min(1000,r**4//200)
assert 10**5*r**17*1000<2**min(1000,r**6//400)
print("Uniform endpoint constants passed.")
