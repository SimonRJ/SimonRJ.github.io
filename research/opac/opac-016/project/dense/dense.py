"""Exact auxiliary calculations for Dense.tex. Run with assertions enabled."""
from math import comb, factorial, gcd, isqrt
from fractions import Fraction as F
from sympy import mobius, divisors

for r in range(17,80):
    colors=[0]
    for j in range(1,r+1):
        u=sum(int(mobius(d))*(-1)**(j+j//d)*comb(r//d,j//d)
              for d in divisors(gcd(r,j)))
        assert u % r == 0
        if j<r: assert abs(u-comb(r,j))*(r-1)<=comb(r,j)
        colors.append(u//r)
    M=sum(colors)
    assert M>=7700 and M*r*1000<=1007*2**r
    if r>=24:assert M>=690000
    for k in (0,1):
        m=sum(colors[k::2])
        assert m*2==M
        moments=[sum(colors[j]*(2*j-r)**n for j in range(k,r+1,2))
                 for n in range(5)]
        assert abs(moments[1])<=2
        assert abs(moments[2]-r*m)*2000<=r*m
        assert moments[3]**2*10000**2<=11**2*r**3*m**2
        assert moments[4]<=3*r*r*m
    assert 4*10**12<=126**2*m*m*r
print('Parity moments, label sizes and relative errors passed for 17 through 79.')

def exp_upper(t):
    assert 0<=t<=1
    return sum(t**j/F(factorial(j)) for j in range(21))+2*t**21/factorial(21)
def exp_low(t):
    assert t>=0
    return sum(t**j/F(factorial(j)) for j in range(61))

def surd(t):
    return F(isqrt((t*10**28).__floor__())+1,10**14)
def c(x):
    return F(str(x))
assert 17**3 * 1000**3 < 7**3 * 2**34
assert 5*80**3*10000<2**40
assert F(1,158)+F(13,690000)<c('.0064')
assert F(1,268)+F(13,7700)<c('.0064')
assert F(32,7700)<c('.0064')
assert c('1.1')**8<=c('2.2')
assert c('1.1')**8<32*c('.1')*c('1.01')**3
assert 2*c('.000126')*surd(F(15400))<c('.032')
assert c('.0064')/24*(c('1.002')*100+c('6.01')*48)<c('.109')
assert c('.0064')/24*(c('3.004')*64+c('6.01')*25)<c('.099')
assert c('.998')-c('3.1')*c('.8')/12 > c('.78')
assert c('3.1')*2/7700<c('.001')
assert c('.78')**2 /c('.002')>=304
assert F(880,780)**304>exp_upper(F(1))**36
assert F(304,944)>c('.32')
for j in range(5):
    assert F(2*10**(j+1),59-j)*10**8 < exp_low(F(36)-64*c('.08'))
assert c('1.84')*(1-1/exp_low(c('.4'))-c('.003'))>c('.59')
assert F(15,16)/c('1.007')>c('.92')
for j in [0,1,2,4]:
    # 0.59*7700/16=4543/16
    v=2*(F(22,7)*surd(F(158)))**(j+1)/(j+1)
    loss=F(1)+F(8*158,7700)
    assert (10**8*v)**16 <loss**4543
    if j<=2:
        assert (v*exp_upper(c('.4'))**64/c('.0011'))**16 < loss**4543
print('Logarithmic and angular bounds passed.')

assert c('.0064')*surd(1/c('.94'))*(F(3,24)/c('.94')**2+
       F(15,72)/c('.94')**3)<c('.003')
for j,bound in enumerate(['1.04','1.07','1.11','1.99','3.53']):
    if j==3:continue
    assert (surd(1/c('.94')**(j+1))*(3 if j==4 else 1)+F(1,10**7))/c('.995')<c(bound)
for j,bound in ((0,'1.18'),(2,'1.51')):
    assert (c('1.03')*surd(1/c('.78')**(j+1))+c('.0012')/2)/c('.995')<c(bound)
assert c('.0064')*c('1.0005')/4<c('.001601')
assert c('.0011')*c('.08')/6<c('.000015')
assert exp_upper(c('.0256'))<c('1.03')
a=c('.000126')
assert (c('1.18')*c('.00025')+c('1.51')*c('.001601')+
 c('1.03')/2*51*(2*a)**2*c('1.11')+
 c('.04002')*c('.08')/6*c('3.53')+(c('2.2')*a)**2/2)<c('.0047')
assert c('1.18')*c('.0008')+c('1.03')/2*c('1.02')*c('.04002')**2*c('1.11')<c('.0019')
assert 1/exp_low(c('1.6'))+c('.005')*16+c('.002')*16**2<1
print('Normalisation and integrated error bounds passed.')
