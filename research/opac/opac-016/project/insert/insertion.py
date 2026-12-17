"""Integer and rational audit of constants for the mixed-tail insertion note."""
from fractions import Fraction as Q
from math import comb, factorial
from sympy import divisors, mobius

for r in range(18,40,2):
    numer=[sum(int(mobius(d))*(-1)**(j+j//d)*comb(r//d,j//d)
               for d in divisors(r) if j%d==0) for j in range(r+1)]
    assert all(z>=0 and z%r==0 for z in numer)
    f=[z//r for z in numer]
    m=sum(f[::2])
    assert sum(f[1::2])==m and m*r>=2**(r-2)
    for shift in (0,1):
        assert abs(sum(f[j]*(j-r//2) for j in range(shift,r+1,2)))<=1
        assert 3*sum(f[j]*(j-r//2)**2 for j in range(shift,r+1,2))<=m*r
print("Both parity moments and colour counts passed at lengths 18, 20, ..., 38.")

el=Q(2718,1000)
eu=Q(2719,1000)
partial=sum(Q(1,factorial(i)) for i in range(9))
assert el<partial<partial+Q(2,factorial(9))<eu
assert eu< Q(80,48)**2
assert el**5>130
assert Q(41,13)>eu
assert el**4>Q(41,13)**2
T=13
J=4*T
r=10000*T
assert Q(999,1000)*10000**T>r*eu**(8*T)
assert Q(10000*T,T+1)>eu**8
assert Q(1,r-1)<Q(1,1000)
assert Q(999,1000)*(r-1)/2>=Q(r,3)
assert T+1<=r//300
assert T*100**(T+1)*100<el**(7*T)
assert 100*Q(T+1,T)<el**7
assert el**(7*T)>100
assert Q(101,100)**2*Q(42,41)<2
assert Q(1001,1000)/Q(999,1000)**2*2<3
assert 6*eu**(3*T)*(J+1)**8 < (Q(1000,6)*2**J)**2
assert eu**3*Q(J+5,J+1)**8 < 2**8
assert Q(105,95)*Q(1001,999)<Q(112,100)
assert Q(40,41)*Q(J-1,J)>=Q(95,100)
assert Q(95,100)*Q(r-2,r)-Q(3*162,10000)>=Q(90,100)
assert Q(90,336)-Q(162,10000)>Q(1,4)
assert Q(10000,4*162)>10
assert 2*500<=81*T
P=Q(10000,81)
assert (P**2/32)**500 > (3*P)**501*Q(6,5)**500
assert Q(6,5)**10>5
assert 3*81*T*40 < r-4
assert Q(4,5)*(Q(975,1000)**2-Q(1,10**10))>Q(3,4)
assert el**12>100000
assert Q(675,1000)+Q(6*13,100000)+Q(1,256)+Q(4*18,82*14)+Q(1,6144)<Q(3,4)
assert Q(225,1000)+Q(2*13,100000)+Q(18,82*14)<Q(1,4)
print("All growth, separation, variance and weight constants passed.")
