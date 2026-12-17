from fractions import Fraction as Q
T=13
r=10000*T
el=Q(2718,1000)
assert T+1<=r//600
assert T*300**(T+1)*100 < el**(7*T)
assert 300*Q(T+1,T)<el**7
assert Q(r-2,r-T-2)<Q(1001,1000)
assert Q(95,100)*Q(r-2,r)-Q(1001,1000)*Q(3,20)>=Q(799,1000)
assert Q(101,99)*Q(1001,999)<Q(103,100)
assert Q(3,20)+Q(2,r)<Q(1501,10000)
assert 5*Q(103,100)*Q(1501,10000)<Q(799,1000)
print("Both orientation checks in the outer 15% passed.")
