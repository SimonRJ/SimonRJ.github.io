from exact import *
r=140;H=4*10**39;S=50000
assert 2**(r-1)>r*H
assert 3*r**5*10**9<2**(r//2)
assert (2**11*r**3*10**10)**2<H
assert F(141,140)**10 < 2
gauss=[1,0,1,0,3,0,15,0,105]
# Normalized single-colour comparison
err=F(1,10**9)
assert F(2,10**10)*S < F(1,10**3)
assert 105*((1+err)**4-1)+4140*106*F(1,10**25)<F(6,10**7)
assert F(2*106*S**6,H-S*S)<F(1,10**8)
assert F(2*106*S**6,H)<F(1,10**8)
# Uniform derivative majorants
d=F(1,10**29) # bound for normalized signed colour moment
assert d*d*H>=F(1,10**20)
U=X;V={(0,1):F(1,2),(0,0):F(-1,2)}
A=[0,F(1,10**9),1+F(1,10**8),F(1,10**8),F(7,10**5),F(1,10**8),F(1,10**8),F(1,10**8),F(2,10**12)]
def term(j,i,l):
 # h u^i v^l / Z^j (even), sqrt(h) u^i v^l / Z^j (odd)
 if j%2==0:
  assert (i-l)%2==0 and i>=2-l
  a=(i+l)//2-1
  return F(1,H**a * S**(j//2-1-a))
 assert (i-l)%2==1 and i>=1+l
 a=(i+l-1)//2
 return F(1,H**a * S**((j-1)//2-a))
for j in range(2,9):
 U,V=dif(U),dif(V)
 a,b=[sum(z*term(j,i,l) for (i,l),z in T.items()) for T in (U,V)]
 if j%2==0:assert (gauss[j]+err)*a+d*b<A[j]
 else:assert F(1,10**10)*(a+b)<A[j]
# Bell polynomial upper bounds
T=[1]
for n in range(1,9):
 T.append(sum(comb(n-1,i-1)*A[i]*T[n-i] for i in range(1,n+1)))
 assert T[n]<=[1,1,2,1,4,1,16,1,106][n]
 if n%2==1: assert T[n]<F(1,10**5)
 else:
  assert T[n]-gauss[n]*A[2]**(n//2)<[0,0,F(1,10**9),0,F(1,10000),0,F(2,1000),0,F(2,100)][n]
# Moments before exact centering and variance normalization
low=[0,0,1-F(2,10**6),0,F(29993,10000),0,F(14990,1000),0,F(1047,10)]
high=[0,F(1,10**8),1+F(2,10**6),F(1,10**5),F(3001,1000),F(1,10**5),F(1501,100),F(1,10**5),F(1051,10)]
for n in [4,6,8]:
 c={4:6,6:15,8:28}[n]
 major=gauss[n]*A[2]**(n//2)
 rem=T[n]-major
 assert T[n]<high[n]
 assert gauss[n]*(1-err)**(n//2)*(1-c*(F(1,S)+F(2,H)))-rem-F(1,10**10)>low[n]
 # independent labels: distinct pairing lower bound
 assert gauss[n]*(1-F(comb(n//2,2),140*41))-F(1,10**6)>low[n]
assert (1-err)*(1-F(2,H))-d-A[1]**2>low[2]
C=[1,0,1,F(1,1000),F(3003,1000),F(15,1000),F(1505,100),F(15,100),106]
D=[0,0,1,0,F(2999,1000),0,F(1498,100),0,104]
for n in range(3,9):
 shift=106*((1+high[1])**n-1)
 assert (high[n]+shift)**2 < C[n]**2*(low[2]-high[1]**2)**n
 if n%2==0:assert low[n]-shift>D[n]*high[2]**(n//2)
assert 6145*(low[2]-high[1]**2)>4*38**2
# Independent products
assert 20*C[3]**2/2+15*C[4]<3*C[6]
assert 15*D[4]-20*C[3]**2/2>3*D[6]
assert 10*C[3]*F(3,2)<2*C[5]
assert 21*C[5]+35*C[3]*C[4]*F(3,4)<3*C[7]
assert 28*C[6]+56*C[3]*C[5]<4*C[8]
assert 28*D[6]-56*C[3]*C[5]>4*D[8]
assert 70*C[4]**2<6*C[8] and 70*D[4]**2>6*D[8]
J=[1,0,F(1000058,10**6),C[3],F(30034,10**4),F(1501,10**5),F(15053,1000),F(1501,10**4),F(106025,1000)]
for n in range(2,9):
 assert sum(comb(n,j)*C[n-j]*F(1,76**j*(j+1)) for j in range(0,n+1,2))<=J[n]
print('Large lengths, product closure and jitter bounds passed.')
