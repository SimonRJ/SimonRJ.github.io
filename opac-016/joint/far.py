from exact import *
for r in range(17,140):
 g=labels(r);m,B,C=check(r)
 h=2*m
 assert h>=7680 and 1000*h*r<=1007*2**r
 assert all(1000*g[j]*r>=935*comb(r,j) for j in range(1,r))
 assert abs(B[1])<=2 and abs(C[1])<=2
 for e in (-1,1):
  D=[b+e*c for b,c in zip(B,C)]
  assert 1000**2*D[1]**2<=h*h*r
  assert 998*h*r<=1000*D[2]<=1002*h*r
  assert 500**2*D[3]**2<=r**3*h*h
  assert 100*D[4]<=301*h*r*r
# Taylor bounds
def ex(t,n=140):
 if t<0:t=F(t)
 t=F(t)
 return sum(t**i/factorial(i) for i in range(n+1))
assert F(998,1000)*(1-F(3,7680))-F(16,17*7680)>F(99,100)
assert F(1002,1000)+F(16,17*7680)<F(101,100)
assert 3*F(1002,1000)+F(4,1000)<=F(301,100)
assert F(302,100)/12<F(26,100) and F(302,100)*4/7680<F(2,1000)
assert F(782,1000)**2*500>300
assert F(782,1000)**2*250>150
assert 1-F(1,ex(F(2,5)))-F(4,1000)>F(60,185)
assert 1-F(1,ex(2))-F(4,1000)>F(156,185)
assert F(935,1007)>F(925,1000)
assert 2*F(16**141,factorial(141)) < ex(16)/100
# near upper bound with prefactors
assert F(108,100)**299 > 10*ex(16)*F(101,100)
for d,k in [(288,F(158,16)),(748,F(158**2,64))]:
 assert (1+F(158,960))**(2*d)>100*158*ex(16)**2*F(101,100)**2*k**12
 assert F(d*158,960+158)>13
assert F(91,100)*F(9,17)>F(48,100)
assert ex(F(48*158,100))>5*158**9
assert F(91,100)*F(4,25)>F(14,100)
assert 2**(14*76)>5*7680**18
assert F(1,7680)+F(251,1000)/87<F(3,10)/87
assert F(15,10)/3*8**3/9/ex(F(1536,100))<F(7,10**6)
assert F(10*(1+8*4),39**5)<F(4,10**6)
assert 7680**5>800**6 and 7680**4>960**3
assert F(1,7680)+F(251,1000)/87<F(3,10)/87
print('All frequency checks passed')
