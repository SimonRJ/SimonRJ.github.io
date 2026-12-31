# Rigorous upper bounds for |g^{(j)}(z)|, g(z)=1/(1+e^z), on boxes covering [0,X]x[0,Y]
# by ball arithmetic (python-flint acb). Output prefix-max tables.
import math, pickle, sys
from flint import arb, acb, fmpz_poly, ctx
ctx.prec = 80
H = 0.01; X = 2.6; Y = 1.8
NX = round(X/H); NY = round(Y/H)
JS = [2,3,4,5,6,7,9]
# P_j with g^{(j)} = P_j(g):  P_0 = x, P_{j+1} = P_j' * (x^2 - x)
P = {0: fmpz_poly([0,1])}
q = fmpz_poly([0,-1,1])
for j in range(1, 11):
    P[j] = P[j-1].derivative() * q
def up(a):  # float upper bound of a nonnegative arb
    v = float(a.mid()) + float(a.rad())
    return math.nextafter(math.nextafter(v, math.inf), math.inf)
def horner(poly, z):
    c = poly.coeffs(); r = acb(0)
    for k in range(len(c)-1, -1, -1):
        r = r*z + int(c[k])
    return r
box = {j: [[0.0]*NY for _ in range(NX)] for j in JS}
for ix in range(NX):
    xm = (ix+0.5)*H
    for iy in range(NY):
        ym = (iy+0.5)*H
        z = acb(arb(xm, H/2*1.000001), arb(ym, H/2*1.000001))  # slightly inflated so boxes overlap
        gz = 1/(1+z.exp())
        z0 = acb(xm, ym); g0 = 1/(1+z0.exp())
        rr = arb(H/2*1.000001)*arb(2).sqrt()   # half-diagonal: every point of the box is within rr of z0
        for j in JS:
            # |g^(j)(z)| <= |g^(j)(z0)| + rr * sup_box |g^(j+1)|  (mean value along segment inside the box)
            v = abs(horner(P[j], g0)) + rr*abs(horner(P[j+1], gz))
            box[j][ix][iy] = up(v)
# prefix max: B[j][ix][iy] = max over boxes ix'<=ix, iy'<=iy
B = {}
for j in JS:
    T = [[0.0]*NY for _ in range(NX)]
    for ix in range(NX):
        for iy in range(NY):
            v = box[j][ix][iy]
            if ix: v = max(v, T[ix-1][iy])
            if iy: v = max(v, T[ix][iy-1])
            T[ix][iy] = v
    B[j] = T
pickle.dump({'H':H,'NX':NX,'NY':NY,'B':B,'box':box}, open('btab.pkl','wb'))
for j in JS:
    print(j, 'B(0.1,0.1)=%.4g B(2.6,0.1)=%.4g B(2.6,1.0)=%.4g B(2.6,1.8)=%.4g' % (B[j][4][4], B[j][NX-1][4], B[j][NX-1][49], B[j][NX-1][NY-1]))
