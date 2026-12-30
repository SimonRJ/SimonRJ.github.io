# Rigorous check (ball arithmetic, python-flint arb) of the new small-rank bound:
# for n >= N0 and 0 <= m < 2 sqrt(n):  N(m,n) - N(m+1,n) > 0.
# See ../proof-notes.md for the argument; every inequality used is evaluated here.
import math, pickle, sys
from flint import arb, ctx
ctx.prec = 128
tab = pickle.load(open('btab.pkl','rb'))   # written by btab.py (run it first, in this folder)
H, NX, NY, BT = tab['H'], tab['NX'], tab['NY'], tab['B']
def Bj(j, ub, eta):
    # table cell (ix,iy) bounds |g^(j)| on [0,(ix+1)H] x [0,(iy+1)H] (boxes inflated by 1e-6 relative)
    ix = max(0, math.ceil(ub/H - 1e-7) - 1); iy = max(0, math.ceil(eta/H - 1e-7) - 1)
    assert (ix+1)*H + 1e-9 >= ub and (iy+1)*H + 1e-9 >= eta
    assert ix < NX and iy < NY, (ub, eta)
    return arb(BT[j][ix][iy])
pi = arb.pi()
N0 = int(sys.argv[2]) if len(sys.argv) > 2 else 925276
T0 = arb(N0) - arb(1)/24
b0 = pi/(6*T0).sqrt()            # beta at N0 (largest beta in range)
C0 = T0*b0                        # = pi^2/(6 beta0), smallest C
t1 = arb('0.3'); s0 = arb(1); L = 5
U = (2*arb(N0).sqrt() + arb('0.5'))*b0   # sup of u=(m+1/2)beta over n>=N0, m<=2sqrt n
print('beta0 =', b0, ' C0 =', C0, ' U =', U)
Uf = float(U.mid()+U.rad())
# ---------- main term constant lambda0 ----------
x = 2*C0
lam_exact = 1 - 6/x + 15/x**2 - 15/x**3 - (-2*x).exp()*(1 + 6/x + 15/x**2 + 15/x**3)
a = 7*C0/8
hor = (4*pi*C0).sqrt()/pi*(-C0/2).exp()*(8/a + 12/a**2 + 12/a**3 + 6/a**4)
lam0 = lam_exact - hor
print('lambda0 >=', lam0)
# ---------- tau / sigma grids ----------
def m_of(tau):  # min(1+tau^2/C0, 1+t1^2)
    v = 1 + tau**2/C0; w = 1 + t1**2
    return v if v < w else w
htau = arb('0.02'); NT = 300            # tau in [0,6]
hs = arb('0.02'); NS = 300              # sigma in [0,6]
sqpi = pi.sqrt()
def Fs2(s):  # int_0^s sig^2 e^{-sig^2}
    return sqpi/4*s.erf() - s/2*(-s*s).exp()
def Fs0(s):
    return sqpi/2*s.erf()
csig = (6*b0*(1+t1**2)).sqrt()
sw2 = []; sw0 = []
for j in range(NS):
    lo, hi = j*hs, (j+1)*hs
    sw2.append(((Fs2(hi)-Fs2(lo))/sqpi, hi)); sw0.append(((Fs0(hi)-Fs0(lo))/sqpi, hi))
smax = NS*hs
tail2 = (sqpi/4 - Fs2(smax))/sqpi; tail0 = (sqpi/2 - Fs0(smax))/sqpi
def Kint(j, ub, eta0, weights, tail):
    # 2 * int_0^inf w(sig) B_j(ub, eta0 + min(csig*sig, s0)) dsig  (both signs of sigma)
    tot = arb(0)
    for wgt, hi in weights:
        e = csig*hi
        e = e if e < s0 else s0
        tot += wgt*Bj(j, ub, float((eta0 + e).mid() + (eta0+e).rad()))
    tot += tail*Bj(j, ub, float((eta0+s0).mid()+(eta0+s0).rad()))
    return 2*tot
def Jint(ub, powm, kernel, with_abs_tau):
    # 2*int_0^inf m^powm e^{-tau^2/m} [|tau|] kernel(eta0(tau)) dtau, eta0 = min(ub tau/sqrt C0, ub t1)
    tot = arb(0); sC = C0.sqrt(); cache = {}
    for i in range(NT):
        lo, hi = i*htau, (i+1)*htau
        M = m_of(hi)
        eta0 = ub*hi/sC; cap = ub*t1
        eta0 = eta0 if eta0 < cap else cap
        key = float(eta0.mid()+eta0.rad())
        if key not in cache: cache[key] = kernel(arb(key))
        if with_abs_tau:
            cell = M/2*((-lo**2/M).exp() - (-hi**2/M).exp())
        else:
            cell = (M.sqrt()*sqpi/2)*((hi/M.sqrt()).erf() - (lo/M.sqrt()).erf())
        tot += M**powm*cell*cache[key]
    # tail tau > tau_max: m <= 1+t1^2, eta0 <= ub t1
    M = 1 + t1**2; tm = NT*htau
    if with_abs_tau: cell = M/2*(-tm**2/M).exp()
    else: cell = (M.sqrt()*sqpi/2)*(1 - (tm/M.sqrt()).erf())
    tot += M**powm*cell*kernel(ub*t1)
    return 2*tot
# ---------- B-terms (u-independent), all at beta0 ----------
b = b0; z1 = (1+t1**2).sqrt()            # zeta <= z1*beta
gam55 = arb('5.5').gamma()
E4coef = 2*b**10/arb(math.factorial(10))*(arb('1.48')*b).exp()*(gam55/(2*(arb('1.45')*b)**arb('5.5')) + (5/(arb('1.45')*arb(1).exp()*b))**5)
# int (1+t^2)^{21/4} e^{-Ct^2/(1+t^2)} dt <= J4/sqrt(C)
J4 = Jint(arb(0), arb(21)/4, lambda e: arb(1), False)
B_E4 = b**-2*E4coef*J4/sqpi
tau_out = (1+t1**2)**(arb(1)/4)*(s0/(6*b*(1+t1**2)).sqrt()).erfc()
zeta = lambda k: arb(k).zeta()
outerH = (z1*b)**2*2*(16/b**3 + arb('0.1357'))
for l in (2,3,4):
    outerH += 2*(z1*b)**(2*l)*((2/b)**(2*l+1) + 2*zeta(2*l+1)/pi**(2*l+1))
outerH *= tau_out
B_out = b**-2*(1+t1**2)**(arb(3)/4)*(1+t1**2).sqrt()*outerH
crude = (1/(2*pi))*b**-2*arb(2)**(arb(1)/4)*2*(1-t1)*(-C0*t1**2/(1+t1**2)).exp()*(arb('2.02')*(pi/b).sqrt() + arb('0.2')*b**2)*(4*pi*C0).sqrt()
eps_part = 10*b**-3*(-2*pi**2/b).exp()
sig = (1-1/arb(2).sqrt())/b - arb('0.52')
minor = arb(2).sqrt()*arb('1.01')*(2*pi).sqrt()*(4*pi*C0).sqrt()*b**arb('-3.5')*(-sig).exp()
Bt = B_E4 + B_out + crude + eps_part + minor
print('B-terms: E4 %s out %s crude %s eps %s minor %s' % (B_E4, B_out, crude, eps_part, minor))
# ---------- per u-interval ----------
du = float(sys.argv[1]) if len(sys.argv) > 1 else 0.02
worst = None; ua = 0.0; rows = []
while ua < Uf:
    ub = min(ua + du, Uf)
    A_ = arb(ua); B_ = arb(ub)
    # lower bound for g''(u)/u on [ua,ub]: e^{ua}/(1+e^{ub})^3 * (e^{ua}-1)/ua  (=1 factor if ua=0)
    fac = ((A_.exp()-1)/A_) if ua > 0 else arb(1)
    c = A_.exp()/(1+B_.exp())**3*fac
    J1 = Jint(B_, arb(5)/4, lambda e: Bj(3, ub, float(e.mid()+e.rad())), True)
    A1 = J1/(pi*C0).sqrt()
    J2 = Jint(B_, arb(3), lambda e: Kint(5, ub, e, sw2, tail2), False)
    A2 = 3*b0*J2/sqpi
    A3 = arb(0)
    for l in (2,3,4):
        J3 = Jint(B_, arb(l+1), lambda e, l=l: Kint(2*l+1, ub, e, sw0, tail0), False)
        A3 += 2*b0**(2*l-2)*J3/(sqpi*arb(math.factorial(2*l)))
    A = A1 + A2 + A3
    margin = c*lam0 - A
    ulo = max(ua, float(b0.mid())/2)
    need = Bt/arb(ulo)
    ok = (margin - need) > 0
    ratio = (A + need)/(c*lam0)
    rows.append((ua, ub, float(c.mid()), float(A1.mid()), float(A2.mid()), float(A3.mid()), float(ratio.mid()+ratio.rad()), bool(ok)))
    if worst is None or rows[-1][6] > worst[6]: worst = rows[-1]
    if not ok: print('FAIL', rows[-1])
    ua = ub
for r in rows[::max(1,len(rows)//12)]: print('u in [%.3f,%.3f] c=%.4f A1=%.3g A2=%.3g A3=%.3g (errors)/(main)<=%.4f ok=%s' % r)
print('intervals', len(rows), 'all ok:', all(r[7] for r in rows), 'worst ratio %.4f on [%.3f,%.3f]' % (worst[6], worst[0], worst[1]))
