# Numerical spot checks of the identities used (not part of the proof; consistency only)
import mpmath as mp
mp.mp.dps = 30
g = lambda z: 1/(1+mp.e**z)
b = mp.mpf('0.05'); t = mp.mpf('0.2'); Z = b*(1+1j*t)
for W in [mp.mpf('0.5'), mp.mpf('3.5'), mp.mpf('20.5')]:
    w = W*Z; a = 1.5*Z
    for j in [2,4]:
        direct = mp.nsum(lambda r: (-1)**(r+1)*r**j*mp.e**(-w*r-a*r*r), [1, mp.inf])
        gam = lambda s: mp.e**(-s*s/(4*a))/mp.sqrt(4*mp.pi*a)
        integ = mp.quad(lambda s: gam(s)*mp.diff(g, w-1j*s, j), [-mp.inf,-3,-1,0,1,3,mp.inf])
        print('W',W,'j',j, mp.nstr(direct,12), mp.nstr(integ,12))
    # H vs sum_l 2Z^{2l}/(2l)! S_{2l}
    Hd = mp.nsum(lambda r: (-1)**(r+1)*mp.e**(-w*r-a*r*r)*(2*mp.cosh(r*Z)-2), [1, mp.inf])
    q = mp.e**(-Z); m = W-0.5
    Hq = mp.nsum(lambda r: (-1)**(r+1)*q**(1.5*r*r+(m+0.5)*r)*(q**(-r/2)-q**(r/2))**2, [1, mp.inf])
    print('  H two ways', mp.nstr(Hd,12), mp.nstr(Hq,12), ' main Z^2 g\'\'(w)=', mp.nstr(Z**2*mp.diff(g,w,2),12))
