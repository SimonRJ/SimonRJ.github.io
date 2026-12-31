import DissectSmooth
/-!
Sector certificates for the alternating smooth polynomial. In the
sector with j active terms we use nonnegative coordinates u,v. Each
residual is (n-1000)A(u,v)+B(u,v) with nonnegative coefficients.
-/
namespace OPAC.Durfee.PF
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def sector2a (u v : Int) :=
    ((((((38*u +
    (445*v))*u +
    ((2223*v)*v + 271422))*u +
    (((5928*v)*v + 1691370)*v))*u +
    ((((8891*v)*v + 3994110)*v)*v + 2754256))*u +
    (((((7113*v)*v + 4245480)*v)*v + 11017024)*v))*u +
    ((((((2283*v)*v + 1644701)*v)*v + 5548406)*v)*v + 41935371))

theorem sector2aNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector2a u v := by
  unfold sector2a
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

def sector2b (u v : Int) :=
    (((((((428*u +
    (6052*v + 956))*u +
    ((36555*v + 472)*v + 1027116))*u +
    (((122595*v + 360)*v + 11502594)*v + 750))*u +
    ((((246674*v + 960)*v + 49736070)*v)*v + 437468932))*u +
    (((((297789*v + 440)*v + 105123510)*v)*v + 2627567848)*v + 202))*u +
    ((((((199887*v + 552)*v + 109570958)*v)*v + 5271581444)*v + 808)*v + 12908743158))*u +
    (((((((56511*v + 888)*v + 41655657)*v + 680)*v + 2606281662)*v + 536)*v + 8069878167)*v + 126))

theorem sector2bNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector2b u v := by
  unfold sector2b
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

theorem cert2 (u v : Int) :
    smoothRaw 1 (u+2*v) - smoothRaw 2 (v) -
       (43893964800 + 15000000*(2*u+3*v)^4) =
       (2*u+3*v-1000)*sector2a u v + sector2b u v := by
  simp only [smoothRaw,sector2a,sector2b]
  grind

theorem sector2 (n m u v : Int) (en : n=2*u+3*v) (em : m=u+v)
    (h : 1000<n) (hu : 0≤u) (hv : 0≤v) :
    43893964800 + 15000000*n^4 ≤ smoothRaw 1 (n-1*m) - smoothRaw 2 (n-2*m) := by
  have nn := Int.add_nonneg (Int.mul_nonneg (show 0≤2*u+3*v-1000 by omega)
    (sector2aNN u v hu hv)) (sector2bNN u v hu hv)
  rw [←cert2] at nn
  rw [en,show 2*u+3*v-1*m=u+2*v by omega,show 2*u+3*v-2*m=v by omega]
  omega

def sector3a (u v : Int) :=
    ((((((2283*u +
    (20273*v))*u +
    ((74693*v)*v + 1644701))*u +
    (((145838*v)*v + 8912123)*v))*u +
    ((((158745*v)*v + 17994038)*v)*v + 5548406))*u +
    (((((90990*v)*v + 15969721)*v)*v + 11176599)*v))*u +
    ((((((21407*v)*v + 5274040)*v)*v + 5538368)*v)*v + 35992988))

theorem sector3aNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector3a u v := by
  unfold sector3a
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

def sector3b (u v : Int) :=
    (((((((56511*u +
    (591297*v + 888))*u +
    ((2646253*v + 104)*v + 41655657))*u +
    (((6561634*v + 200)*v + 306985627)*v + 680))*u +
    ((((9726013*v + 560)*v + 894782194)*v + 440)*v + 2606281662))*u +
    (((((8605554*v + 120)*v + 1283754685)*v + 320)*v + 10366108531)*v + 536))*u +
    ((((((4199547*v + 864)*v + 900049796)*v + 760)*v + 12808748412)*v + 336)*v + 8087705316))*u +
    (((((((870136*v + 734)*v + 246665180)*v + 295)*v + 5156651782)*v + 893)*v + 5343593698)*v + 119))

theorem sector3bNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector3b u v := by
  unfold sector3b
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

theorem cert3 (u v : Int) :
    smoothRaw 1 (2*u+3*v) - smoothRaw 2 (u+2*v) + smoothRaw 3 (v) -
       (43893964800 + 15000000*(3*u+4*v)^4) =
       (3*u+4*v-1000)*sector3a u v + sector3b u v := by
  simp only [smoothRaw,sector3a,sector3b]
  grind

theorem sector3 (n m u v : Int) (en : n=3*u+4*v) (em : m=u+v)
    (h : 1000<n) (hu : 0≤u) (hv : 0≤v) :
    43893964800 + 15000000*n^4 ≤ smoothRaw 1 (n-1*m) - smoothRaw 2 (n-2*m) + smoothRaw 3 (n-3*m) := by
  have nn := Int.add_nonneg (Int.mul_nonneg (show 0≤3*u+4*v-1000 by omega)
    (sector3aNN u v hu hv)) (sector3bNN u v hu hv)
  rw [←cert3] at nn
  rw [en,show 3*u+4*v-1*m=2*u+3*v by omega,show 3*u+4*v-2*m=u+2*v by omega,show 3*u+4*v-3*m=v by omega]
  omega

def sector4a (u v : Int) :=
    ((((((21407*u +
    (165887*v))*u +
    ((533230*v)*v + 5274040))*u +
    (((909559*v)*v + 26222598)*v))*u +
    ((((867919*v)*v + 48752670)*v)*v + 5538368))*u +
    (((((439158*v)*v + 40196656)*v)*v + 10976870)*v))*u +
    ((((((92043*v)*v + 12404691)*v)*v + 5337646)*v)*v + 38517481))

theorem sector4aNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector4a u v := by
  unfold sector4a
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

def sector4b (u v : Int) :=
    (((((((870136*u +
    (7982385*v + 734))*u +
    ((31302589*v + 944)*v + 246665180))*u +
    (((67995294*v + 520)*v + 1566602008)*v + 295))*u +
    ((((88325169*v + 280)*v + 3949963530)*v + 600)*v + 5156651782))*u +
    (((((68584477*v + 760)*v + 4939765226)*v + 840)*v + 18131162292)*v + 893))*u +
    ((((((29466246*v + 624)*v + 3064609156)*v + 160)*v + 21010980418)*v + 236)*v + 5333495726))*u +
    (((((((5401929*v + 504)*v + 754671585)*v + 840)*v + 8019493354)*v + 988)*v + 4759194815)*v + 703))

theorem sector4bNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector4b u v := by
  unfold sector4b
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

theorem cert4 (u v : Int) :
    smoothRaw 1 (3*u+4*v) - smoothRaw 2 (2*u+3*v) + smoothRaw 3 (u+2*v) - smoothRaw 4 (v) -
       (43893964800 + 15000000*(4*u+5*v)^4) =
       (4*u+5*v-1000)*sector4a u v + sector4b u v := by
  simp only [smoothRaw,sector4a,sector4b]
  grind

theorem sector4 (n m u v : Int) (en : n=4*u+5*v) (em : m=u+v)
    (h : 1000<n) (hu : 0≤u) (hv : 0≤v) :
    43893964800 + 15000000*n^4 ≤ smoothRaw 1 (n-1*m) - smoothRaw 2 (n-2*m) + smoothRaw 3 (n-3*m) - smoothRaw 4 (n-4*m) := by
  have nn := Int.add_nonneg (Int.mul_nonneg (show 0≤4*u+5*v-1000 by omega)
    (sector4aNN u v hu hv)) (sector4bNN u v hu hv)
  rw [←cert4] at nn
  rw [en,show 4*u+5*v-1*m=3*u+4*v by omega,show 4*u+5*v-2*m=2*u+3*v by omega,show 4*u+5*v-3*m=u+2*v by omega,show 4*u+5*v-4*m=v by omega]
  omega

def sector5a (u v : Int) :=
    ((((((38*v + 40)*u +
    ((1127*v)*v + 14065))*u +
    (((11391*v)*v + 311612)*v + 15438))*u +
    ((((52769*v)*v + 2590843)*v)*v))*u +
    (((((113098*v)*v + 9422105)*v)*v)*v + 942859))*u +
    ((((((92043*v)*v + 12404691)*v)*v + 5337646)*v)*v + 38861529))

theorem sector5aNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector5a u v := by
  unfold sector5a
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

def sector5b (u v : Int) :=
    (((((((802*v + 380)*u +
    ((23883*v)*v + 735))*u +
    (((282014*v + 560)*v + 882263)*v + 652))*u +
    ((((1671076*v + 600)*v + 28392697)*v + 770)*v + 480))*u +
    (((((5227537*v + 200)*v + 228044480)*v + 400)*v + 166875660)*v + 202481411))*u +
    ((((((8347267*v + 400)*v + 708748784)*v + 200)*v + 3045991754)*v + 296865445)*v + 391))*u +
    (((((((5401929*v + 504)*v + 754671585)*v + 840)*v + 8019493354)*v + 988)*v + 4757474575)*v + 578))

theorem sector5bNN (u v : Int) (hu : 0≤u) (hv : 0≤v) : 0≤sector5b u v := by
  unfold sector5b
  repeat' first | exact hu | exact hv | apply Int.add_nonneg | apply Int.mul_nonneg | decide

theorem cert5 (u v : Int) :
    smoothRaw 1 (u+4*v) - smoothRaw 2 (u+3*v) + smoothRaw 3 (u+2*v) - smoothRaw 4 (u+v) + smoothRaw 5 (u) -
       (43893964800 + 15000000*(u+5*v)^4) =
       (u+5*v-1000)*sector5a u v + sector5b u v := by
  simp only [smoothRaw,sector5a,sector5b]
  grind

theorem sector5 (n m u v : Int) (en : n=u+5*v) (em : m=v)
    (h : 1000<n) (hu : 0≤u) (hv : 0≤v) :
    43893964800 + 15000000*n^4 ≤ smoothRaw 1 (n-1*m) - smoothRaw 2 (n-2*m) + smoothRaw 3 (n-3*m) - smoothRaw 4 (n-4*m) + smoothRaw 5 (n-5*m) := by
  have nn := Int.add_nonneg (Int.mul_nonneg (show 0≤u+5*v-1000 by omega)
    (sector5aNN u v hu hv)) (sector5bNN u v hu hv)
  rw [←cert5] at nn
  rw [en,show u+5*v-1*m=u+4*v by omega,show u+5*v-2*m=u+3*v by omega,show u+5*v-3*m=u+2*v by omega,show u+5*v-4*m=u+v by omega,show u+5*v-5*m=u by omega]
  omega

theorem smoothPos (n m : Int) (h : 1000<n) (r : 3*m<n+3) (u : 0≤m) :
    43893964800 + 15000000*n^4 ≤ smooth 1 (n-m) - smooth 2 (n-2*m) +
      smooth 3 (n-3*m) - smooth 4 (n-4*m) + smooth 5 (n-5*m) := by
  unfold smooth
  rw [ite_eq_right (show ¬n-m<0 by omega),ite_eq_right (show ¬n-2*m<0 by omega)]
  by_cases e : n-3*m<0
  · rw [ite_eq_left e,ite_eq_left (show n-4*m<0 by omega),ite_eq_left (show n-5*m<0 by omega)]
    simpa only [Int.one_mul,Int.add_zero,Int.sub_zero] using
      sector2 n m (3*m-n) (n-2*m) (by omega) (by omega) h (by omega) (by omega)
  rw [ite_eq_right e]
  by_cases a : n-4*m<0
  · rw [ite_eq_left a,ite_eq_left (show n-5*m<0 by omega)]
    simpa only [Int.one_mul,Int.add_zero,Int.sub_zero] using
      sector3 n m (4*m-n) (n-3*m) (by omega) (by omega) h (by omega) (by omega)
  rw [ite_eq_right a]
  by_cases b : n-5*m<0
  · rw [ite_eq_left b]
    simpa only [Int.one_mul,Int.add_zero] using
      sector4 n m (5*m-n) (n-4*m) (by omega) (by omega) h (by omega) (by omega)
  rw [ite_eq_right b]
  simpa only [Int.one_mul] using sector5 n m (n-5*m) m (by omega) rfl h (by omega) u

#print axioms smoothPos
end OPAC.Durfee.PF
