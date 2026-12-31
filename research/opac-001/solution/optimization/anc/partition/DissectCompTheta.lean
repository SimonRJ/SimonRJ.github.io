import CoreConvex
/-!
Removing the leading charge from the theta kernels. We use a fixed
representative for each of the three characters and reindex the
five residual coordinates by transpositions.
-/
namespace OPAC.Core.Charges.Comp
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def five : Five := ⟨-1,-1,1,1,1⟩
def three : Five := ⟨9,-10,0,0,2⟩
def one : Five := ⟨0,-1,1,0,1⟩

def deg (n : Nat) (a : Five) : Int := ((n:Int)+1)/5-a.Q
def actual (a : Five) (t : Int) := (5*(t+a.Q)-1).toNat
def coeff (a : Five) (j t : Int) : Int :=
  if t<0 then 0 else theta (actual a t) j a

theorem nn (t : Int) : 0≤2*t*t-t := by
  by_cases e : t≤0
  · have := Int.mul_nonneg (show 0≤ -t by omega) (show 0≤ -t by omega);grind
  · have := Int.mul_nonneg (show 0≤t-1 by omega) (show 0≤t by omega);grind

theorem ener (s : Five) : 0≤s.energy := by
  have a := nn s.a;have b := nn s.b;have c := nn s.c;have d := nn s.d;have e := nn s.e
  unfold Five.energy Five.sq Five.sum;grind

theorem empty {n : Nat} (h : n%5=4) (j : Int) (a : Five) (l : deg n a<0) :
    theta n j a=0 := by
  rw [theta_eq]
  have e : terms n j a=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t g
    obtain ⟨⟨_,_,w⟩,r,_⟩ := (terms_iff h _ _ _).mp g
    have z := ener t.1.2
    rw [r] at w;unfold deg at l;omega
  rw [e];rfl

theorem thetaNN (n : Nat) (j : Int) (x : Five) : 0≤theta n j x := by rw [theta_eq];omega
theorem coeffNN (a : Five) (j t : Int) : 0≤coeff a j t := by
  unfold coeff;split
  · omega
  exact thetaNN _ _ _

theorem actualEq (a : Five) (t : Int) (h : 0<t+a.Q) :
    (actual a t)%5=4 ∧ deg (actual a t) a=t := by unfold deg actual;omega

def change (a : Five) (p : Five → Five) (t : Term) : Term := ((a,p t.1.2),t.2)

theorem lemmaTransfer {n m : Nat} (h : n%5=4) (g : m%5=4) (j : Int)
    {x y : Five} (v : x.sum=1) (w : y.sum=1) (z : deg n x=deg m y)
    (p : Five → Five) (pp : ∀ s, p (p s)=s) (en : ∀ s, (p s).energy=s.energy)
    (bg : ∀ s, bgTheta y (p s)=bgTheta x s) :
    theta n j x=theta m j y := by
  have d : ((terms n j x).map (change y p)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (terms_nd h j x)
    intro a b ha hb ne eq
    have u := ((terms_iff h _ _ _).mp ha).2.1
    have t := ((terms_iff h _ _ _).mp hb).2.1
    have e := congrArg (change x p) eq
    simp only [change,pp,Prod.mk.injEq] at e
    exact ne (Prod.ext (Prod.ext (u.trans t.symm) e.1.2) e.2)
  have e : ((terms n j x).map (change y p)).Perm (terms m j y) := by
    apply (List.perm_ext_iff_of_nodup d (terms_nd g j y)).mpr
    intro a
    rw [List.mem_map,terms_iff g]
    unfold deg at z
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨⟨_,l,r⟩,s,t⟩ := (terms_iff h _ _ _).mp hb
      rw [s] at r t
      exact ⟨⟨w,l,by simp only [change,en];omega⟩,rfl,(bg _).trans t⟩
    · rintro ⟨⟨_,l,r⟩,s,t⟩
      rw [s] at r t
      refine ⟨change x p a,(terms_iff h _ _ _).mpr ⟨⟨v,l,?_⟩,rfl,?_⟩,?_⟩
      · simp only [change,en];omega
      · simp only [change,←bg,pp,t]
      · exact Prod.ext (Prod.ext s.symm (pp _)) rfl
  rw [theta_eq,theta_eq,←e.length_eq,List.length_map]

theorem transfer {n : Nat} (h : n%5=4) (j : Int)
    {x y : Five} (v : x.sum=1) (w : y.sum=1) (u : 0<y.Q)
    (p : Five → Five) (pp : ∀ s, p (p s)=s) (en : ∀ s, (p s).energy=s.energy)
    (bg : ∀ s, bgTheta y (p s)=bgTheta x s) :
    theta n j x=coeff y j (deg n x) := by
  unfold coeff
  split
  · rename_i e;exact empty h j x e
  obtain ⟨a,b⟩ := actualEq y (deg n x) (by omega)
  exact lemmaTransfer h a j v w b.symm p pp en bg

def sig (x : Five) : Five :=
  let c := x.charge
  ⟨sign c.a,-sign c.b,sign c.c,-sign c.d,sign c.e⟩
def mix (x s : Five) :=
  (1-x.sum)/4 + (x.a*s.a+x.b*s.b+x.c*s.c+x.d*s.d+x.e*s.e)
theorem bgEq (x s : Five) : bgTheta x s=mix (sig x) s := by
  simp only [bgTheta,beta,linear,sig,mix,Five.sum,Int.neg_mul,Int.sub_eq_add_neg]

def tau5 := coeff five
def tau3 := coeff three
def tau1 := coeff one
def A (j t : Int) := tau5 j t-tau3 j (t-1)
def Ap (j t : Int) := tau3 j t-tau5 j (t-1)
def B (j t : Int) := tau3 j t-tau1 j (t-1)
def C (j t : Int) := tau1 j t-tau3 j (t-1)
def E (j t : Int) := tau3 j t-tau3 j (t-2)

theorem degT {n : Nat} (x : Five) (v : x.sum=1) : deg n x.T=deg n x-x.e := by
  rw [deg,deg,(x.pair v).2.2.1];omega

#print axioms transfer
