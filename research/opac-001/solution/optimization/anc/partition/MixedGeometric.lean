import MixedDurfeeSeries
import MixedEuler

/-! Geometric denominators as exact scalar series. -/
namespace OPAC.Durfee
open Dissect
noncomputable section
open Classical
set_option maxHeartbeats 1500000

def geom (a : Int) := gen (fun j : Int => 0≤j) (fun j => a*j) (fun _ => 1)

theorem geomProper (a : Int) (h : 0<a) :
    properS (fun j : Int => 0≤j) (fun j => a*j) := by
  refine ⟨fun j g => Int.mul_nonneg (by omega) g,?_⟩
  intro N
  refine ⟨box N.natAbs,?_⟩
  rintro j ⟨l,r⟩
  have x := Int.mul_nonneg (show 0≤a-1 by omega) l
  have : j≤N := by grind
  exact boxSpec (by omega) (by omega)

theorem geomAt (a : Int) (h : 0<a) (j : Int) (u : 0≤j) : geom a (a*j)=1 := by
  rw [geom,evalGen _ _ _ _ [j] (by simp) (by simp [u])]
  · simp [total,atN]
  · intro x _ e
    have t : x=j := Int.eq_of_mul_eq_mul_left (by omega) e
    simp [t]

theorem geomInverse (a : Int) (h : 0<a) : mulAtom a (geom a)=unitS := by
  funext N
  rw [mulAtom]
  by_cases e : N=0
  · subst N
    have g : geom a 0=1 := by simpa using geomAt a h 0 (by omega)
    have q : geom a (0-a)=0 := by
      by_cases x : geom a (0-a)=0
      · exact x
      obtain ⟨y,v,w⟩ := genSupport _ _ _ _ x
      have := Int.mul_nonneg (Int.le_of_lt h) v
      omega
    rw [g,q];rfl
  rw [unitS,ite_eq_right e]
  by_cases z : ∃ j : Int, 0≤j ∧ a*j=N
  · obtain ⟨j,l,rfl⟩ := z
    have p : 0<j := by
      by_cases t : j=0
      · simp [t] at e
      omega
    rw [geomAt a h j l,show a*j-a=a*(j-1) by grind,geomAt a h _ (by omega)]
    rfl
  · have v : geom a N=0 := by
      apply Classical.byContradiction
      intro w
      exact z (genSupport _ _ _ _ w)
    have u : geom a (N-a)=0 := by
      apply Classical.byContradiction
      intro w
      obtain ⟨j,l,t⟩ := genSupport _ _ _ _ w
      exact z ⟨j+1,by omega,by grind⟩
    rw [v,u];rfl

def factors (a b : Int) : Nat → Series
| 0 => unitS
| d+1 => conv (geom a) (factors (a+b) b d)

def price (a b : Int) (u : Shape) := b*(mass u:Int)+(a-b)*u.sum
def span (d : Nat) (u : Shape) := u.length=d

theorem priceCons (a b : Int) (x : Nat) (u : Shape) :
    price a b (x::u)=a*x+price (a+b) b u := by
  simp only [price,mass,List.sum_cons,Int.natCast_add];grind

theorem priceBound (a b : Int) (ha : 0<a) (hb : 0<b) (u : Shape) : (mass u:Int)≤price a b u := by
  have y : u.sum ≤ mass u := by
    cases u with
    | nil => exact Nat.le_refl _
    | cons => rw [mass];omega
  have t := Int.mul_nonneg (show 0≤b-1 by omega) (show 0≤(mass u:Int)-u.sum by omega)
  have s := Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤(u.sum:Int) by omega)
  unfold price;grind

theorem priceProper (a b : Int) (ha : 0<a) (hb : 0<b) (d : Nat) :
    properS (span d) (price a b) := by
  refine ⟨fun u _ => Int.le_trans (by omega) (priceBound a b ha hb u),?_⟩
  intro N
  refine ⟨(shapes N.toNat).map (vector d),?_⟩
  rintro u ⟨l,g⟩
  have := priceBound a b ha hb u
  obtain ⟨t,_,q⟩ := partsStats u
  change u.length=d at l
  exact List.mem_map.mpr ⟨partsOf u,shapesSpec (cap t).1 (by omega),by rw [←l,vectorParts]⟩

theorem vectorProduct (a b : Int) (ha : 0<a) (hb : 0<b) (d : Nat) :
    factors a b d=gen (span d) (price a b) (fun _ => 1) := by
  induction d generalizing a with
  | zero =>
    funext N
    rw [factors,evalGen _ _ _ _ [[]] (by simp) (by simp [span])]
    · simp [unitS,total,atN,price,mass,eq_comm]
    · intro x v _;exact List.mem_singleton.mpr (List.length_eq_zero_iff.mp v)
  | succ d ih =>
    rw [factors,ih _ (by omega),geom,genConv _ _ _ _ _ _ (geomProper a ha)
      (priceProper (a+b) b (by omega) hb d)]
    symm
    let f (z : Shape) := ((width z:Int),z.tail)
    let g (z : Int × Shape) := z.1.toNat :: z.2
    apply transferGen _ _ _ _ _ _ f g (priceProper a b ha hb (d+1))
    · intro x v
      cases x with
      | nil => simp [span] at v
      | cons m u =>
        simp [span] at v
        simp [f,g,span,width,v]
    · rintro ⟨j,u⟩ ⟨p,l⟩
      change 0≤j at p
      change u.length=d at l
      simp [f,g,span,width,l,priceCons,Int.toNat_of_nonneg p]

#print axioms geomInverse
#print axioms vectorProduct
end
end OPAC.Durfee
