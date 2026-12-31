import MixedBeads

/-!
The literal products for the five families. The four lists on the left
are the rank partition x and the strict positive lists u,a,b for the
three Euler factors in that order. The integer j is the chosen power
in 1+z+...+z^(k-1). The right-hand terms carry a minus sign in the match.
-/
namespace OPAC.Mixed.Series
open Beads (Strict)
open Intervals (allowed pairIndex)
open Bridge (U T)

instance (F : Family) (i n : Int) : DecidablePred (good F i n) := fun x => by
  cases x <;> simp only [good,allowed,copies] <;> infer_instance

def listing (r : Nat) : List Bead :=
  (shapes r).flatMap fun x => (shapes r).flatMap fun u => (shapes r).flatMap fun a =>
   (shapes r).flatMap fun b => Network.bits.flatMap fun z => Network.bits.map (Bead.p x u a b z)

def latticeOnly : Term → Bead
| .f .. => .h (.mix 0 false)
| .h l => .h l

theorem smallBead {F : Family} (ok : OK F) (i n : Int) : Small (good F i n) := by
  let r := n.natAbs
  obtain ⟨l,h⟩ := finiteSlice ok i n
  refine ⟨listing r ++ l.map latticeOnly,?_⟩
  have e : n ≤ (r:Int) := by unfold r;omega
  intro z g
  cases z with
  | h v =>
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨.h v,h _ g,rfl⟩))
  | p x u a b z c =>
    obtain ⟨_,vx,su,sa,sb,_,v⟩ := g
    have w : x.sum ≤ r ∧ u.sum ≤ r ∧ a.sum ≤ r ∧ b.sum ≤ r := by
      cases p : F.common
      · have hk : F.k=1 ∨ F.k=2 := by unfold OK at ok;grind
        rcases hk with t|t <;> simp [scale,base,d,p,t] at v <;> omega
      · simp [scale,base,p] at v;omega
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨x,shapesSpec vx w.1,
      List.mem_flatMap.mpr ⟨u,shapesSpec (strictIsPart su) w.2.1,
      List.mem_flatMap.mpr ⟨a,shapesSpec (strictIsPart sa) w.2.2.1,
      List.mem_flatMap.mpr ⟨b,shapesSpec (strictIsPart sb) w.2.2.2,
      List.mem_flatMap.mpr ⟨z,Network.everyBit _,List.mem_map.mpr ⟨c,Network.everyBit _,rfl⟩⟩⟩⟩⟩⟩))

def reflect (F : Family) (i : Int) : Bead → Bead
| .p x u a b z c => if mark F i x = U a b then .p x u a b z c else .p x u a b (!z) c
| .h l => .h l

theorem reflectSpec (F : Family) (i n : Int) (x : Bead) (g : good F i n x) :
    good F i n (reflect F i x) ∧ reflect F i (reflect F i x)=x ∧
    (reflect F i x ≠ x → ink F i (reflect F i x)%2≠ink F i x%2) := by
  cases x with
  | h => exact ⟨g,rfl,fun h => False.elim (h rfl)⟩
  | p x u a b z c =>
    by_cases e : mark F i x = U a b
    · simp only [reflect,ite_eq_left e,g,ne_eq,not_true_eq_false,false_implies,and_self]
    obtain ⟨cp,vx,su,sa,sb,q,h⟩ := g
    obtain ⟨w,_,_,v,_⟩ := Intervals.zeroToggle (U a b) (mark F i x)
    specialize w e
    simp only [reflect,ite_eq_right e,Bool.not_not]
    refine ⟨⟨cp,vx,su,sa,sb,?_,h⟩,trivial,?_⟩
    · cases z <;> simp [T] at q ⊢
      · exact w.mp q
      · exact w.mpr q
    · intro _
      cases z <;> simp [ink,T] at q ⊢
      · have := v q (w.mp q);omega
      · have := v (w.mpr q) q;omega

def exposed (F : Family) (i n : Int) (x : Bead) := good F i n x ∧ reflect F i x=x

def onExposed {F : Family} (ok : OK F) (i n : Int) : Match (exposed F i n) (ink F i) := by
  obtain ⟨f,h⟩ := onBeads ok i n
  exact matchSplice _ _ f _ (smallBead ok i n) h (reflectSpec F i n)

inductive ProductTerm where
| p (x u a b : Shape) (j : Int) (c : Bool)
| h (l : Label)
deriving DecidableEq

def productSlice (F : Family) (i n : Int) : ProductTerm → Prop
| .p x u a b j c =>
  copies F c ∧ IsPart x ∧ Strict u ∧ Strict a ∧ Strict b ∧
  0 ≤ j ∧ j < F.k ∧ rank x+F.k*U a b+j=i ∧
  2*base F*x.sum + 2*scale F*((u.sum:Int)+a.sum+b.sum)=n
| .h l => slice F i n (.h l)

def productSign (F : Family) (i : Int) : ProductTerm → Int
| .p _ u a b _ _ => (u.length:Int)+a.length+b.length
| .h l => color F i (.h l)

def insert : ProductTerm → Bead
| .p x u a b _ c => .p x u a b (decide (0≤U a b)) c
| .h l => .h l

def erase (F : Family) (i : Int) : Bead → ProductTerm
| .p x u a b _ c => .p x u a b (i-rank x-F.k*U a b) c
| .h l => .h l

theorem productGo {F : Family} (ok : OK F) (i n : Int) (v : ProductTerm)
    (g : productSlice F i n v) :
    exposed F i n (insert v) ∧ erase F i (insert v)=v ∧
    ink F i (insert v)%2=productSign F i v%2 := by
  cases v with
  | h => exact ⟨⟨g,rfl⟩,rfl,rfl⟩
  | p x u a b j c =>
    obtain ⟨cp,vx,su,sa,sb,l,r,y,h⟩ := g
    have e : mark F i x = U a b := by
      have hk : F.k=1 ∨ F.k=2 ∨ F.k=3 := by unfold OK at ok;grind
      rcases hk with t|t|t <;> unfold mark <;> rw [t] at r y ⊢ <;> omega
    obtain ⟨w,pc,_⟩ := Bridge.pinSpec sa sb
    simp only [Bridge.good,Bridge.pin,Bridge.col] at w pc
    refine ⟨⟨⟨cp,vx,su,sa,sb,?_,h⟩,?_⟩,?_,?_⟩
    · rw [e];exact w.2.2
    · simp [insert,reflect,e]
    · simp [insert,erase];omega
    · simp only [ink,insert,productSign];unfold U at *;omega

theorem productBack {F : Family} (ok : OK F) (i n : Int) (v : Bead)
    (g : exposed F i n v) : productSlice F i n (erase F i v) ∧ insert (erase F i v)=v := by
  cases v with
  | h => exact ⟨g.1,rfl⟩
  | p x u a b z c =>
    obtain ⟨⟨cp,vx,su,sa,sb,l,h⟩,p⟩ := g
    have e : mark F i x = U a b := by
      by_cases q : mark F i x = U a b
      · exact q
      · cases z <;> simp [reflect,q] at p
    rw [e] at l
    have y : z=decide (0≤U a b) := by
      unfold T allowed at l
      cases z <;> simp at l ⊢ <;> omega
    refine ⟨⟨cp,vx,su,sa,sb,?_,?_,by omega,h⟩,by simp [insert,erase,y]⟩
    all_goals
      have hk : F.k=1 ∨ F.k=2 ∨ F.k=3 := by unfold OK at ok;grind
      rcases hk with t|t|t <;> unfold mark at e <;> simp only [t] at * <;> omega

theorem finiteProduct {F : Family} (ok : OK F) (i n : Int) : Small (productSlice F i n) := by
  obtain ⟨l,h⟩ := smallBead ok i n
  exact ⟨l.map (erase F i),fun z g => List.mem_map.mpr ⟨insert z,
    h _ (productGo ok i n z g).1.1,(productGo ok i n z g).2.1⟩⟩

def product {F : Family} (ok : OK F) (i N : Int) :
    Match (productSlice F i (2*N)) (productSign F i) :=
  transport _ _ _ _ insert (erase F i) (productGo ok i (2*N)) (productBack ok i (2*N))
    (onExposed ok i (2*N))

def commonProduct (k i N : Int) (h : k=1 ∨ k=2 ∨ k=3) :
    Match (productSlice ⟨k,true⟩ i (2*N)) (productSign ⟨k,true⟩ i) :=
  product (by simp [OK];exact h) i N

def productOne (i N : Int) :
    Match (productSlice ⟨1,false⟩ i (2*N)) (productSign ⟨1,false⟩ i) :=
  product (Or.inl rfl) i N
def productTwo (i N : Int) :
    Match (productSlice ⟨2,false⟩ i (2*N)) (productSign ⟨2,false⟩ i) :=
  product (Or.inr (Or.inl rfl)) i N

#print axioms finiteProduct
#print axioms product
#print axioms commonProduct
#print axioms productOne
#print axioms productTwo
end OPAC.Mixed.Series
