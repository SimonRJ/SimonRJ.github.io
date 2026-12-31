import Orbit
namespace OPAC.Port
set_option maxHeartbeats 1400000
abbrev Joint := G × Option HP
def joint (s : Bool) (N v : Int) (x : Joint) :=
  geo N x.1 ∧ (s=true ∨ x.1.1=true) ∧ x.2∈pool s x.1.1 ∧ testH s x.1.2.1 x.1.2.2 v x.2=true
def dye (s : Bool) (v : Int) (x : Joint) := sign x.1 + tone s x.1.1 v x.2
def order (x : Joint) : G := (x.1.1,min x.1.2.1 x.1.2.2,max x.1.2.1 x.1.2.2)
def orient (x : Joint) : Two := (decide (x.1.2.2<x.1.2.1),x.2)
def place (q : Bool) (a b : Int) (x : Two) : Joint :=
  if x.1 then ((q,b,a),x.2) else ((q,a,b),x.2)

theorem symmetric (N a b : Int) (q : Bool) (g : geo N (q,a,b)) :
    geo N (q,b,a) ∧ sign (q,b,a)=sign (q,a,b) := by
  cases q <;> simp [geo,Cell.rawP,sign,Cell.rawC,Tiles.parity,Tiles.definite,Tiles.cone,
    Lattice.D,Lattice.Q] at * <;> grind

theorem sorted (s : Bool) (N v : Int) (q : Bool) (a b : Int) (x : Joint)
    (u : joint s N v x ∧ order x=(q,a,b)) :
    a≤b ∧ geo N (q,a,b) ∧ (s=true ∨ q=true) ∧
    (orient x∈twins s q ∧ ht s (decide (a=b)) a b v (orient x)=true) ∧
    place q a b (orient x)=x ∧ sign (q,a,b)+tone s q v (orient x).2=dye s v x := by
  rcases x with ⟨⟨w,i,j⟩,y⟩
  obtain ⟨⟨g,k,l,t⟩,e⟩ := u
  simp only [order,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  have z := symmetric N i j w g
  by_cases h : j<i
  · have ne : j≠i := by omega
    simp [orient,place,dye,h,ne,Int.min_eq_right (Int.le_of_lt h),Int.max_eq_left (Int.le_of_lt h),
      twinsMem,ht] 
    exact ⟨Int.le_of_lt h,z.1,k,⟨l,t⟩,z.2⟩
  · have le : i≤j := by omega
    simp [orient,place,dye,h,Int.min_eq_left le,Int.max_eq_right le,twinsMem,ht] at *
    grind

instance (N : Int) (g : G) : Decidable (geo N g) := by
  rcases g with ⟨q,i,j⟩;cases q <;> simp [geo,Cell.rawP] <;> infer_instance
local instance : DecidableEq Two := instDecidableEqOfLawfulBEq
def jointMatch (s : Bool) (n v : Int) (h : good s n) :
    Match (joint s (2*(n+inc s)) (v%p s)) (dye s (v%p s)) := by
  apply combine _ _ order
  rintro ⟨q,a,b⟩
  by_cases w : a≤b ∧ geo (2*(n+inc s)) (q,a,b) ∧ (s=true ∨ q=true)
  · have l := w.1
    have g := w.2.1
    have k := w.2.2
    have c := ports (twinsND s q) (universalH s q a b n v h g k)
    apply transport _ (fun z => z∈twins s q ∧ ht s (decide (a=b)) a b (v%p s) z=true) _ (fun z => sign (q,a,b)+tone s q (v%p s) z.2) orient (place q a b)
    · intro y t
      obtain ⟨_,_,_,p,r,e⟩ := sorted _ _ _ _ _ _ _ t
      exact ⟨p,r,by rw [e]⟩
    · rintro ⟨e,y⟩ ⟨m,t⟩
      rw [twinsMem] at m
      cases e
      · simp [joint,order,place,orient,ht,Int.min_eq_left l,Int.max_eq_right l,show ¬ b<a by omega] at *
        grind
      · simp [ht] at t
        have lt : a<b := by omega
        have d := (symmetric _ _ _ _ g).1
        simp [joint,order,place,orient,lt,Int.min_eq_right l,Int.max_eq_left l]
        grind
    · exact congrMatch (fun _ => Iff.rfl) (by intros;omega) c
  · apply vacuous;intro x u;obtain ⟨l,g,k,_⟩ := sorted _ _ _ _ _ _ _ u;exact w ⟨l,g,k⟩
end OPAC.Port
