import MixedFamily
import Bridge

/-!
Insert a strict partition u and an ordinary partition y in the
partition terms only. Their extra generating functions cancel by
moving a copy of the largest available part, giving an enlarged match.
-/
namespace OPAC.Mixed.Series
open Beads (Strict)

instance decStrict (x : Shape) : Decidable (Strict x) := by
  cases x with
  | nil => simp only [Strict];infer_instance
  | cons a xs =>
    have := decStrict xs
    simp only [Strict];infer_instance
termination_by structural x

theorem strictIsPart {x : Shape} (s : Strict x) : IsPart x := by
  induction x with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨v,g⟩ := s
    exact ⟨by omega,Nat.le_refl _,mono (ih g) (Nat.le_of_lt v)⟩

def toggle (u y : Shape) : Shape × Shape :=
  if OPAC.width y ≤ OPAC.width u then (u.tail,OPAC.width u::y) else (OPAC.width y::u,y.tail)

def Pairing (u y : Shape) : Prop :=
  Strict (toggle u y).1 ∧ IsPart (toggle u y).2 ∧
  toggle (toggle u y).1 (toggle u y).2 = (u,y) ∧
  (toggle u y).1.sum + (toggle u y).2.sum = u.sum+y.sum ∧
  (toggle u y).1.length%2 ≠ u.length%2 ∧
  ¬ ((toggle u y).1=[] ∧ (toggle u y).2=[])

theorem toggleGood (u y : Shape) (s : Strict u) (v : IsPart y) (e : ¬ (u=[] ∧ y=[])) :
    Pairing u y := by
  unfold Pairing
  by_cases q : OPAC.width y ≤ OPAC.width u
  · cases u with
    | nil =>
      cases y with
      | nil => exact False.elim (e ⟨rfl,rfl⟩)
      | cons a ys =>
        have h : 0<a := v.1
        simp [OPAC.width] at q;omega
    | cons a us =>
      obtain ⟨lt,t⟩ := s
      have h : IsPart (a::y) := ⟨by omega,Nat.le_refl _,mono v q⟩
      have f : toggle (a::us) y = (us,a::y) := ite_eq_left q
      have g : toggle us (a::y) = (a::us,y) := ite_eq_right (Nat.not_le.mpr lt)
      simp only [f,g,t,h,List.length_cons,List.sum_cons,List.cons_ne_nil,not_false_eq_true,
        and_false,and_true,true_and]
      omega
  · cases y with
    | nil => exact False.elim (q (Nat.zero_le _))
    | cons a ys =>
      have lt : OPAC.width u < a := Nat.lt_of_not_le q
      obtain ⟨w,b⟩ := cap v.2.2
      have f : toggle u (a::ys) = (a::u,ys) := ite_eq_right q
      have g : toggle (a::u) ys = (u,a::ys) := ite_eq_left b
      have t : Strict (a::u) := ⟨lt,s⟩
      simp only [f,g,t,w,List.length_cons,List.sum_cons,List.cons_ne_nil,not_false_eq_true,
        false_and,and_true,true_and]
      omega

abbrev Extra := Term × Shape × Shape
def partitionTerm : Term → Prop
| .f .. => True
| .h .. => False

def augmented (F : Family) (i n : Int) (z : Extra) :=
  Strict z.2.1 ∧ IsPart z.2.2 ∧
  (z.2=([],[]) ∨ partitionTerm z.1) ∧
  slice F i (n-2*scale F*((z.2.1.sum:Int)+z.2.2.sum)) z.1

def tint (F : Family) (i : Int) (z : Extra) := color F i z.1 + (z.2.1.length:Int)

def enlarge {F : Family} (ok : OK F) (i n : Int) : Match (augmented F i n) (tint F i) := by
  obtain ⟨f,h⟩ := coefficient ok i n
  let move (z : Extra) : Extra := if z.2=([],[]) then (f z.1,[],[]) else
    (z.1,toggle z.2.1 z.2.2)
  refine ⟨move,?_⟩
  rintro ⟨x,u,y⟩ ⟨s,v,q,a⟩
  by_cases e : (u,y) = (([] : Shape),([] : Shape))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp at a
    obtain ⟨b,r,g⟩ := h x a
    simp [move,tint,augmented,r,b,g,Strict,IsPart,Valid]
  · have ne : ¬ (u=[] ∧ y=[]) := fun p => e (Prod.ext p.1 p.2)
    obtain ⟨t,w,r,b,g,xs⟩ := toggleGood u y s v ne
    have eq : move (x,u,y) = (x,toggle u y) := ite_eq_right e
    have en : toggle u y ≠ ([],[]) := fun p => xs (Prod.mk.inj p)
    rw [eq]
    refine ⟨⟨t,w,Or.inr (q.resolve_left e),?_⟩,?_,?_⟩
    · have hb : ((toggle u y).1.sum:Int)+(toggle u y).2.sum = (u.sum:Int)+y.sum := by omega
      simp only [hb];exact a
    · simp only [move,ite_eq_right en,r]
    · simp only [tint];omega

#print axioms enlarge
end OPAC.Mixed.Series
