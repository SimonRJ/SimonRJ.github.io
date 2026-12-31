import CoreTwin
import DissectLocal
namespace OPAC.Core.Charges.Odd
open List

def extra (d w : Int) (s : Shape) : Int × Shape :=
  if d=0 then
    match s with
    | x::_::l => (w,(x+1)::(x+1)::put 3 l)
    | _ => (ascend w,List.replicate (fuel w s.length) 2)
  else (w,grow d s)

theorem extra_spec {d w : Int} {s : Shape} (v : IsPart s) (h : missing d w s) :
    let y := extra d w s
    IsPart y.2 ∧ missing d y.1 y.2 ∧ y.1%2=w%2 ∧
    residualW y.1+2*y.2.sum=residualW w+2*s.sum+10 := by
  by_cases p : d=0
  · subst d
    rcases short v h with e|e|⟨x,l,u,e⟩
    · subst s
      obtain ⟨a,b,c⟩ := ascend_spec (k:=0) (by decide) h
      refine ⟨twos _,a,b,?_⟩
      simp only [extra,ite_true,List.length_nil,List.sum_replicate_nat,List.sum_nil]
      omega
    · subst s
      obtain ⟨a,b,c⟩ := ascend_spec (k:=1) (by decide) h
      refine ⟨twos _,a,b,?_⟩
      simp only [extra,ite_true,List.length_cons,List.length_nil,Nat.zero_add,List.sum_replicate_nat,List.sum_cons,List.sum_nil]
      omega
    · subst s
      have n : 1∉x::x::l := absent v (by decide) h
      simp at n
      have f := v.2.2.2.2
      have g : Valid (x+1) (put 3 l) := put_valid (by decide) (mono f (by omega)) (by omega)
      refine ⟨⟨by omega,Nat.le_refl _,by omega,Nat.le_refl _,g⟩,
        repeated (by omega) (by simp [put_mem,n]) w,rfl,?_⟩
      simp only [extra,ite_true,List.sum_cons,put_sum]
      omega
  · obtain ⟨a,b,c⟩ := grow_spec v (by have := nonneg v h;omega) h
    unfold extra;rw [ite_eq_right p]
    exact ⟨a,b,rfl,by dsimp only;omega⟩

theorem extra_small {w z : Int} {s t : Shape} (v : IsPart s) (u : IsPart t)
    (h : missing 0 w s) (j : missing 0 z t) (f : s.length≤1) (g : t.length≤1)
    (e : extra 0 w s=extra 0 z t) : w=z ∧ s=t := by
  have p : ∀ (a : Int) (b : Shape), b.length≤1 →
      extra 0 a b=(ascend a,List.replicate (fuel a b.length) 2) := by
    intro a b l
    match b with
    | [] => rfl
    | [_] => rfl
    | _::_::_ => simp at l
  have a := (extra_spec v h).2.2.2
  have b := (extra_spec u j).2.2.2
  rw [e] at a
  rw [p w s f,p z t g,Prod.mk.injEq] at e
  have l := congrArg List.length e.2
  rw [List.length_replicate,List.length_replicate] at l
  have m := ascend_inj e.1 l
  subst z
  have r : s.sum=t.sum := by omega
  rcases short v h with e|e|⟨x,y,i,e⟩ <;> rcases short u j with d|d|⟨q,z,k,d⟩ <;>
    subst s <;> subst t <;> simp at f g r ⊢

theorem extra_mixed {w z : Int} {s l : Shape} {x : Nat}
    (h : 2≤x) (f : s.length≤1) : extra 0 w s≠extra 0 z (x::x::l) := by
  intro e
  have u : x+1∈(extra 0 w s).2 := by rw [e];simp [extra]
  match s with
  | [] | [_] => simp [extra] at u;omega
  | _::_::_ => simp at f

theorem extra_inj {d w z : Int} {s t : Shape} (v : IsPart s) (u : IsPart t)
    (h : missing d w s) (j : missing d z t) (e : extra d w s=extra d z t) : w=z ∧ s=t := by
  by_cases p : d=0
  · subst d
    have shortOr {a : Int} {b : Shape} (r : IsPart b) (n : missing 0 a b) :
        b.length≤1 ∨ ∃ x l, 2≤x ∧ b=x::x::l := by
      rcases short r n with f|f|f
      · simp [f]
      · simp [f]
      · exact Or.inr f
    rcases shortOr v h with a|⟨x,l,r,f⟩ <;> rcases shortOr u j with b|⟨y,k,g,m⟩
    · exact extra_small v u h j a b e
    · subst t;exact False.elim (extra_mixed g a e)
    · subst s;exact False.elim (extra_mixed r b e.symm)
    · subst s;subst t
      simp [extra] at e
      exact ⟨e.1,by rw [e.2.1,put_inj e.2.2]⟩
  · unfold extra at e;rw [ite_eq_right p,ite_eq_right p,Prod.mk.injEq] at e
    exact ⟨e.1,grow_inj _ e.2⟩

#print axioms extra_spec
#print axioms extra_inj
end OPAC.Core.Charges.Odd
