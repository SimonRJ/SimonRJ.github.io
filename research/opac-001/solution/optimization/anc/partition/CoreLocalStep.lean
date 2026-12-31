import CoreLocalSplit
namespace OPAC.Core.Charges.Comp.LP
open Odd

theorem routeW (d w : Int) (s : Shape) (g : IsPart s) (h : ¬ (d= -1 ∧ s=[])) :
    (route d w s).2.1=w := by
  by_cases e : s=[]
  · subst s
    rw [route]
    split
    · rfl
    split
    · rfl
    have hh : d≠ -1 := fun p => h ⟨p,rfl⟩
    simp only [List.not_mem_nil,ite_false,sink,ite_eq_right (show (-d).toNat≠1 by omega)]
  · exact (route_spec d w g).2.2.2.2 e

theorem move_valid {p a : Bool} {j t : Int} {x : Obj} (h : ValidObj (!p) a j (t-1) x)
    (e : a=true → ¬deficit x) : ValidObj p a j t (Odd.step (!a) x.1 x.2) := by
  rcases h with ⟨v,b,f⟩
  obtain ⟨q,_,_,c,_⟩ := route_spec (D x.1) (W (!a) x.1) v
  obtain ⟨u,d,w,k,r⟩ := Odd.coords (!a) x.1 v
  refine ⟨q,?_,?_⟩
  · have l : a=true → W (!a) (Odd.step (!a) x.1 x.2).1=W (!a) x.1 :=
      fun g => w.trans (routeW _ _ _ v (e g))
    cases a <;> cases p <;>
      simp [LP.bg,pol,M,K,W,rest,pick] at b u k r l ⊢ <;> omega
  · unfold wt at *
    rw [energy (!a) x.1] at f
    rw [energy (!a),u,d,w,k,r]
    have z : residualW (1-M x.1)=residualW (M x.1) := by unfold residualW;grind
    rw [z]
    simp only [Odd.step] at *
    omega

theorem no_step (x : Obj) (v : IsPart x.2) (y : Obj)
    (g : Odd.missing (D y.1) (W true y.1) y.2) : Odd.step true x.1 x.2≠y := by
  rintro rfl
  obtain ⟨_,d,w,_⟩ := Odd.coords true x.1 v
  apply g (D x.1) (W true x.1) x.2 v
  exact Prod.ext d.symm (Prod.ext w.symm rfl)
#print axioms move_valid
end OPAC.Core.Charges.Comp.LP
