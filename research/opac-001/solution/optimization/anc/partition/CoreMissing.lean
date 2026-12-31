import CoreOdd
namespace OPAC.Core.Charges.Odd
open List

def missing (d w : Int) (s : Shape) :=
  ∀ a z t, IsPart t → route a z t≠(d,w,s)

theorem nonneg {d w : Int} {s : Shape} (v : IsPart s) (h : missing d w s) : 0≤d := by
  by_cases p : d= -1
  · subst d;exact False.elim (h 0 w s v rfl)
  by_cases q : d< -1
  · let a := d+1
    have e : a<0 := by unfold a;omega
    have b := h a w (put (-a).toNat s) (put_part (by omega) v)
    have m : (-a).toNat∈put (-a).toNat s := (put_mem ..).mpr (.inl rfl)
    rw [route,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left m,
      erase_put,show a-1=d by unfold a;omega] at b
    exact False.elim (b rfl)
  omega

theorem absent {d w : Int} {s : Shape} (v : IsPart s) (p : 0≤d)
    (h : missing d w s) : (d+1).toNat∉s := by
  intro m
  have u := h (d+1) w (s.erase (d+1).toNat) (cap (erase_valid v _)).1
  rw [route,ite_eq_right (by omega),ite_eq_left (by omega),put_erase v m,Int.add_sub_cancel] at u
  exact u rfl

theorem excluded {d w : Int} {s : Shape} (p : 0<d) (h : missing d w s)
    {t : Shape} (v : IsPart t) (n : (d+1).toNat∉t) : Crank.add t (d+1).toNat≠s := by
  have u := h (-(d+1)) w t v
  rw [route,ite_eq_right (by omega),ite_eq_right (by omega),Int.neg_neg,ite_eq_right n,
    sink,ite_eq_right (by omega),show d+1-1=d by omega] at u
  intro e;exact u (by rw [e])

theorem noRoute {d w : Int} {s : Shape} (p : 0≤d) (n : (d+1).toNat∉s)
    (h : ∀ z t, IsPart t → (d+1).toNat∉t → sink (d+1).toNat z t≠(w,s)) :
    missing d w s := by
  intro a z t v e
  rw [route] at e
  split at e
  · simp only [Prod.mk.injEq] at e;omega
  split at e
  · simp only [Prod.mk.injEq] at e
    rw [←e.2.2,show d+1=a by omega] at n
    exact n ((put_mem ..).mpr (.inl rfl))
  split at e
  · simp only [Prod.mk.injEq] at e;omega
  · rw [Prod.mk.injEq] at e
    have r : d+1= -a := by omega
    exact h z t v (by rw [r];assumption) (by rw [r];exact e.2)

theorem peel {d w : Int} {s : Shape} (p : 0<d) (h : missing d w s) {a : Nat} (u : a≠1)
    {t : Shape} (v : IsPart t) (n : (d+1).toNat∉t) :
    Crank.add t (d+1).toNat≠put a s := by
  intro e
  have m : a∈t := by
    have f : a∈Crank.add t (d+1).toNat := by rw [e];exact (put_mem ..).mpr (.inl rfl)
    simpa [Crank.add,u] using f
  apply excluded p h (cap (erase_valid v a)).1 (fun y => n (List.mem_of_mem_erase y))
  have eq := congrArg (fun l => List.erase l a) e
  simpa only [Crank.add,List.erase_append_left _ m,erase_put] using eq

theorem liftPart {d w : Int} {s : Shape} (v : IsPart s) (p : 0<d) (h : missing d w s)
    {a : Nat} (y : a≠1) (u : a≠(d+1).toNat) : missing d w (put a s) := by
  apply noRoute (by omega) (by simp [put_mem,Ne.symm u,absent v (by omega) h])
  intro z t g n e
  rw [sink,ite_eq_right (by omega),Prod.mk.injEq] at e
  exact peel p h y g n e.2

def grow (d : Int) (s : Shape) := if d=4 then put 3 (put 2 s) else put 5 s

theorem grow_spec {d w : Int} {s : Shape} (v : IsPart s) (p : 0<d) (h : missing d w s) :
    IsPart (grow d s) ∧ missing d w (grow d s) ∧ (grow d s).sum=s.sum+5 := by
  rw [grow];split
  · exact ⟨put_part (by decide) (put_part (by decide) v),
      liftPart (put_part (by decide) v) p (liftPart v p h (by decide) (by omega)) (by decide)
        (by omega),by rw [put_sum,put_sum]⟩
  · exact ⟨put_part (by decide) v,liftPart v p h (by decide) (by omega),put_sum ..⟩

theorem grow_inj (d : Int) {s t : Shape} (e : grow d s=grow d t) : s=t := by
  unfold grow at e;split at e
  · exact put_inj (put_inj e)
  · exact put_inj e

theorem noBorrow {w : Int} {s : Shape} (h : missing 0 w s)
    {z : Int} {t : Shape} (v : IsPart t) (n : 1∉t) (e : borrow z t=(w,s)) : False := by
  have q := h (-1) z t v
  simp only [route,show (-1:Int)≠0 by decide,show ¬(0: Int)< -1 by decide,Int.neg_neg,
    show (1:Int).toNat=1 by decide,n,sink,e] at q
  exact q rfl

theorem short {w : Int} {s : Shape} (v : IsPart s) (h : missing 0 w s) :
    s=[] ∨ s=[2] ∨ ∃ x l, 2≤x ∧ s=x::x::l := by
  have n : 1∉s := absent v (by decide) h
  cases s with
  | nil => simp
  | cons x l =>
    have a := v.1
    simp only [List.mem_cons,not_or] at n
    by_cases b : 3≤x ∧ Valid (x-1) l
    · exact False.elim (noBorrow h (z:=w) (t:=(x-1)::l) ⟨by omega,Nat.le_refl _,b.2⟩
        (by simp [n.2];omega) (by simp [borrow];omega))
    cases l with
    | nil => exact Or.inr (Or.inl (by simp;have y : ¬3≤x := fun u => b ⟨u,trivial⟩;omega))
    | cons y l =>
      obtain ⟨g,f,k⟩ := v.2.2
      simp only [List.mem_cons,not_or] at n
      have t : x=y := by
        by_cases u : y≤x-1
        · have : ¬3≤x := fun q => b ⟨q,⟨g,u,k⟩⟩
          omega
        omega
      subst y
      exact Or.inr (Or.inr ⟨x,l,by omega,rfl⟩)

theorem notImage {m : Bool} {z : Five} {s : Shape} (h : missing (D z) (W m z) s)
    {y : Five} {t : Shape} (v : IsPart t) : step m y t≠(z,s) := by
  intro e
  obtain ⟨_,d,w,_,_⟩ := coords m y v
  rw [e] at d w
  exact h (D y) (W m y) t v (Prod.ext d.symm (Prod.ext w.symm (have q := congrArg Prod.snd e; q)))

#print axioms short
#print axioms grow_spec
end OPAC.Core.Charges.Odd
