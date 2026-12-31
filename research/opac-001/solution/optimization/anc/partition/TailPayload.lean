import TailData

/-! Storage of all multiplicities except one, and the filler for an arbitrary
remaining weight. In small mode an odd part stores the final parity bit. -/
namespace OPAC.Tail

def Wall (b : Nat) (xs : Shape) := Valid b xs ∧ 1 ∉ xs

theorem liftWall {x : Shape} {a b : Nat} (v : Wall a x) (e : a≤b) :
    Wall b x := ⟨mono v.1 e,v.2⟩

theorem addRow {x : Shape} {a b : Nat} (v : Wall a x) (e : a≤b) (p : 2≤a) :
    Wall b (a::x) := ⟨⟨by omega,e,v.1⟩,by simp [v.2];omega⟩

theorem addCopies {x : Shape} {a b : Nat} (c : Nat) (v : Wall a x)
    (e : a≤b) (p : 2≤a) : Wall b (List.replicate c a ++ x) := by
  induction c generalizing b with
  | zero => simpa using liftWall v e
  | succ c ih =>
    rw [List.replicate_succ,List.cons_append]
    exact addRow (ih (Nat.le_refl a)) e p

theorem absent {x : Shape} {a i : Nat} (v : Valid a x) (e : a<i) :
    x.count i = 0 := by
  induction x generalizing a with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨_,h,g⟩ := v
    rw [List.count_cons,ih g (by omega),ite_eq_right (by simp;omega)]

def fill (a r : Nat) (xs : Shape) : Shape :=
  (a+r%a)::(List.replicate (r/a-1) a ++ xs)

theorem fillSpec {x : Shape} {a r : Nat} (v : Wall a x) (p : 2≤a) (h : a≤r) :
    Wall (2*a-1) (fill a r x) ∧ (fill a r x).sum = r+x.sum ∧
    ∀ i, i<a → (fill a r x).count i=x.count i := by
  have m := Nat.mod_lt r (show 0<a by omega)
  have q := Nat.div_pos h (by omega)
  refine ⟨addRow (addCopies _ v (by omega) p) (by omega) (by omega),?_,?_⟩
  · rw [fill,List.sum_cons,List.sum_append,List.sum_replicate_nat,Nat.sub_mul,Nat.one_mul,
      Nat.mul_comm (r/a)]
    have z := Nat.div_add_mod r a
    have y := Nat.mul_le_mul_left a q
    rw [Nat.mul_one] at y
    omega
  · intro i h
    simp [fill,List.count_append,List.count_replicate,show a≠i by omega,
      show a+r%a≠i by omega]

def ceiling (small : Bool) (i : Nat) := if small then 2*i+1 else i

def store (small : Bool) (d : Digits) : Nat → Shape
| 0 => []
| i+1 =>
  let m := d (i+1)
  if small then
    List.replicate (m%2) (2*(i+1)+1) ++
    (List.replicate (m/2) (2*(i+1)) ++ store small d i)
  else List.replicate m (i+1) ++ store small d i

theorem storeWall (sm : Bool) (d : Digits) (l : Nat) (b : sm=false → d 1=0) :
    Wall (ceiling sm l) (store sm d l) := by
  induction l with
  | zero => exact ⟨trivial,by simp [store]⟩
  | succ l ih =>
    cases sm with
    | true =>
      simp only [ceiling,store,ite_true] at *
      exact addCopies _ (addCopies _ (liftWall ih (by omega)) (by omega) (by omega))
        (Nat.le_refl _) (by omega)
    | false =>
      simp only [ceiling,store,Bool.false_eq_true,ite_false] at *
      by_cases e : l=0
      · subst l
        simpa [b] using liftWall ih (show 0≤1 by omega)
      · exact addCopies _ (liftWall ih (by omega)) (Nat.le_refl _) (by omega)

def pull (sm : Bool) (x : Shape) (i : Nat) :=
  if sm then 2*x.count (2*i)+x.count (2*i+1) else x.count i

theorem pullStore (sm : Bool) (d : Digits) (l i : Nat) (b : sm=false → d 1=0)
    (u : 1≤i) (v : i≤l) : pull sm (store sm d l) i=d i := by
  induction l with
  | zero => omega
  | succ l ih =>
    have W := (storeWall sm d l b).1
    by_cases e : i=l+1
    · subst i
      cases sm with
      | true =>
        simp [ceiling] at W
        have x := absent (i:=2*(l+1)) W (by omega)
        have y := absent (i:=2*(l+1)+1) W (by omega)
        simp [pull,store,List.count_append,List.count_replicate,x,y]
        omega
      | false =>
        simpa [pull,store,List.count_append,List.count_replicate] using
          (show d (l+1)+(store false d l).count (l+1)=d (l+1) by
            rw [absent W (by simp [ceiling])];omega)
    · have g := ih (by omega)
      cases sm with
      | true =>
        simp only [pull,store,ite_true,List.count_append,List.count_replicate,beq_iff_eq] at *
        split <;> try omega
        all_goals split <;> try omega
        all_goals split <;> try omega
        all_goals split <;> omega
      | false =>
        simp [pull,store,List.count_append,List.count_replicate,Ne.symm e] at g ⊢
        exact g

def extra (l : Nat) := tot (fun i => i+1) l

theorem storeCost (sm : Bool) (d : Digits) (l : Nat) :
    (store sm d l).sum ≤ wt d l + (if sm then extra l else 0) := by
  induction l with
  | zero => simp [store,wt,tot]
  | succ l ih =>
    cases sm with
    | false =>
      simp only [store,Bool.false_eq_true,ite_false,List.sum_append,List.sum_replicate_nat,
        wtStep] at ih ⊢
      rw [Nat.mul_comm (d (l+1))]
      omega
    | true =>
      rw [store,ite_eq_left rfl,List.sum_append,List.sum_append,List.sum_replicate_nat,
        List.sum_replicate_nat,wtStep,ite_eq_left rfl,
        show extra (l+1)=extra l+(l+1+1) by rfl]
      simp only [ite_true] at ih
      generalize d (l+1) = w
      have e : w=2*(w/2)+w%2 := (Nat.div_add_mod w 2).symm
      have a : (l+1)*w=(w/2)*(2*(l+1))+(w%2)*(l+1) := by
        calc
          _ = (l+1)*(2*(w/2)+w%2) := congrArg ((l+1)*·) e
          _ = _ := by grind
      have z : w%2=0 ∨ w%2=1 := by omega
      cases z with
      | inl f => rw [f,Nat.zero_mul] at a ⊢;omega
      | inr f => rw [f,Nat.one_mul] at a ⊢;omega

def blank (d : Digits) (j : Nat) : Digits := fun i => if i=j then 0 else d i

theorem blankCost (d : Digits) (j l : Nat) (p : 0<j) :
    wt (blank d j) l + (if j≤l then j*d j else 0) = wt d l := by
  induction l with
  | zero => simp [wt,tot,show ¬ j≤0 by omega]
  | succ l ih =>
    rw [wtStep,wtStep d,show blank d j (l+1)=(if l+1=j then 0 else d (l+1)) by rfl]
    by_cases a : j=l+1
    · subst j; simp [show ¬l+1≤l by omega] at ih ⊢;omega
    · rw [ite_eq_right (Ne.symm a)]
      split at ih <;> split <;> omega

#print axioms storeCost
#print axioms pullStore
end OPAC.Tail
