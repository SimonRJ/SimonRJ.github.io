import CoreCompensation
namespace OPAC.Core.Charges
open List

theorem allocation {X : Type} [DecidableEq X] (f : X → Int) (l r : List X)
    (d : l.Nodup) (n : r.Nodup) (off : ∀ x∈r, x∉l → f x=0)
    (cover : ∀ x∈l, f x<0 → x∈r) :
    Fibre.total r f ≤ Fibre.total l f := by
  have eq (s : List X) (p : X → Bool) :
      Fibre.total (s.filter p) f = Fibre.total s (fun x => if p x then f x else 0) := by
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.filter_cons,Fibre.step]
      split <;> simp [ih]
  have p : (r.filter (· ∈ l)).Perm (l.filter (· ∈ r)) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ n) (List.Pairwise.filter _ d)).mpr
    intro x
    simp [and_comm]
  have a : Fibre.total r f=Fibre.total (r.filter (· ∈ l)) f := by
    rw [eq]
    apply Fibre.byTerms
    intro x m
    by_cases u : x∈l
    · simp [u]
    · simp [u,off x m u]
  rw [a,show Fibre.total (r.filter (· ∈ l)) f=Fibre.total (l.filter (· ∈ r)) f from
    Fibre.permSum (p.map f),eq]
  clear p d a off
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Fibre.step,Fibre.step]
    apply Int.add_le_add
    · split
      · exact Int.le_refl _
      · rename_i h
        exact Int.le_of_not_gt (fun t => h (decide_eq_true (cover _ (by simp) t)))
    · exact ih (fun _ m => cover _ (List.mem_cons_of_mem _ m))

theorem grouped_sum (f : Five → Int) (xs : List Five)
    (p : ∀ x∈xs, 0≤Fibre.total (group x) f) : 0≤Fibre.total (xs.flatMap group) f := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have w := ih (fun x m => p _ (List.mem_cons_of_mem _ m))
    have b := p a (by simp)
    rw [List.flatMap_cons]
    change 0≤total f _
    rw [total_append]
    exact Int.add_nonneg b w

def Compensated :=
  ∀ n : Nat, n%5=4 → ∀ (j : Int) (x : Five), x.sum=1 → Bad x →
    0≤Fibre.total (group x) (kernel n j)

theorem positive (r : Regular) (b : Compensated) {n : Nat} (h : n%5=4) (j i : Int) :
    0≤quotient n j i := by
  rw [paired h]
  let l := support n
  let f := value n j i
  let s := l.filter (fun x => decide (f x<0))
  have d : l.Nodup := distinct_unique _
  have w (x : Five) (m : x∈s) : x.sum=1 ∧ Bad x ∧ x.Z=i := by
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact ⟨(support_good h u).1,source h r u (of_decide_eq_true v)⟩
  have g := group_nd (List.Pairwise.filter _ d) w
  apply Int.le_trans _ (allocation f l (s.flatMap group) d g ?_ ?_)
  · apply grouped_sum
    intro x m
    obtain ⟨a,z,e⟩ := w x m
    have y : Fibre.total (group x) f = Fibre.total (group x) (kernel n j) := by
      apply Fibre.byTerms
      intro t p
      rcases List.mem_cons.mp p with rfl|p
      · have u := List.mem_filter.mp m
        have v := (active h u.1 (of_decide_eq_true u.2)).2.1
        unfold f
        rw [value,v,Int.one_mul]
      · have v := (feasible a z p).2.2.2
        rw [e] at v
        unfold f
        rw [value,v,Int.one_mul]
    rw [y]
    exact b n h j x a z
  · intro x m q
    obtain ⟨t,u,v⟩ := List.mem_flatMap.mp m
    obtain ⟨a,z,_⟩ := w t u
    rcases List.mem_cons.mp v with rfl|v
    · exact False.elim (q (List.mem_filter.mp u).1)
    · obtain ⟨w0,p,_⟩ := feasible a z v
      exact off_support w0 (by omega) _ _ q
  · intro x u m
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨u,decide_eq_true m⟩,List.mem_cons_self ..⟩

theorem reduction (r : Regular) (b : Compensated) (m : Frozen.Mask) :
    (∃ row, Frozen.Action m row) ↔ Frozen.number m≤9 :=
  boundary (sufficient (fun _ h => positive r b h)) m

#print axioms positive
#print axioms reduction
end OPAC.Core.Charges
