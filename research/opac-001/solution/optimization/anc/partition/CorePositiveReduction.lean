import CoreRotation
namespace OPAC.Core.Frozen
open List

/-- Pointwise positivity of the interval quotient as a convolution.
No finite support or combinatorial allocation is assumed. -/
def Positive (m : Mask) :=
  ∀ n : Nat, n%5=4 → ∀ j : Int, ∃ c : Int → Nat, ∀ i : Int,
    ((blank m n).map tagOf).count (j,i) =
      c i+c (i-1)+c (i-2)+c (i-3)+c (i-4)

theorem coeff_list (s : List Key) (c : Key → Nat) (h : ∀ z, c z≤s.count z) :
    ∃ l : List Key, ∀ z, l.count z=c z := by
  have w (r : List Key) (d : r.Nodup) (z : Key) :
      (r.flatMap (fun v => List.replicate (c v) v)).count z =
        if z∈r then c z else 0 := by
    induction r with
    | nil => simp
    | cons x r ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp d
      rw [List.flatMap_cons,List.count_append,List.count_replicate,ih v]
      by_cases e : x=z
      · subst x;simp [u]
      · simp [e,Ne.symm e]
  refine ⟨_,fun z => (w _ (distinct_unique s) z).trans ?_⟩
  simp only [distinct_iff]
  split
  · rfl
  · rename_i e
    have := h z
    rw [List.count_eq_zero.mpr e] at this
    omega

theorem positive_iff (m : Mask) : Positive m ↔ Nonnegative m := by
  constructor
  · intro P n h
    let c : Key → Nat := fun z => Classical.choose (P n h z.1) z.2
    have e (j i : Int) : ((blank m n).map tagOf).count (j,i) =
        c (j,i)+c (j,i-1)+c (j,i-2)+c (j,i-3)+c (j,i-4) :=
      Classical.choose_spec (P n h j) i
    obtain ⟨l,p⟩ := coeff_list ((blank m n).map tagOf) c
      (by rintro ⟨j,i⟩;rw [e];omega)
    refine ⟨l,List.perm_iff_count.mpr ?_⟩
    rintro ⟨j,i⟩
    rw [e,convolution,p,p,p,p,p]
  · intro P n h j
    obtain ⟨l,e⟩ := P n h
    exact ⟨fun i => l.count (j,i),fun i => (e.count_eq _).trans (convolution ..)⟩

def Submask (m n : Mask) := ∀ i, i<10 → m i=true → n i=true

theorem restrict_saved {m n : Mask} (h : Submask m n) (q : Runners) :
    saved m (saved n q)=saved m q := by
  unfold saved
  apply List.map_congr_left
  intro i u
  have a := List.mem_range.mp u
  rw [atSplice _ _ _ a]
  by_cases b : m i=true
  · simp [b,h _ a b]
  · simp [b]

theorem restrict_update {m n : Mask} (h : Submask m n) (q r : Runners) {w : Pair}
    (_v : ValidQ w.1) (u : saved n w.1=saved n q) :
    update n (splice m q r) w=update m r w := by
  have e : splice n w.1 (splice m q r)=splice m w.1 r := by
    apply List.map_congr_left
    intro i a
    have b := List.mem_range.mp a
    have t := congrArg (fun z => atRunner z i) u
    simp only [saved,atSplice _ _ _ b] at t
    rw [atSplice _ _ _ b]
    by_cases f : m i=true
    · simp [f,h _ b f]
    · by_cases g : n i=true
      · simp [g] at t;simp [f,g,t]
      · simp [f,g]
  simp [update,e]

theorem restrict_natural {m n : Mask} (h : Submask m n) {row : Pair → List Pair}
    (a : Natural n row) : Natural m row := by
  intro z v
  obtain ⟨b,c,d,e⟩ := a z v
  refine ⟨b,c,?_,?_⟩
  · intro w u
    obtain ⟨p,q,g,t⟩ := d w u
    refine ⟨p,q,?_,t⟩
    rw [←restrict_saved h w.1,g,restrict_saved h]
  · intro r s
    have y := e (splice m z.1 r) (spliceValid m v.1 s)
    rw [restrict_update h _ _ v.1 rfl] at y
    rw [y]
    apply List.map_congr_left
    intro w u
    exact restrict_update h _ _ (d _ u).1.1 (d _ u).2.2.1

def except (i : Nat) : Mask := (· != i)
theorem free {m : Mask} (h : number m≤9) : ∃ i, i<10 ∧ Submask m (except i) := by
  have p := (List.filter_append_perm m (List.range 10)).length_eq
  rw [List.length_append,List.length_range] at p
  unfold number at h
  obtain ⟨i,t⟩ := List.length_pos_iff_exists_mem.mp
    (show 0<((List.range 10).filter (fun x => !(m x))).length by omega)
  simp at t
  refine ⟨i,t.1,?_⟩
  intro a _ g
  simp [except]
  intro e;subst a
  simp [t.2] at g

theorem one_runner_suffices (P : ∀ i, i<10 → Positive (except i)) (m : Mask) :
    (∃ row, Action m row) ↔ number m≤9 := by
  constructor
  · rintro ⟨_,a⟩;exact necessary a
  · intro w
    obtain ⟨i,u,e⟩ := free w
    exact ⟨_,transported (restrict_natural e (naturality ((positive_iff _).mp (P i u))))⟩

#print axioms one_runner_suffices
end OPAC.Core.Frozen
