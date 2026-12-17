import ValleyCount

/-! Cycle type including fixed points, defined by first return under iteration. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}

theorem equal_iterates (σ : Perm n) (x : Fin (n+1)) {a b : ℕ}
    (lt : a<b) (eq : σ^[a] x=σ^[b] x) : 0<b-a ∧ σ^[b-a] x=x := by
  refine ⟨by omega,σ.injective.iterate a ?_⟩
  rw [←Function.iterate_add_apply,Nat.add_sub_of_le lt.le,eq]

theorem returnBound (σ : Perm n) (x : Fin (n+1)) :
    ∃ d, 0<d ∧ d≤n+1 ∧ σ^[d] x=x := by
  have h : (univ : Finset (Fin (n+1))).card < (range (n+2)).card := by simp
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := fun j => σ^[j] x) (fun _ _ => mem_univ _)
  rw [mem_range] at ha hb
  rcases lt_or_gt_of_ne ne with t|t
  · exact ⟨b-a,by omega,by omega,(equal_iterates σ x t eq).2⟩
  exact ⟨a-b,by omega,by omega,(equal_iterates σ x t eq.symm).2⟩

def period (σ : Perm n) (x : Fin (n+1)) : ℕ := Nat.find (returnBound σ x)

theorem period_spec (σ : Perm n) (x : Fin (n+1)) :
    0<period σ x ∧ period σ x ≤ n+1 ∧ σ^[period σ x] x=x :=
  Nat.find_spec (returnBound σ x)

theorem period_min (σ : Perm n) (x : Fin (n+1)) (d : ℕ)
    (p : 0<d) (ret : σ^[d] x=x) : period σ x ≤ d := by
  by_cases l : d≤n+1
  · exact Nat.find_min' (returnBound σ x) ⟨p,l,ret⟩
  exact (period_spec σ x).2.1.trans (by omega)

theorem period_iterate (σ : Perm n) (x : Fin (n+1)) (a : ℕ) :
    period σ (σ^[a] x) = period σ x := by
  have comm (b : ℕ) : σ^[b] (σ^[a] x)=σ^[a] (σ^[b] x) := by
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm b a]
  apply le_antisymm
  · apply period_min _ _ _ (period_spec _ _).1
    rw [comm,(period_spec _ _).2.2]
  · apply period_min _ _ _ (period_spec _ _).1
    apply σ.injective.iterate a
    rw [←comm,(period_spec _ _).2.2]

theorem iterate_cancel (σ : Perm n) (x : Fin (n+1)) (d : ℕ) :
    σ.symm^[d] (σ^[d] x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply' σ,σ.symm_apply_apply,ih]

theorem period_inverse (σ : Perm n) (x : Fin (n+1)) : period σ.symm x = period σ x := by
  have u : ∀ τ : Perm n, period τ.symm x ≤ period τ x := by
    intro τ
    apply period_min _ _ _ (period_spec τ x).1
    have t := iterate_cancel τ x (period τ x)
    rwa [(period_spec τ x).2.2] at t
  exact le_antisymm (u σ) (by simpa using u σ.symm)

def orbit (σ : Perm n) (x : Fin (n+1)) : Finset (Fin (n+1)) :=
  (range (period σ x)).image (fun j => σ^[j] x)

theorem orbit_card (σ : Perm n) (x : Fin (n+1)) : (orbit σ x).card = period σ x := by
  unfold orbit
  rw [card_image_of_injOn,card_range]
  intro i hi j hj h
  change σ^[i] x = σ^[j] x at h
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  rcases lt_trichotomy i j with p|p|p
  · obtain ⟨pos,eq⟩ := equal_iterates σ x p h
    have := period_min σ x _ pos eq
    omega
  · exact p
  · obtain ⟨pos,eq⟩ := equal_iterates σ x p h.symm
    have := period_min σ x _ pos eq
    omega

theorem mem_orbit (σ : Perm n) (x : Fin (n+1)) : x ∈ orbit σ x :=
  mem_image.mpr ⟨0,mem_range.mpr (period_spec σ x).1,rfl⟩

theorem before_orbit (σ : Perm n) (x y : Fin (n+1)) (h : σ y ∈ orbit σ x) :
    y ∈ orbit σ x := by
  obtain ⟨a,ha,e⟩ := mem_image.mp h
  rw [mem_range] at ha
  cases a with
  | zero =>
    have t := period_spec σ x
    refine mem_image.mpr ⟨period σ x-1,mem_range.mpr (by omega),σ.injective ?_⟩
    rw [←Function.iterate_succ_apply' σ,show (period σ x-1).succ=period σ x by omega,t.2.2]
    exact e
  | succ a =>
    refine mem_image.mpr ⟨a,mem_range.mpr (by omega),σ.injective ?_⟩
    rw [←Function.iterate_succ_apply' σ]
    exact e

def stratum (σ : Perm n) (d : ℕ) := univ.filter (fun x => period σ x = d)

theorem stratum_dvd (σ : Perm n) (d : ℕ) : d ∣ (stratum σ d).card := by
  suffices aux : ∀ S : Finset (Fin (n+1)), (∀ x ∈ S, period σ x=d) →
      (∀ x ∈ S, σ x∈S) → d ∣ S.card from
    aux _ (fun x hx => (mem_filter.mp hx).2) (fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(period_iterate σ x 1).trans (mem_filter.mp hx).2⟩)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro all closed
    rcases eq_empty_or_nonempty S with h|⟨x,hx⟩
    · simp [h]
    have sub : orbit σ x ⊆ S := by
      intro y hy
      obtain ⟨i,hx',rfl⟩ := mem_image.mp hy
      clear hx' hy
      induction i with
      | zero => exact hx
      | succ i t =>
        rw [Function.iterate_succ_apply']
        exact closed _ t
    have smaller : S \ orbit σ x ⊂ S := by
      apply (ssubset_iff_of_subset sdiff_subset).mpr
      exact ⟨x,hx,fun t => (mem_sdiff.mp t).2 (mem_orbit _ _)⟩
    have h := ih _ smaller (fun y hy => all y (mem_sdiff.mp hy).1) (by
      intro y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨closed y a,fun bad => b (before_orbit _ _ _ bad)⟩)
    have p : d ∣ (orbit σ x).card := by rw [orbit_card,all _ hx]
    have t := dvd_add h p
    rwa [card_sdiff_add_card_eq_card sub] at t

/-- Counts of d-cycles. In particular d=1 counts the fixed points. -/
def cycles (σ : Perm n) (d : ℕ) : ℕ := (stratum σ d).card/d

theorem cycles_size (σ : Perm n) (d : ℕ) :
    d*cycles σ d=(stratum σ d).card := Nat.mul_div_cancel' (stratum_dvd σ d)

theorem cycles_inverse (σ : Perm n) : cycles σ.symm = cycles σ := by
  funext d
  simp only [cycles,stratum,period_inverse]

def Partition (n : ℕ) (m : ℕ → ℕ) : Prop :=
  m 0 = 0 ∧ (∀ d, n+1<d → m d=0) ∧ ∑ d ∈ range (n+2), d*m d = n+1

theorem cycles_partition (σ : Perm n) : Partition n (cycles σ) := by
  refine ⟨by simp [cycles],?_,?_⟩
  · intro d hd
    have z : stratum σ d = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      have := (mem_filter.mp hx).2
      have p := (period_spec σ x).2.1
      omega
    simp [cycles,z]
  simp_rw [cycles_size]
  unfold stratum
  rw [sum_card_fiberwise_eq_card_filter]
  have e : univ.filter (fun x => period σ x ∈ range (n+2)) = univ := by
    ext x
    have t := period_spec σ x
    simp only [mem_filter,mem_univ,mem_range,true_and,iff_true]
    omega
  rw [e,card_fin]

#print axioms period_spec
#print axioms orbit_card
#print axioms stratum_dvd
#print axioms cycles_inverse
#print axioms cycles_partition
end
end Valley
