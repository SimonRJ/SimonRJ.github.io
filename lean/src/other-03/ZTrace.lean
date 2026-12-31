import ZLimit
noncomputable section
namespace Hopkins.Zeros
open OPAC038 OPAC038.Singletons OPAC038.SignCharacter OPAC038.CycleWeights
open Equiv Finset Filter Topology Real
open scoped Classical

def zeroTraces {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Perm (Fin n)) V) : ℕ :=
  Nat.card {C : Classes n // LinearMap.trace ℂ V (ρ (representative C)) = 0}

def scores (n : ℕ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
          (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    x = (zeroTraces ρ : ℝ) / (Nat.card (Classes n) : ℝ)}

def maximum (n : ℕ) := sSup (scores n)

theorem scores_le {n : ℕ} {x : ℝ} (h : x ∈ scores n) : x ≤ 1 := by
  obtain ⟨V,ad,mo,fd,ρ,_,rfl⟩ := h
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  have hle : zeroTraces ρ ≤ Nat.card (Classes n) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)

def vanished (n : ℕ) := (rows n).filter (fun f => Character.value n (box n) f = 0)

theorem box_score {n : ℕ} (hn : 0 < n) :
    ((vanished n).card:ℝ)/p n ∈ scores n := by
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := trace_realisation hn (box_valid hn)
  refine ⟨V,ad,mo,fd,ρ,si,?_⟩
  have he := count_classes n (fun f => decide (Character.value n (box n) f = 0))
  simp only [decide_eq_true_eq] at he
  have hz : zeroTraces ρ = (vanished n).card := by
    unfold zeroTraces
    simp only [tr,Int.cast_eq_zero]
    rw [he,← List.toFinset_card_of_nodup ((columns_nd n).filter _)]
    congr 1
    ext f
    simp [vanished,rows]
  rw [hz,total_eq]

theorem box_count {n : ℕ} (hn : 0 < n) (m : ℕ) :
    p n ≤ (vanished n).card + (avoidSet n (cut n) m).card := by
  have sub : rows n ⊆ vanished n ∪ avoidSet n (cut n) m := by
    intro f hf
    by_cases h : avoids (cut n) m f
    · exact mem_union_right _ (mem_filter.mpr ⟨hf,h⟩)
    unfold avoids at h
    push_neg at h
    obtain ⟨i,hi,he⟩ := h
    exact mem_union_left _ (mem_filter.mpr ⟨hf,box_zero hn
      (show 4*n.sqrt < cut n+i+1 by have := cut_ge n; omega)
      (CycleWeights.mem.mp hf) (Nat.pos_of_ne_zero he)⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rwa [rows,List.toFinset_card_of_nodup (columns_nd n)] at h

theorem box_limit : Tendsto (fun n => ((vanished n).card:ℝ)/p n) atTop (𝓝 1) := by
  have ha := Limit.alpha_pos
  have hr : Tendsto (fun m : ℕ => ratio^m) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · unfold ratio
      exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    · unfold ratio; exact sub_lt_self _ (exp_pos _)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨m,hm⟩ := (hr.eventually_lt_const (sub_pos.mpr hb)).exists
    filter_upwards [(avoid_zero m).eventually_lt_const hm,eventually_gt_atTop 0] with n h hn
    have hp := Limit.positive_p n
    have h' := (div_lt_iff₀ hp).mp h
    have hc : (p n:ℝ) ≤ ((vanished n).card:ℝ) + (avoidSet n (cut n) m).card := by
      exact_mod_cast box_count hn m
    apply (lt_div_iff₀ hp).mpr
    linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (scores_le (box_score hn)).trans_lt hb

theorem maximum_limit : Tendsto maximum atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' box_limit tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact le_csSup ⟨1,fun _ h => scores_le h⟩ (box_score hn)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact csSup_le ⟨_,box_score hn⟩ fun _ h => scores_le h
#print axioms box_limit
#print axioms maximum_limit
