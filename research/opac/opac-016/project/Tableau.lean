import PrefixOrder

/-! Inversion of a sorted binary tableau whose rows are permuted by shift. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n : ℕ} {w : Fin (n+1) → Stream}

/-- Mark each target row whose chosen predecessor has first bit one. -/
def mark (w : Fin (n+1) → Stream) (τ : Perm n) :=
  univ.filter (fun y => w (τ.symm y) 0)

theorem mem_mark (w : Fin (n+1) → Stream) (τ : Perm n) (i : Fin (n+1)) :
    τ i ∈ mark w τ ↔ w i 0 := by simp [mark]

theorem move (hw : Sorted w) (τ : Perm n) (step : ∀ i, w (τ i) = Shift 1 (w i))
    (t : ℕ) (i j : Fin (n+1)) (h : key t (w i) < key t (w j)) :
    rank (mark w τ) (τ i) < rank (mark w τ) (τ j) := by
  rw [rank_iff]
  unfold Before
  rw [mem_mark,mem_mark]
  cases t with
  | zero => simp [key] at h
  | succ t =>
    have ne := τ.injective.ne ((hw _).reflect_lt h).ne
    rw [key_next (w i),key_next (w j),←step,←step] at h
    have a := key_lt (w (τ i)) t
    have b := key_lt (w (τ j)) t
    by_cases x : w i 0 <;> by_cases y : w j 0 <;> simp only [x,y,if_true,if_false] at h
    · have e : key t (w (τ j)) < key t (w (τ i)) := by omega
      exact Or.inl ⟨(hw t).reflect_lt e,x⟩
    · rcases lt_or_gt_of_ne ne with u|u
      · exact Or.inr ⟨u,y⟩
      exact Or.inl ⟨u,x⟩
    · omega
    · have e : key t (w (τ i)) < key t (w (τ j)) := by omega
      exact Or.inr ⟨(hw t).reflect_lt e,y⟩

theorem moving_preserves (hw : Sorted w) (τ : Perm n)
    (step : ∀ i, w (τ i) = Shift 1 (w i)) (i : Fin (n+1)) :
    w (rank (mark w τ) (τ i)) = w i := by
  let π := τ.trans (encode (mark w τ)).symm
  let v := fun j => w (π.symm j)
  have hv : Sorted v := by
    intro t a b ab
    by_contra! ge
    have q : π (π.symm b)<π (π.symm a) := move hw τ step t _ _ ge
    rw [π.apply_symm_apply,π.apply_symm_apply] at q
    exact (not_lt_of_ge ab) q
  have e := sorted_unique hw hv π (fun j => by unfold v;rw [π.symm_apply_apply])
  change w (π i)=w i
  exact (congrFun e (π i)).trans (by unfold v; rw [π.symm_apply_apply])

theorem realizes_shift (hw : Sorted w) (τ : Perm n)
    (step : ∀ i, w (τ i) = Shift 1 (w i)) (i : Fin (n+1)) :
    w (encode (mark w τ) i) = Shift 1 (w i) ∧
    (encode (mark w τ) i ∈ mark w τ ↔ w i 0) := by
  let π := τ.trans (encode (mark w τ)).symm
  obtain ⟨j,rfl⟩ := π.surjective i
  have eq : w (π j) = w j := moving_preserves hw τ step j
  have e : encode (mark w τ) (π j) = τ j := (encode (mark w τ)).apply_symm_apply _
  rw [e,eq,step,mem_mark]
  exact ⟨rfl,Iff.rfl⟩

theorem realizes (hw : Sorted w) (τ : Perm n) (step : ∀ i, w (τ i) = Shift 1 (w i)) :
    tape (mark w τ) = w := by
  funext i t
  induction t generalizing i with
  | zero => exact propext (realizes_shift hw τ step i).2
  | succ t ih =>
    have q := ih (encode (mark w τ) i)
    rw [(realizes_shift hw τ step i).1] at q
    change (tape (mark w τ) i (t+1)) = w i (t+1)
    rw [show t+1=1+t by omega]
    have z := tape_shift (mark w τ) i 1
    exact (congrFun z t).symm.trans q

abbrev Tableau (n : ℕ) :=
  {w : Fin (n+1) → Stream // Sorted w ∧ Closed w}

def tableauEquiv (n : ℕ) : Finset (Fin (n+1)) ≃ Tableau n := by
  refine Equiv.ofBijective (fun S => ⟨tape S,tape_sorted S,tape_closed S⟩) ?_
  constructor
  · intro S T h
    exact tape_injective (congrArg Subtype.val h)
  intro W
  obtain ⟨τ,p⟩ := W.property.2
  exact ⟨mark W.val τ,Subtype.ext (realizes W.property.1 τ p)⟩

#print axioms moving_preserves
#print axioms realizes
#print axioms tableauEquiv
end
end Valley
