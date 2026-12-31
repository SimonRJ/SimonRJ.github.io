import Hopkins.TCMovingContour
import Hopkins.Balance

/-!
# The 256 assignments of the eight peak coordinates

Each choice is indexed by the sets of upper-saddle indices within the
two clusters. The local coordinates use a positive limiting speed in
each direction and the square root of the current rank.
-/
noncomputable section
namespace Hopkins
open Set Finset

def tcUpper (p : Finset ℕ × Finset ℕ) (i : Fin 8) : Prop :=
  if i.val < 2 then i.val ∈ p.1 else i.val - 2 ∈ p.2

instance (p : Finset ℕ × Finset ℕ) (i : Fin 8) : Decidable (tcUpper p i) := by
  unfold tcUpper
  split <;> infer_instance

def tcCenter (t s : ℝ) (p : Finset ℕ × Finset ℕ) (i : Fin 8) : ℝ :=
  if tcUpper p i then tcPick t s i else 1 - tcPick t s i

def tcCell (t s ε : ℝ) (p : Finset ℕ × Finset ℕ) : Set (Fin 8 → ℝ) :=
  {x | ∀ i, |x i - tcCenter t s p i| < ε}

def tcLocalPoint (t s : ℝ) (p : Finset ℕ × Finset ℕ) (v : Fin 8 → ℝ) (r : ℝ)
    (x : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  tcCenter t s p i + x i / v i / Real.sqrt r

def tcLocalBox (ε : ℝ) (v : Fin 8 → ℝ) (r : ℝ) : Set (Fin 8 → ℝ) :=
  {x | ∀ i, |x i / v i / Real.sqrt r| < ε}

structure TCSeparated (t s ε : ℝ) : Prop where
  pos : 0 < ε
  left : ∀ i, ε ≤ tcPick t s i
  right : ∀ i, ε ≤ 1 - tcPick t s i
  gap : ∀ i, 2 * ε ≤ |tcPick t s i - (1 - tcPick t s i)|

variable {t s ε δ r : ℝ} {p : Finset ℕ × Finset ℕ} {v : Fin 8 → ℝ} {x : Fin 8 → ℝ}

theorem TCSeparated.mono (h : TCSeparated t s ε) (hd : 0 < δ) (hle : δ ≤ ε) :
    TCSeparated t s δ :=
  ⟨hd,fun i => hle.trans (h.left i),fun i => hle.trans (h.right i),
    fun i => (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (h.gap i)⟩

theorem tc_separated_exists (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht' : t ≠ 1-t) (hs' : s ≠ 1-s) :
    ∃ ε, TCSeparated t s ε := by
  let d := fun a : ℝ => min (min a (1-a)) (|a-(1-a)|/2)
  have hd (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (ha' : a ≠ 1-a) : 0 < d a :=
    lt_min (lt_min ha.1 (sub_pos.mpr ha.2))
      (div_pos (abs_pos.mpr (sub_ne_zero.mpr ha')) (by norm_num))
  have hh (i : Fin 8) : min (d t) (d s) ≤ d (tcPick t s i) := by
    unfold tcPick
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨min (d t) (d s),lt_min (hd t ht ht') (hd s hs hs'),?_,?_,?_⟩
  · exact fun i => (le_min_iff.mp (le_min_iff.mp (hh i)).1).1
  · exact fun i => (le_min_iff.mp (le_min_iff.mp (hh i)).1).2
  · intro i
    have hh' := (le_min_iff.mp (hh i)).2
    linarith only [hh']

theorem tcCell_measurable (t s ε : ℝ) (p : Finset ℕ × Finset ℕ) :
    MeasurableSet (tcCell t s ε p) := by
  have he : tcCell t s ε p =
      ⋂ i, {x : Fin 8 → ℝ | |x i - tcCenter t s p i| < ε} := by
    ext x
    simp [tcCell]
  rw [he]
  exact MeasurableSet.iInter fun i => (isOpen_lt
    (show Continuous (fun x : Fin 8 → ℝ => |x i - tcCenter t s p i|) by fun_prop)
    continuous_const).measurableSet

theorem tcLocalBox_measurable (ε : ℝ) (v : Fin 8 → ℝ) (r : ℝ) :
    MeasurableSet (tcLocalBox ε v r) := by
  have he : tcLocalBox ε v r =
      ⋂ i, {x : Fin 8 → ℝ | |x i / v i / Real.sqrt r| < ε} := by
    ext x
    simp [tcLocalBox]
  rw [he]
  exact MeasurableSet.iInter fun i => (isOpen_lt
    (show Continuous (fun x : Fin 8 → ℝ => |x i / v i / Real.sqrt r|) by fun_prop)
    continuous_const).measurableSet

theorem tcLocalPoint_mem (t s : ℝ) (p : Finset ℕ × Finset ℕ) (hx : x ∈ tcLocalBox ε v r) :
    tcLocalPoint t s p v r x ∈ tcCell t s ε p := by
  intro i
  simpa only [tcLocalPoint,add_sub_cancel_left] using hx i

theorem TCSeparated.mem_cube (h : TCSeparated t s ε) (hx : x ∈ tcCell t s ε p) (i : Fin 8) :
    x i ∈ Ioo (0:ℝ) 1 := by
  have hh := abs_lt.mp (hx i)
  unfold tcCenter at hh
  split at hh <;> constructor <;> linarith only [hh.1,hh.2,h.left i,h.right i]

theorem TCSeparated.mem_Icc (h : TCSeparated t s ε) (hx : x ∈ tcCell t s ε p) :
    x ∈ Icc (0:Fin 8 → ℝ) 1 :=
  ⟨fun i => (h.mem_cube hx i).1.le,fun i => (h.mem_cube hx i).2.le⟩

end Hopkins
