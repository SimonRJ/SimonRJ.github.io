import Hopkins.EightIntegral

/-!
# Exact separation of the core and the two clusters

These identities use the polynomial expression, including points at which a
core power sum vanishes. Every inverse is applied to a nonzero node.
-/
noncomputable section
namespace Hopkins
open OPAC038
variable {d e : ℕ}

def coord (z : Fin d → ℂˣ) (i : ℕ) : ℂ :=
  if h : i < d then (z ⟨i,h⟩ : ℂ) else 1

theorem coord_fin (z : Fin d → ℂˣ) (i : Fin d) : coord z i.val = z i := by
  simp [coord]

theorem coord_left (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) {i : ℕ} (hi : i < d) :
    coord (Fin.append z w) i = coord z i := by
  have t := Fin.append_left z w ⟨i,hi⟩
  rw [coord, dif_pos (show i < d+e by omega),coord,dif_pos hi]
  exact congrArg Units.val t

theorem coord_right (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) {i : ℕ} (hi : i < e) :
    coord (Fin.append z w) (d+i) = coord w i := by
  have t := Fin.append_right z w ⟨i,hi⟩
  rw [coord,dif_pos (show d+i < d+e by omega),coord,dif_pos hi]
  exact congrArg Units.val t

def weylProduct (z : Fin d → ℂˣ) : ℂ :=
  ∏ j ∈ Finset.range d, ∏ i ∈ Finset.range j, (1 - coord z j / coord z i)

def crossProduct (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) : ℂ :=
  ∏ j : Fin e, ∏ i : Fin d, (1 - (w j : ℂ) / (z i : ℂ))

def targetProduct (row : List ℕ) (z : Fin d → ℂˣ) : ℂ :=
  ∏ i : Fin d, (z i : ℂ) ^ (-Character.target row i.val)

def tracePower (z : Fin d → ℂˣ) (k : ℕ) : ℂ :=
  ∑ i : Fin d, (z i : ℂ) ^ k

theorem tracePower_append (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) (k : ℕ) :
    tracePower (Fin.append z w) k = tracePower z k + tracePower w k := by
  unfold tracePower
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem targetProduct_append (H T : List ℕ) (z : Fin d → ℂˣ) (w : Fin e → ℂˣ)
    (hl : H.length = d) :
    targetProduct (H++T) (Fin.append z w) = targetProduct H z * targetProduct T w := by
  unfold targetProduct
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.append_left,Character.target,Fin.coe_castAdd,
      List.getElem?_append_left (show i.val < H.length by omega)]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.append_right,Character.target,show (Fin.natAdd d i).val = d + i.val from rfl,
      List.getElem?_append_right (show H.length ≤ d+i.val by omega), hl, Nat.add_sub_cancel_left]

theorem weylProduct_append (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) :
    weylProduct (Fin.append z w) = weylProduct z * (crossProduct z w * weylProduct w) := by
  let G (j i : ℕ) := 1 - coord w j / coord z i
  have hg : crossProduct z w = ∏ j ∈ Finset.range e, ∏ i ∈ Finset.range d, G j i := by
    unfold crossProduct
    rw [Finset.prod_range]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_range]
    simp only [G,coord_fin]
  unfold weylProduct
  rw [Finset.prod_range_add _ d e,hg,← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [coord_left z w hj',coord_left z w ((Finset.mem_range.mp hi).trans hj')]
  · apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Finset.prod_range_add _ d j]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [coord_right z w hj',coord_left z w (Finset.mem_range.mp hi)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [coord_right z w hj',coord_right z w ((Finset.mem_range.mp hi).trans hj')]

theorem crossProduct_append (z : Fin d → ℂˣ) {b : ℕ} (a : Fin b → ℂˣ) (w : Fin e → ℂˣ) :
    crossProduct z (Fin.append a w) = crossProduct z a * crossProduct z w := by
  unfold crossProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem eightKernel_split (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) (hl : H.length = d) :
    eightKernel H t₁ t₂ L n f z w =
      (targetProduct H z * weylProduct z) *
      (targetProduct (tail t₁ t₂ L) w * weylProduct w) * crossProduct z w *
      ∏ k ∈ Finset.range n, (tracePower z (k+1) + tracePower w (k+1)) ^ f (k+1) := by
  change targetProduct (H ++ tail t₁ t₂ L) (Fin.append z w) *
    (weylProduct (Fin.append z w) *
      ∏ k ∈ Finset.range n, tracePower (Fin.append z w) (k+1) ^ f (k+1)) = _
  rw [targetProduct_append _ _ _ _ hl,weylProduct_append]
  simp only [tracePower_append]
  ring

/-- The exact two- and six-node factorization, before averaging over
permutations. It is valid even where some core power sums are zero. -/
theorem eightKernel_clusters (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin d → ℂˣ) (a : Fin 2 → ℂˣ) (b : Fin 6 → ℂˣ) (hl : H.length = d) :
    eightKernel H t₁ t₂ L n f z (Fin.append a b) =
      (targetProduct H z * weylProduct z) *
      (targetProduct [t₁+L-1,t₁] a * weylProduct a) *
      (targetProduct [t₂+L-3,t₂,t₂,t₂,t₂,t₂] b * weylProduct b) *
      crossProduct a b * crossProduct z a * crossProduct z b *
      ∏ k ∈ Finset.range n, (tracePower z (k+1) + tracePower a (k+1) +
        tracePower b (k+1)) ^ f (k+1) := by
  rw [eightKernel_split _ _ _ _ _ _ _ _ hl,weylProduct_append,crossProduct_append]
  rw [show tail t₁ t₂ L = [t₁+L-1,t₁] ++ [t₂+L-3,t₂,t₂,t₂,t₂,t₂] from rfl,
    targetProduct_append _ _ _ _ rfl]
  simp only [tracePower_append,add_assoc]
  ring

end Hopkins
