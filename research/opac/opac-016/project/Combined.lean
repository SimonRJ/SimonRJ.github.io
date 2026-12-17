import DropBridge
import RowAssembly

/-! The two orientations and the strong induction operate on the original
permutation counts. The hypotheses below are about these same counts.
There is no separate tail-drop premise or induction-step premise. -/
namespace CoreStep
open OPAC016 FromCore FinalCut Finset
noncomputable section
set_option maxHeartbeats 2200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ → ℕ} {S A B : Finset ℕ}

def turnRow (n : ℕ → ℕ) (S : Finset ℕ) (b : Bool) : ZSeq :=
  if b then rev ((mass n S:ℤ)-1) (row n S) else row n S

def loc (n : ℕ → ℕ) (S : Finset ℕ) (b : Bool) (μ : F) : F :=
  if b then (mass n S:F)-μ else μ

theorem turnProduct (x : Eligible n A) (y : Eligible n B) (h : Disjoint A B)
    (e : S=A∪B) (b : Bool) :
    turnRow n S b = Split.product (turnRow n A b) (ScaleBridge.raw (turnRow n B b)) := by
  cases b
  · exact row_product x y h e
  exact rev_row_product x y h e

theorem breakSet (v : Eligible n S) (h : 1<S.card) :
    ∃ A B, A ⊂ S ∧ B ⊂ S ∧ Eligible n A ∧ Eligible n B ∧ Disjoint A B ∧ S=A∪B := by
  obtain ⟨i,hi⟩ := v.1
  have one : {i} ⊆ S := singleton_subset_iff.mpr hi
  have sub : S.erase i ⊆ S := erase_subset _ _
  have t : (S.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  refine ⟨{i},S.erase i,⟨one,?_⟩,erase_ssubset hi,
    ⟨singleton_nonempty _, fun r m => v.2 r (one m)⟩,
    ⟨t,fun r m => v.2 r (sub m)⟩,?_,?_⟩
  · intro p
    have u := card_le_card p
    rw [card_singleton] at u
    omega
  · simp
  · ext j
    by_cases e : j=i
    · simp [e,hi]
    · simp [e]

/-- The only mass information used in the tail proof, in either orientation.
The row is on 0 through N-1, with one zero appended. -/
structure Law16 (v : ZSeq) (N : ℕ) (μ σ : F) : Prop where
  wide : 38 ≤ σ
  anchor : ∃ l h : ℤ, (l:F) ≥ μ+192/100*σ ∧ l ≤ h ∧ (h:F) ≤ μ+258/100*σ ∧
    2*v h ≤ v l
  moments : ∃ (ρ : F) (U : ℕ → F), 0 < ρ ∧ (∀ i ≤ N, ρ * U i = (v i : F)) ∧
    RawMoments.Standard (RawMoments.moment (range N) U (fun i => ((i:F)-μ)/σ)) ∧
    TailData.Midpoint U N σ

theorem Law16.shape {μ σ : F} {b : Bool} (v : Eligible n S)
    (e : Law16 (ScaleBridge.raw (turnRow n S b)) (mass n S+1) μ σ) :
    ScaleBridge.Shape (ScaleBridge.raw (turnRow n S b)) μ σ := by
  obtain ⟨ρ,U,ps,c,st,pl⟩ := e.moments
  apply ScaleBridge.Shape.ofMoments _ _ ps c e.wide e.anchor st pl
  · intro i
    cases b <;> exact add_nonneg (row_nonneg _ _ _) (row_nonneg _ _ _)
  intro i hi
  cases b
  · exact raw_top v.live _ (by omega)
  change row n S ((mass n S:ℤ)-1-i) + row n S ((mass n S:ℤ)-1-(i-1)) = 0
  rw [row_neg _ _ _ (by omega),row_neg _ _ _ (by omega),add_zero]

theorem limits {a l u b : ℤ} (v : Eligible n S)
    (c : CentralData (row n S) a l u b) : 0 ≤ l ∧ u ≤ (mass n S:ℤ)-1 := by
  obtain ⟨al,_,ub⟩ := c.ordered
  have t := c.pos _ al le_rfl
  have z := c.neg _ (show u<u+1 by omega) (show u+1≤b by omega)
  unfold diff at t z
  constructor
  · by_contra! neg
    rw [row_neg _ _ _ neg,row_neg _ _ _ (by omega)] at t
    omega
  · by_contra! neg
    rw [row_top v.live _ (by omega),row_top v.live _ (by omega)] at z
    omega

theorem locate {a l u b : ℤ} {μ σ : F} (v : Eligible n S)
    (c : CentralData (row n S) a l u b)
    (lo : μ-6/100*σ-1 ≤ (l:F)) (hi : (u:F) ≤ μ+6/100*σ)
    (h : bandCore (row n S) l u) (flip : Bool) :
    ∃ p : ℤ, 0 ≤ p ∧ ScaleBridge.Peak (turnRow n S flip) p ∧
      |(p:F)+1/2-loc n S flip μ| ≤ 6/100*σ+1/2 := by
  obtain ⟨p,x,y,z⟩ := h
  obtain ⟨l0,ut⟩ := limits v c
  have lf := (Int.cast_le (R:=F)).mpr x
  have uf := (Int.cast_le (R:=F)).mpr y
  cases flip
  · refine ⟨p,by omega,ScaleBridge.peak z,?_⟩
    change |(p:F)+1/2-μ| ≤ _
    rw [abs_le];constructor <;>linarith
  refine ⟨(mass n S:ℤ)-1-p,by omega,(ScaleBridge.peak z).flip _,?_⟩
  simp only [loc,if_true,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  rw [abs_le];constructor <;>linarith

#print axioms breakSet
#print axioms turnProduct
#print axioms Law16.shape
#print axioms locate
end
end CoreStep
