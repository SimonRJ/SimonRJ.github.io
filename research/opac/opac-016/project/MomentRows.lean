import MomentCells

/-! Products of finite coefficient rows in their original degrees. The
weights are normalised on each row. The scale of each product is supplied
as a nonnegative root of the sum of the two squared scales. -/
namespace RawMoments
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Row (F : Type*) where
  support : Finset ℕ
  mass : ℕ → F
  center : F
  scale : F

namespace Row

def z (R : Row F) (k : ℕ) := ((k:F) - R.center) / R.scale

def mult (A B : Row F) (s : F) : Row F where
  support := (A.support ×ˢ B.support).image (fun i => i.1+i.2)
  mass := fun k => ∑ i ∈ (A.support ×ˢ B.support).filter (fun i => i.1+i.2 = k),
    A.mass i.1 * B.mass i.2
  center := A.center + B.center
  scale := s

structure Good (A : Row F) : Prop where
  nonneg : ∀ k ∈ A.support, 0 ≤ A.mass k
  large : 38 ≤ A.scale
  bounds : Standard (moment A.support A.mass A.z)

variable {A B : Row F} {s : F}

theorem Good.pos (h : Good A) : 0 < A.scale := by linarith only [h.large]

omit [IsStrictOrderedRing F] in
theorem Good.total (h : Good A) : ∑ i ∈ A.support, A.mass i = 1 := by
  simpa only [moment,pow_zero,mul_one] using h.bounds.zero

theorem Good.mean (h : Good A) : ∑ i ∈ A.support, A.mass i * (i:F) = A.center := by
  have e : (∑ i ∈ A.support, A.mass i * A.z i) = 0 := by
    simpa only [moment,pow_one] using h.bounds.one
  have r : ∑ i ∈ A.support, A.mass i * ((i:F)-A.center) = 0 := by
    rw [← mul_zero A.scale, ← e, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, z, mul_div_cancel₀ _ h.pos.ne']
  simp_rw [mul_sub] at r
  rw [sum_sub_distrib,←sum_mul,h.total,one_mul] at r
  exact sub_eq_zero.mp r

theorem Good.variance (h : Good A) :
    ∑ i ∈ A.support, A.mass i * ((i:F)-A.center)^2 = A.scale^2 := by
  have e : (∑ i ∈ A.support, A.mass i * (A.z i)^2) = 1 := h.bounds.two
  calc
    _ = A.scale^2 * (∑ i ∈ A.support, A.mass i * (A.z i)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, z, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ h.pos.ne')]
    _ = _ := by rw [e,mul_one]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem expectation (A B : Row F) (s : F) (f : ℕ → F) :
    ∑ k ∈ (A.mult B s).support, (A.mult B s).mass k * f k =
      ∑ i ∈ A.support ×ˢ B.support, A.mass i.1 * B.mass i.2 * f (i.1+i.2) := by
  apply sum_image' (fun i : ℕ × ℕ => A.mass i.1 * B.mass i.2 * f (i.1+i.2))
  intro i _
  dsimp only [mult]
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem Good.moments (h : Good A) (k : Good B) (s : F) :
    moment (A.mult B s).support (A.mult B s).mass (A.mult B s).z =
      combine (A.scale/s) (B.scale/s)
        (moment A.support A.mass A.z) (moment B.support B.mass B.z) := by
  rw [←product_moment]
  funext n
  rw [moment,expectation A B s (fun i => ((A.mult B s).z i)^n),moment]
  apply sum_congr rfl
  intro i _
  dsimp only [mult,z]
  rw [Nat.cast_add,div_mul_eq_mul_div,div_mul_eq_mul_div,
    mul_div_cancel₀ _ h.pos.ne',mul_div_cancel₀ _ k.pos.ne',div_add_div_same]
  ring

theorem Good.mul (h : Good A) (k : Good B) (hs : 0 ≤ s)
    (e : s^2 = A.scale^2 + B.scale^2) : Good (A.mult B s) := by
  have hl : 38 ≤ s := h.large.trans ((sq_le_sq₀ h.pos.le hs).mp
    (by rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)))
  have sp : 0 < s := by linarith only [hl]
  refine ⟨?_,hl,?_⟩
  · intro j _
    apply sum_nonneg
    intro i hi
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hi).1
    exact mul_nonneg (h.nonneg _ a) (k.nonneg _ b)
  · rw [h.moments k]
    apply h.bounds.combine k.bounds (div_nonneg h.pos.le hs) (div_nonneg k.pos.le hs)
    rw [div_pow,div_pow,div_add_div_same,←e,div_self (pow_ne_zero _ sp.ne')]

/-- Fold a nonempty collection of rows. In applications H is the
nonnegative square root of the sum of the two squared scales. -/
def product (H : F → F → F) (A : Row F) (L : List (Row F)) :=
  L.foldl (fun R S => R.mult S (H R.scale S.scale)) A

def Quadrature (H : F → F → F) : Prop :=
  ∀ a b, 38 ≤ a → 38 ≤ b → 0 ≤ H a b ∧ (H a b)^2 = a^2+b^2

theorem Good.all {H : F → F → F} (q : Quadrature H)
    (h : Good A) {L : List (Row F)} (hl : ∀ R ∈ L, Good R) :
    Good (product H A L) := by
  induction L generalizing A with
  | nil => exact h
  | cons B L ih =>
    have k := hl B List.mem_cons_self
    obtain ⟨hs,e⟩ := q A.scale B.scale h.large k.large
    exact ih (h.mul k hs e) (fun R hr => hl R (List.mem_cons_of_mem B hr))

theorem allCellErrors {H : F → F → F} (q : Quadrature H)
    (h : Good A) {L : List (Row F)} (hl : ∀ R ∈ L, Good R) :
    let D := product H A L
    ∀ j ≤ 8, |cells D.support D.mass D.z (1/(2*D.scale)) j - reference j| ≤ tolerance j := by
  have g := h.all q hl
  exact cellErrors g.bounds g.large

/-- The same finite law padded by zero on unused integer degrees. -/
def coeff (R : Row F) (i : ℕ) := if i ∈ R.support then R.mass i else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem coeff_end {N : ℕ} (h : A.support ⊆ range N) : A.coeff N = 0 :=
  if_neg (fun hi => (lt_irrefl N) (mem_range.mp (h hi)))

omit [IsStrictOrderedRing F] in
theorem Good.padded {N : ℕ} (h : Good A) (cover : A.support ⊆ range N) :
    Standard (moment (range N) A.coeff (fun i => ((i:F)-A.center)/A.scale)) := by
  have e : moment A.support A.mass A.z =
      moment (range N) A.coeff (fun i => ((i:F)-A.center)/A.scale) := by
    funext j
    calc
      _ = ∑ i ∈ A.support, A.coeff i * A.z i ^ j := by
        apply sum_congr rfl
        intro i hi
        rw [coeff,if_pos hi]
      _ = _ := by
        apply sum_subset cover
        intro i _ hi
        rw [coeff,if_neg hi,zero_mul]
  rw [←e]
  exact h.bounds

theorem paddedProduct {H : F → F → F} (q : Quadrature H)
    (h : Good A) {L : List (Row F)} (hl : ∀ R ∈ L, Good R)
    {N : ℕ} (cover : (product H A L).support ⊆ range N) :
    let D := product H A L
    38 ≤ D.scale ∧ D.coeff N = 0 ∧
    Standard (moment (range N) D.coeff (fun i => ((i:F)-D.center)/D.scale)) := by
  have g := h.all q hl
  exact ⟨g.large,coeff_end cover,g.padded cover⟩

#print axioms Good.mean
#print axioms Good.variance
#print axioms Good.mul
#print axioms Good.all
#print axioms allCellErrors
#print axioms paddedProduct
end Row
end RawMoments
