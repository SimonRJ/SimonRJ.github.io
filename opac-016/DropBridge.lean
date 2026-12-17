import ScaleBridge
import RowDrop

/-! Transfer of the standardized finite-row theorem to the integer row used
in the split argument. A positive multiple of the law may represent the
integer row. All positions at or beyond its support are handled directly. -/
namespace ScaleBridge
open OPAC016 Finset TailData
set_option maxHeartbeats 1200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {v : ZSeq} {U : ℕ → F} {μ σ ρ : F} {N : ℕ}

theorem remote_of_moments
    (nn : ∀ i, 0 ≤ v i) (support : ∀ i : ℤ, (N:ℤ) ≤ i → v i = 0)
    (pos : 0 < ρ) (count : ∀ i ≤ N, ρ * U i = (v i : F))
    (wide : 38 ≤ σ)
    (std : RawMoments.Standard (RawMoments.moment (range N) U (fun i => ((i:F)-μ)/σ)))
    (pl : Midpoint U N σ) (p D : ℤ) (hp : 0 ≤ p) (hd : 0 ≤ D) (s : Side v p)
    (center : |(p:F)+1/2-μ| ≤ 11/100*σ)
    (t : 19/10*σ ≤ (p:F)+↑((D+1)/2:ℤ)+1/2-μ) :
    2*v (p+D+1) ≤ v (p+(D+1)/2+1) := by
  by_cases b : (N:ℤ) ≤ p+D+1
  · rw [support _ b,mul_zero]
    exact nn _
  have end0 : U N = 0 := by
    apply mul_left_cancel₀ pos.ne'
    rw [count N le_rfl,support _ le_rfl,Int.cast_zero,mul_zero]
  have rise : ∀ i ≤ p.toNat, prior U i ≤ U i := by
    intro i hi
    apply le_of_mul_le_mul_left _ pos
    rw [count i (by omega)]
    cases i with
    | zero =>
      rw [prior,mul_zero]
      exact Int.cast_nonneg.mpr (nn _)
    | succ j =>
      rw [prior,count j (by omega),Int.cast_le]
      have a := s.1 (j+1:ℕ) (by omega)
      rwa [show ((j+1:ℕ):ℤ)-1=j by omega] at a
  have fall : ∀ i ≤ N, p.toNat+1 < i → U i ≤ prior U i := by
    intro i hi r
    apply le_of_mul_le_mul_left _ pos
    rw [count i hi]
    cases i with
    | zero => omega
    | succ j =>
      rw [prior,count j (by omega),Int.cast_le]
      have a := s.2 (j+1:ℕ) (by omega)
      rwa [show ((j+1:ℕ):ℤ)-1=j by omega] at a
  have sp : 0 < σ := by linarith only [wide]
  have pc : (p.toNat:F) = (p:F) := by exact_mod_cast Int.toNat_of_nonneg hp
  have dc : (((D.toNat+1)/2:ℕ):F) = (((D+1)/2:ℤ):F) := by
    have z : (((D.toNat+1)/2:ℕ):ℤ) = ((D+1)/2:ℤ) := by omega
    rw [← z,Int.cast_natCast]
  have hm : |((p.toNat:F)+1/2-μ)/σ| ≤ 11/100 := by
    rw [pc,abs_le,le_div_iff₀ sp,div_le_iff₀ sp,neg_mul]
    exact abs_le.mp center
  have ht : 19/10 ≤ boundary μ σ (p.toNat+(D.toNat+1)/2+1) := by
    unfold boundary
    apply (le_div_iff₀ sp).mpr
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,pc,dc]
    linarith only [t]
  have cmp := farDrop end0 rise fall hm wide std (by omega) ht pl
  have out := mul_le_mul_of_nonneg_left cmp pos.le
  rw [mul_left_comm ρ,count _ (by omega),count _ (by omega),
    show ((p.toNat+D.toNat+1:ℕ):ℤ) = p+D+1 by omega,
    show ((p.toNat+(D.toNat+1)/2+1:ℕ):ℤ) = p+(D+1)/2+1 by omega] at out
  exact_mod_cast out

theorem Shape.ofMoments
    (nn : ∀ i, 0 ≤ v i) (support : ∀ i : ℤ, (N:ℤ) ≤ i → v i = 0)
    (pos : 0 < ρ) (count : ∀ i ≤ N, ρ * U i = (v i : F))
    (wide : 38 ≤ σ)
    (anchor : ∃ l h : ℤ,
      (l:F) ≥ μ+192/100*σ ∧ l ≤ h ∧ (h:F) ≤ μ+258/100*σ ∧ 2*v h ≤ v l)
    (std : RawMoments.Standard (RawMoments.moment (range N) U (fun i => ((i:F)-μ)/σ)))
    (pl : Midpoint U N σ) : Shape v μ σ :=
  ⟨wide,anchor,remote_of_moments nn support pos count wide std pl⟩

#print axioms remote_of_moments
#print axioms Shape.ofMoments
end ScaleBridge
