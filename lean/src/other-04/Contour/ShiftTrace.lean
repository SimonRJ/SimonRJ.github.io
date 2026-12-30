import Contour.ShiftScale

/-!
## Extracting the shifted traces from the actual torus density

An arbitrary common rotation cancels in the norm at every frequency.
The polynomial is split into frequencies up to J and the measured band.
The scalar from the centred radial weights is retained exactly.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Tilt Tilt.Moments Tilt.Sweep WindowLaw

variable {N r m d J n M : ℕ} {f : ℕ → ℕ}
    {ρ : Torus.Radii} {U : Torus.T m} {X s a : Fin N → ℝ} {Z : Fin r → ℂ}

/-- The labels can be reordered. In the fitted case these two sets
    are the first N labels and the remaining r labels, in order. -/
structure Split (ρ : Torus.Radii) (U : Torus.T m)
    (X s a : Fin N → ℝ) (Z : Fin r → ℂ) : Prop where
  present : ∃ (e : Fin N ⊕ Fin r ≃ Fin m) (c : ℂ), ‖c‖ = 1 ∧
    (∀ i, Torus.wave ρ (e (.inl i)) 1 U = c * node X s a i) ∧
    (∀ j, Torus.wave ρ (e (.inr j)) 1 U = c * Z j)

theorem Split.trace (h : Split ρ U X s a Z) (k : ℕ) :
    ‖Torus.S ρ k U‖ = ‖(∑ i, node X s a i ^ k) + ∑ j, Z j ^ k‖ := by
  obtain ⟨e,c,unit,top,later⟩ := h.present
  rw [Torus.Spread.sum_form,← e.sum_comp (fun i : Fin m => Torus.wave ρ i k U),
    Fintype.sum_sum_type]
  simp only [Damping.natural_wave,Damping.node,top,later,mul_pow,← Finset.mul_sum,
    ← mul_add,norm_mul,norm_pow,unit,one_pow,one_mul]

theorem Split.band_eq (h : Split ρ U X s a Z) (d J : ℕ) (f : ℕ → ℕ) :
    (∏ k ∈ Outlier.band d J, ‖Torus.S ρ k U‖ ^ (f k)) =
      rawProduct d J f X s a Z := by
  unfold rawProduct
  exact prod_congr rfl fun k _ => congrArg (· ^ f k) (h.trace k)

theorem trace_range (ρ : Torus.Radii) (U : Torus.T m) (f : ℕ → ℕ) (l : ℕ) :
    ‖Torus.highProduct ρ f l U‖ = ∏ k ∈ Ico 2 (l+2), ‖Torus.S ρ k U‖ ^ (f k) := by
  induction l with
  | zero => simp [Torus.highProduct]
  | succ l ih =>
    rw [Torus.highProduct,norm_mul,norm_pow,ih,show l+1+2=l+2+1 by omega,
      prod_Ico_succ_top (by omega : 2 ≤ l+2),mul_comm]

/-- Between n and cutoff d, in either order, all omitted factors are one. -/
theorem truncate (hf : Profile n f) (g : Estimates d f) (A : ℕ → ℝ) :
    (∏ k ∈ Ico 2 (n+1), A k ^ f k) = ∏ k ∈ Ico 2 (cutoff d+1), A k ^ f k := by
  rcases le_total n (cutoff d) with hn|hn
  · refine prod_subset (by intro k hk; simp only [mem_Ico] at *; omega) ?_
    intro k hk ha
    rw [hf.2.1 k (by simp only [mem_Ico] at hk ha;omega),pow_zero]
  · symm
    refine prod_subset (by intro k hk; simp only [mem_Ico] at *; omega) ?_
    intro k hk ha
    rw [Moments.outside g k (by simp only [mem_Ico] at hk ha;omega),pow_zero]

theorem high_split (hn : 1 ≤ n) (hf : Profile n f) (g : Estimates d f)
    (lo : 1 ≤ J) (hi : J ≤ cutoff d) (ρ : Torus.Radii) (U : Torus.T m) :
    ‖Torus.highProduct ρ f (n-1) U‖ =
      ‖Torus.highProduct ρ f (J-1) U‖ * ∏ k ∈ Outlier.band d J, ‖Torus.S ρ k U‖ ^ f k := by
  rw [trace_range,trace_range,show n-1+2=n+1 by omega,show J-1+2=J+1 by omega,
    truncate hf g (fun k => ‖Torus.S ρ k U‖),Outlier.band,
    prod_Ico_consecutive _ (by omega : 2 ≤ J+1) (by omega : J+1 ≤ cutoff d+1)]

theorem standard_high (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f)
    (ρ : Torus.Radii) (U : Torus.T m) :
    ‖Torus.highProduct ρ f (n-1) U‖ =
      ‖Torus.highProduct ρ f (standard M-1) U‖ *
        ∏ k ∈ Outlier.band d (standard M), ‖Torus.S ρ k U‖ ^ f k := by
  obtain ⟨a,b⟩ := Combined.cutoff_disjoint S
  have t := Outlier.room S.big
  have mp : 0 < M := by have := big_M S;omega
  have z : 0 < standard M^5 := lt_of_lt_of_le (by positivity) (standard_range (big_M S)).1
  have p : 1 ≤ standard M := by
    by_contra! c
    rw [show standard M = 0 by omega] at z
    norm_num at z
  exact high_split (by omega) hf g p (by omega) ρ U

theorem Split.high (h : Split ρ U X s a Z) (S : Sampling d n M) (hf : Profile n f)
    (g : Estimates d f) :
    ‖Torus.highProduct ρ f (n-1) U‖ =
      ‖Torus.highProduct ρ f (standard M-1) U‖ * rawProduct d (standard M) f X s a Z := by
  rw [standard_high S hf g,h.band_eq]

variable {row ks : List ℕ}

/-- The low-frequency factor still contains the complete Jacobian, all Weyl
    factors, the original row and all singleton powers. -/
theorem Split.density {D : Torus.Chart.Param (rank row)} {U : Torus.T (rank row)}
    (h : Split (D.radius U) U X s a Z)
    (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) (ks : List ℕ) :
    ‖Torus.Chart.density n f row ks D U‖ =
      ‖Torus.Chart.density (standard M) f row ks D U‖ *
        rawProduct d (standard M) f X s a Z := by
  simp only [Torus.Chart.density,Torus.weight,Torus.polynomial,norm_mul]
  rw [h.high S hf g]
  ring

theorem Split.centred {D : Torus.Chart.Param (rank row)} {U : Torus.T (rank row)}
    (h : Split (D.radius U) U X s a Z)
    (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f) (ks : List ℕ) :
    ‖Torus.Chart.density n f row ks D U‖ =
      ‖Torus.Chart.density (standard M) f row ks D U‖ *
        (exp (bandDegree d (standard M) f * avg s) *
          bandProduct d (standard M) f X (liftShift s) (liftShift a) (rescale s Z)) := by
  rw [h.density S hf g ks,raw_eq]

/-- The circle value at the chosen pivot is the common rotation of all
    the nodes, including those outside the initial block. -/
def rotation (p : UnitAddCircle) : ℂ := fourier 1 p

theorem rotation_unit (p : UnitAddCircle) : ‖rotation p‖ = 1 := by
  rw [rotation,fourier_apply,Circle.norm_coe]

theorem relative_angle (p x : UnitAddCircle) :
    fourier 1 x = rotation p *
      Complex.exp (Complex.ofReal (2*π*Clipped.rel (x-p))*Complex.I) := by
  calc
    _ = fourier 1 (p + (Clipped.rel (x-p) : UnitAddCircle)) := by
      rw [Clipped.cast_rel,add_sub_cancel]
    _ = _ := by
      rw [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,fourier_coe_apply',
        rotation,fourier_apply]
      push_cast
      congr 2
      ring

def rear (hn : N ≤ m) (j : Fin (m-N)) : Fin m :=
  ⟨N+j.val,by have := j.isLt;omega⟩

end Contour.Shift
