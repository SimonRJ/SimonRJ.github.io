import Hopkins.TieUpdate

/-!
# Exceptional shifts of one coordinate

For a root of `z g'(z) = q` write `D` for the derivative of `z g'(z)`. The numbers `b`
for which `g + b z^k / k` has a root with `z^m D` real, and for which the derivative of
that condition in the direction `b` does not vanish, are countable: the pairs `(b,z)`
are isolated.
-/
noncomputable section
open Filter Topology Set Hopkins
open scoped ComplexConjugate
namespace SignLaws

theorem countable_isolated {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set X} (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Countable := by
  have h' (z : X) (hz : z ∈ S) : ({z} : Set X) ∈ 𝓝[S] z := by
    change ∀ᶠ w in 𝓝[S] z, w ∈ ({z} : Set X)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (h z hz)] with w hw
    intro hs
    by_contra he
    exact hw he hs
  obtain ⟨T,_,hc,ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun z => {z}) h'
  apply Set.Countable.mono _ hc
  intro z hz
  obtain ⟨w,hw,he⟩ := Set.mem_iUnion₂.mp (ht hz)
  exact (Set.mem_singleton_iff.mp he).symm ▸ hw

/-- Four consecutive directions cannot all fail. -/
theorem some_direction {w D E : ℂ} (hw : 0 < w.im) (hD : D ≠ 0) (m : ℕ) (hm : m = 0 ∨ m = 1) :
    ∃ n < 4, (w ^ (m+n) * ((((n:ℂ) + 1 - m) * D - w * E) * conj D)).im ≠ 0 := by
  by_contra! h
  have hN : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD
  obtain ⟨v,hv⟩ : ∃ v, v = w * E * conj D := ⟨_,rfl⟩
  have key (n : ℕ) (hn : n < 4) :
      (w^(m+n) * v).im = ((n:ℝ) + 1 - m) * Complex.normSq D * (w^(m+n)).im := by
    have := h n hn
    have e : w ^ (m+n) * ((((n:ℂ) + 1 - m) * D - w * E) * conj D) =
        (((((n:ℝ) + 1 - m) * Complex.normSq D : ℝ)) : ℂ) * w^(m+n) - w^(m+n) * v := by
      rw [hv]; push_cast; rw [← Complex.mul_conj]; ring
    rw [e,Complex.sub_im,Complex.im_ofReal_mul] at this
    linarith
  have rec (u : ℂ) (k : ℕ) : (w^(k+2) * u).im =
      2*w.re*(w^(k+1)*u).im - Complex.normSq w * (w^k*u).im := by
    have : w^(k+2) * u = ((2*w.re : ℝ):ℂ) * (w^(k+1)*u) - (Complex.normSq w : ℂ) * (w^k*u) := by
      rw [← Complex.mul_conj,← Complex.add_conj]; ring
    rw [this,Complex.sub_im,Complex.im_ofReal_mul,Complex.im_ofReal_mul]
  have rec1 (k : ℕ) := rec 1 k
  simp only [mul_one] at rec1
  have step (n : ℕ) (hn : n + 2 < 4) :
      (w^(m+n+2)).im = Complex.normSq w * (w^(m+n)).im := by
    have a := key n (by omega)
    have b := key (n+1) (by omega)
    have c := key (n+2) hn
    rw [← add_assoc] at b c
    have r := rec v (m+n)
    have r1 := rec1 (m+n)
    rw [a,b,c] at r
    push_cast at r
    have : Complex.normSq D * ((w^(m+n+2)).im - Complex.normSq w * (w^(m+n)).im) = 0 := by
      linear_combination r - ((n:ℝ)+1+1-m) * Complex.normSq D * r1
    linarith [(mul_eq_zero.mp this).resolve_left hN.ne']
  have s0 := step 0 (by omega)
  have s1 := step 1 (by omega)
  have nq : Complex.normSq w = w.re^2 + w.im^2 := by rw [Complex.normSq_apply]; ring
  rcases hm with rfl | rfl
  · simp only [zero_add,pow_zero,Complex.one_im,mul_zero] at s0
    simp only [pow_two,Complex.mul_im] at s0
    have x0 : w.re = 0 := by
      have : w.re * w.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hw.ne'
    norm_num at s1
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re,x0,nq] at s1
    ring_nf at s1
    have : 0 < w.im^3 := by positivity
    linarith
  · norm_num at s0 s1
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re,nq] at s0 s1
    ring_nf at s0 s1
    have a1 : w.im * (w.re^2 - w.im^2) = 0 := by linarith
    have a2 := (mul_eq_zero.mp a1).resolve_left hw.ne'
    have a3 : w.im^3 * w.re = 0 := by linear_combination -(1/4) * s1 + (w.re/2) * a1
    have a4 := (mul_eq_zero.mp a3).resolve_left (by positivity)
    rw [a4] at a2
    have : 0 < w.im^2 := by positivity
    linarith

theorem isolated_point {H : ℝ × ℂ → ℂ × ℝ} {L : ℝ × ℂ →L[ℝ] ℂ × ℝ} {x : ℝ × ℂ}
    (h : HasFDerivAt H L x) (c : ℂ × ℝ) (inj : ∀ p, L p = 0 → p = 0) :
    ∀ᶠ y in 𝓝[≠] x, H y ≠ c := by
  obtain ⟨K,_,hK⟩ := LinearMap.exists_antilipschitzWith (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℂ × ℝ)
    L.toLinearMap (LinearMap.ker_eq_bot'.mpr inj)
  exact h.eventually_ne ⟨K,fun p => by simpa using hK.le_mul_dist p 0⟩

/-- Pairs of a shift and a root. `f` stands for `z g'(z)`, `D` and `E` for its first two
derivatives. -/
theorem countable_shifts {f D E : ℂ → ℂ} {q : ℂ} (n m : ℕ)
    (hf : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt f (D z) z)
    (hD : ∀ z ∈ Metric.ball (0:ℂ) 1, HasDerivAt D (E z) z) :
    {b : ℝ | ∃ z ∈ Metric.ball (0:ℂ) 1, f z + b * z^(n+1) = q ∧
      (z^m * (D z + b * ((n+1) * z^n))).im = 0 ∧
      (z^(m+n) * ((((n:ℂ) + 1 - m) * (D z + b * ((n+1) * z^n)) -
        z * (E z + b * ((n+1) * (n * z^(n-1))))) * conj (D z + b * ((n+1) * z^n)))).im ≠ 0}.Countable := by
  let S : Set (ℝ × ℂ) := {p | p.2 ∈ Metric.ball (0:ℂ) 1 ∧ f p.2 + p.1 * p.2^(n+1) = q ∧
      (p.2^m * (D p.2 + p.1 * ((n+1) * p.2^n))).im = 0 ∧
      (p.2^(m+n) * ((((n:ℂ) + 1 - m) * (D p.2 + p.1 * ((n+1) * p.2^n)) -
        p.2 * (E p.2 + p.1 * ((n+1) * (n * p.2^(n-1))))) *
        conj (D p.2 + p.1 * ((n+1) * p.2^n)))).im ≠ 0}
  suffices hS : S.Countable by
    apply (hS.image Prod.fst).mono
    rintro b ⟨z,h⟩
    exact ⟨(b,z),h,rfl⟩
  apply countable_isolated
  rintro ⟨b,z⟩ ⟨hz,h1,h2,h3⟩
  dsimp only at hz h1 h2 h3
  let Db := D z + b * ((n+1) * z^n)
  let Eb := E z + b * ((n+1) * (n * z^(n-1)))
  have hDb : Db ≠ 0 := by
    intro h
    apply h3
    change (z^(m+n) * ((((n:ℂ) + 1 - m) * Db - z * Eb) * conj Db)).im = 0
    simp [h]
  -- real derivatives
  let fs : ℝ × ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
  let sn : ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  have dfs : HasFDerivAt (fun p : ℝ × ℂ => (p.1:ℂ)) fs (b,z) := fs.hasFDerivAt
  have dsn {h : ℂ → ℂ} {h' : ℂ} (hh : HasDerivAt h h' z) :
      HasFDerivAt (fun p : ℝ × ℂ => h p.2)
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').restrictScalars ℝ).comp sn) (b,z) :=
    (hh.hasFDerivAt.restrictScalars ℝ).comp (b,z) (f := Prod.snd) sn.hasFDerivAt
  have p1 := dsn (hf z hz)
  have p2 := dsn (hD z hz)
  have q1 := dsn (hasDerivAt_pow (n+1) z)
  have q2 := dsn ((hasDerivAt_pow n z).const_mul ((n:ℂ)+1))
  have q3 := dsn (hasDerivAt_pow m z)
  have A := p1.add (dfs.mul q1)
  have B := Complex.imCLM.hasFDerivAt.comp (b,z) (q3.mul (p2.add (dfs.mul q2)))
  have C := A.prodMk B
  have inj : ∀ p : ℝ × ℂ, p.2 * D z + (b * (p.2 * (((n+1 : ℕ):ℂ) * z^n)) + z^(n+1) * p.1) = 0 →
      (z^m * (p.2 * E z + (b * (p.2 * ((n+1) * (n * z^(n-1)))) + (n+1) * z^n * p.1)) +
        Db * (p.2 * (m * z^(m-1)))).im = 0 → p = 0 := by
    rintro ⟨b',z'⟩ e1 e2
    dsimp only at e1 e2
    have e1' : Db * z' = -(z^(n+1) * b') := by
      simp only [Db]; push_cast at e1; linear_combination e1
    have hm : z * ((m:ℂ) * z^(m-1)) = m * z^m := by
      cases m with
      | zero => simp
      | succ m => simp [pow_succ]; ring
    have e3 : (z^m * (z' * E z + (b * (z' * ((n+1) * (n * z^(n-1)))) + (n+1) * z^n * b')) +
        Db * (z' * (m * z^(m-1)))) * (Complex.normSq Db : ℂ) =
        (b':ℂ) * (z^(m+n) * ((((n:ℂ) + 1 - m) * Db - z * Eb) * conj Db)) := by
      rw [← Complex.mul_conj]
      have : z^m * (z' * E z + (b * (z' * ((n+1) * (n * z^(n-1)))) + (n+1) * z^n * b')) =
          z^m * (Eb * z' + (n+1) * z^n * b') := by simp only [Eb]; ring
      rw [this]
      rw [pow_add]
      linear_combination (z^m * Eb * conj Db + Db * (m * z^(m-1)) * conj Db) * e1' -
        Db * conj Db * z^n * b' * hm
    have e4 := congrArg Complex.im e3
    rw [mul_comm _ (Complex.normSq Db : ℂ),Complex.im_ofReal_mul,Complex.im_ofReal_mul,e2,
      mul_zero] at e4
    have b0 : b' = 0 := (mul_eq_zero.mp e4.symm).resolve_right h3
    rw [b0,Complex.ofReal_zero,mul_zero,neg_zero] at e1'
    rw [b0,(mul_eq_zero.mp e1').resolve_left hDb]
    rfl
  have ne := isolated_point C (c := (q,0)) (fun p hp =>
    inj p (Prod.ext_iff.mp hp).1 (Prod.ext_iff.mp hp).2)
  filter_upwards [ne] with p hp
  rintro ⟨_,h1',h2',_⟩
  exact hp (Prod.ext h1' h2')

end SignLaws
