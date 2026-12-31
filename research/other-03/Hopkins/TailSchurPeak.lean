import Hopkins.TailSchurMove
import Hopkins.PeakIntegral

/-!
# Evaluation of the balanced residual on the moving peak contours

The times need only be identified by their values on the chosen loops.
This makes the theorem apply to the same times that give the global
quadratic descent estimates.
-/
noncomputable section
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

variable {g : ℂ → ℂ} {p u t : ℝ} {a : ℂ} {s : ℕ → ℝ} {z : ℕ → ℂ}

theorem PeakWitness.peaks_of_value (h : PeakWitness g p u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a) :
    PeakAt h.curve g p t ∧ PeakAt h.curve g p (1-t) := by
  obtain ⟨_,_,hs,r,hr,hr',hi,_,hp,hp',_,hm⟩ := h.curve_spec
  have he : t = r := by
    by_contra hn
    have hn' : t ≠ 1-r := by
      intro he
      rw [he,hs _ (Ioo_subset_Icc_self hr),hr'] at ha
      have hj := congrArg Complex.im ha
      rw [Complex.conj_im] at hj
      linarith
    exact (lt_irrefl _) (by simpa only [ha] using hm t (Ioo_subset_Icc_self ht) hn hn')
  rw [he]
  exact ⟨hp,hp'⟩

def peakPairNodes (c : ℝ → ℂ) (t : ℝ) (a z : ℂ) (s x y : ℝ) : Fin 2 → ℂˣ :=
  ![localNode c t a z s x,localNode c (1-t) a z s y]

def peakTriple (c : ℝ → ℂ) (t : ℝ) (a z : ℂ) (s : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℂˣ :=
  fun i => localNode c t a z s (x i)

theorem PeakWitness.local_limits (h : PeakWitness g p u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a) (hz : Tendsto z atTop (𝓝 a))
    (hs : Tendsto s atTop atTop) (x : ℝ) :
    Tendsto (fun n => (localNode h.curve t a (z n) (s n) x:ℂ)) atTop (𝓝 a) ∧
    Tendsto (fun n => (localNode h.curve (1-t) a (z n) (s n) x:ℂ)) atTop (𝓝 (conj a)) := by
  obtain ⟨hp,hp'⟩ := h.peaks_of_value ht ha
  have hc := h.curve_spec.1
  have hl := localNode_tendsto h.data.2.1 hz hs (hp.1.differentiableAt (by decide))
    (hc.ne_zero (Ioo_subset_Icc_self ht)) x
  have hl' := localNode_tendsto h.data.2.1 hz hs (hp'.1.differentiableAt (by decide))
    (hc.ne_zero (by constructor <;> linarith [ht.1,ht.2])) x
  rw [ha] at hl
  rw [h.curve_spec.2.2.1 _ (Ioo_subset_Icc_self ht),ha] at hl'
  exact ⟨hl,hl'⟩

theorem PeakWitness.pair_limits (h : PeakWitness g p u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a) (hz : Tendsto z atTop (𝓝 a))
    (hs : Tendsto s atTop atTop) (x y : ℝ) (i : Fin 2) :
    Tendsto (fun n => (peakPairNodes h.curve t a (z n) (s n) x y i:ℂ))
      atTop (𝓝 (pairNodes a i)) := by
  fin_cases i
  · exact (h.local_limits ht ha hz hs x).1
  · exact (h.local_limits ht ha hz hs y).2

theorem PeakWitness.local_differences (h : PeakWitness g p u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a) (hz : Tendsto z atTop (𝓝 a))
    (hs : Tendsto s atTop atTop) (x y : Fin 3 → ℝ) :
    scaledLocalDiff atTop (fun n => (s n:ℂ)) (fun n => peakTriple h.curve t a (z n) (s n) x)
      a (unitTangent h.curve t) x ∧
    scaledLocalDiff atTop (fun n => (s n:ℂ)) (fun n => peakTriple h.curve (1-t) a (z n) (s n) y)
      (conj a) (conj (unitTangent h.curve t)) y := by
  obtain ⟨hp,hp'⟩ := h.peaks_of_value ht ha
  have hc := h.curve_spec.1
  have hl := localNode_differences h.data.2.1 hz hs (hp.1.differentiableAt (by decide))
    (hc.ne_zero (Ioo_subset_Icc_self ht)) x
  have hl' := localNode_differences h.data.2.1 hz hs (hp'.1.differentiableAt (by decide))
    (hc.ne_zero (by constructor <;> linarith [ht.1,ht.2])) y
  rw [ha] at hl
  rw [h.curve_spec.2.2.1 _ (Ioo_subset_Icc_self ht),ha,
    unit_tangent_conj h.curve_spec.2.2.1 ht hp hp'] at hl'
  exact ⟨hl,hl'⟩

def balancedPeakNodes (c d : ℝ → ℂ) (t r : ℝ) (a b z w : ℂ) (s x y : ℝ) (X Y : Fin 3 → ℝ) :=
  groupedTail (peakPairNodes c t a z s x y)
    (peakTriple d r b w s X) (peakTriple d (1-r) b w s Y)

theorem balanced_peak_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) {m : ℕ → ℕ} {U : ℕ → ℝ} {f : ℕ → ℕ → ℕ}
    (hm : StrictMono m) (hf : ProfileLimit (stretch OPAC038.Limit.alpha) U m f)
    {g' : ℂ → ℂ} {p' u' r : ℝ} {b : ℂ} {w : ℕ → ℂ}
    (A : PeakWitness g p u a) (B : PeakWitness g' p' u' b)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : A.curve t = a) (hz : Tendsto z atTop (𝓝 a))
    (hr : r ∈ Ioo (0:ℝ) 1) (hb : B.curve r = b) (hw : Tendsto w atTop (𝓝 b))
    (x y : ℝ) (X Y : Fin 3 → ℝ) (π : ℕ → ClusterPerm) :
    Tendsto (fun n => (1440:ℂ) * (paperRank q L j (m n):ℂ)^6 *
      clusterResidual L (f n) (paperRank q L j (m n))
        (balancedPeakNodes A.curve B.curve t r a b (z n) (w n)
          (Real.sqrt (paperRank q L j (m n):ℝ)) x y X Y ∘ clusterPerm (π n))) atTop
      (𝓝 (saddleTailFactor (limitCouplingCoeff U (1-1/(j:ℝ))) L a b *
        localCube (unitTangent B.curve r) X * localCube (conj (unitTangent B.curve r)) Y)) := by
  let S := fun n => Real.sqrt (paperRank q L j (m n):ℝ)
  have hs : Tendsto S atTop atTop :=
    OPAC038.Limit.grow_sqrt.comp ((paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop)
  have hna := A.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht)
  have hnb := B.curve_spec.1.ne_zero (Ioo_subset_Icc_self hr)
  rw [ha] at hna
  rw [hb] at hnb
  obtain ⟨hd,he⟩ := B.local_differences hr hb hw hs X Y
  exact balanced_column_limit q hq L hL j hj hm hf hna hnb A.data.1 B.data.1
    (A.pair_limits ht ha hz hs x y) (fun i => (B.local_limits hr hb hw hs (X i)).1)
    (fun i => (B.local_limits hr hb hw hs (Y i)).2) hd he π

end Hopkins
