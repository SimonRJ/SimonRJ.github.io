import FrobeniusPoly
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Laurent extraction on an exact integration rule

A rule is required to integrate every Laurent monomial correctly. The
weight and coordinates are fixed before a polynomial is chosen. Under
this condition the integral of the explicit character integrand equals
the integer Frobenius coefficient, including coefficients equal to zero.
-/
noncomputable section
namespace Hopkins

open MeasureTheory OPAC038 OPAC038.FrobeniusPoly OPAC038.Reflection
variable {r : ℕ}

/-- Laurent monomial evaluated on nonzero complex nodes. -/
def laurentMon (z : Fin (r+1) → ℂˣ) (u : E r) : ℂ :=
  ∏ i, (z i : ℂ) ^ u i

theorem laurentMon_add (z : Fin (r+1) → ℂˣ) (u v : E r) :
    laurentMon z (u+v) = laurentMon z u * laurentMon z v := by
  simp only [laurentMon, Pi.add_apply, zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]

theorem laurentMon_sub (z : Fin (r+1) → ℂˣ) (u v : E r) :
    laurentMon z (u-v) = laurentMon z u / laurentMon z v := by
  simp only [laurentMon, Pi.sub_apply, zpow_sub₀ (Units.ne_zero _), Finset.prod_div_distrib]

def monomialHom (z : Fin (r+1) → ℂˣ) : Multiplicative (E r) →* ℂ where
  toFun e := laurentMon z e.toAdd
  map_one' := by change laurentMon z 0 = 1; simp [laurentMon]
  map_mul' a b := laurentMon_add z a.toAdd b.toAdd

def evaluate (z : Fin (r+1) → ℂˣ) : Poly r →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ (E r) ℂ (monomialHom z)

theorem evaluate_mono (z : Fin (r+1) → ℂˣ) (a : E r) :
    evaluate z (mono a) = laurentMon z a := by
  rw [evaluate, mono, AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

structure MonomialMoments (μ : Measure Ω) (z : Ω → Fin (r+1) → ℂˣ) (J : Ω → ℂ) : Prop where
  integrable : ∀ u : E r, Integrable (fun x => J x * laurentMon (z x) u) μ
  integral : ∀ u : E r, (∫ x, J x * laurentMon (z x) u ∂μ) = if u = 0 then 1 else 0

variable {μ : Measure Ω} {z : Ω → Fin (r+1) → ℂˣ} {J : Ω → ℂ}

theorem MonomialMoments.extract (h : MonomialMoments μ z J) (p : Poly r) (e : E r) :
    Integrable (fun x => J x * (laurentMon (z x) (-e) * evaluate (z x) p)) μ ∧
    (∫ x, J x * (laurentMon (z x) (-e) * evaluate (z x) p) ∂μ) = (p e : ℂ) := by
  classical
  induction p using AddMonoidAlgebra.induction_on with
  | hM g =>
    change Integrable (fun x => J x * (laurentMon (z x) (-e) * evaluate (z x) (mono g))) μ ∧
      (∫ x, J x * (laurentMon (z x) (-e) * evaluate (z x) (mono g)) ∂μ) =
        ((mono g) e : ℂ)
    simp only [evaluate_mono, ← laurentMon_add]
    refine ⟨h.integrable _,?_⟩
    rw [h.integral, mono, AddMonoidAlgebra.single_apply, add_comm, ← sub_eq_add_neg]
    simp [sub_eq_zero]
  | hadd p q hp hq =>
    simp only [map_add, mul_add, add_coeff, Int.cast_add]
    exact ⟨hp.1.add hq.1, (integral_add hp.1 hq.1).trans (congrArg₂ (· + ·) hp.2 hq.2)⟩
  | hsmul a p hp =>
    have smul : (a • p) e = a * p e := by
      change a • p e = _
      exact smul_eq_mul a (p e)
    have sc (x : Ω) :
        J x * (laurentMon (z x) (-e) * evaluate (z x) (a • p)) =
        (a : ℂ) * (J x * (laurentMon (z x) (-e) * evaluate (z x) p)) := by
      rw [map_smul, zsmul_eq_mul]
      ring
    rw [smul, Int.cast_mul]
    simp only [sc]
    exact ⟨hp.1.const_mul _, (integral_const_mul _ _).trans (congrArg ((a : ℂ) * ·) hp.2)⟩


/-- Coordinates outside the finite list are filled by one, as they never
occur in the integrand. -/
def node (z : Fin (r+1) → ℂˣ) (i : ℕ) : ℂ := if h : i < r + 1 then z ⟨i,h⟩ else 1

theorem laurentMon_basis (y : Fin (r+1) → ℂˣ) (i : ℕ) :
    laurentMon y (basis r i) = node y i := by
  by_cases hi : i < r + 1
  · unfold laurentMon
    rw [Finset.prod_eq_single (⟨i,hi⟩ : Fin (r+1))]
    · simp [basis,node,hi]
    · intro j _ hj
      simp [basis,show i ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · simp
  · simp [laurentMon,basis,node,hi,show ∀ j : Fin (r+1), i ≠ j.val from fun _ => by omega]

theorem evaluate_X (y : Fin (r+1) → ℂˣ) (i : ℕ) :
    evaluate y (X r i) = node y i := by rw [X, evaluate_mono, laurentMon_basis]

theorem evaluate_ratio (y : Fin (r+1) → ℂˣ) (i j : ℕ) :
    evaluate y (ratio r (i,j)) = 1 - node y j / node y i := by
  rw [ratio,map_sub,map_one,evaluate_mono,laurentMon_sub,laurentMon_basis,laurentMon_basis]

private theorem prod_list (f : ℕ → ℂ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.prod_append,ih,
      List.map_singleton,List.prod_singleton,Finset.prod_range_succ]

theorem evaluate_vandermonde_prefix (y : Fin (r+1) → ℂˣ) (m : ℕ) :
    evaluate y (((roots m).map (ratio r)).prod) =
      ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range j, (1 - node y j / node y i) := by
  induction m with
  | zero => simp [roots]
  | succ m ih =>
    have e : roots (m+1) = roots m ++ column m := by simp [roots,List.range_succ]
    rw [e,List.map_append,List.prod_append,map_mul,ih,Finset.prod_range_succ]
    congr 1
    simp only [column,map_list_prod,List.map_map,Function.comp_def,evaluate_ratio,prod_list]

theorem evaluate_powers (y : Fin (r+1) → ℂˣ) (k : ℕ) :
    evaluate y (powers r k) = ∑ i : Fin (r+1), (y i : ℂ) ^ k := by
  have aux (m : ℕ) : ((List.range m).map (fun i => node y i ^ k)).sum =
      ∑ i ∈ Finset.range m, node y i ^ k := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih,
        List.map_singleton,List.sum_singleton,Finset.sum_range_succ]
  simp only [powers,map_list_sum,List.map_map,Function.comp_def,map_pow,evaluate_X]
  rw [aux,Finset.sum_range]
  simp only [node,dif_pos (Fin.isLt _)]

theorem evaluate_cycles (y : Fin (r+1) → ℂˣ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) :
    evaluate y (cycleProduct r n f) =
    ∏ k ∈ Finset.range n, (∑ i : Fin (r+1), (y i : ℂ) ^ (k+1)) ^ f (k+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [cycles_eq,allCycles,map_list_prod,List.map_map,Function.comp_def,
    map_pow,evaluate_powers,prod_list]

/-- Normalized Weyl factor, full cycle powers, and target monomial. -/
def rowIntegrand (row : List ℕ) (n : ℕ) (f : ℕ → ℕ)
    (y : Fin (row.length-1+1) → ℂˣ) : ℂ :=
  (∏ i, (y i : ℂ) ^ (-Character.target row i.val)) *
    ((∏ j ∈ Finset.range (row.length-1+1), ∏ i ∈ Finset.range j, (1 - node y j / node y i)) *
     ∏ k ∈ Finset.range n, (∑ i, (y i : ℂ) ^ (k+1)) ^ f (k+1))

theorem character_extraction (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin (row.length-1+1) → ℂˣ} (h : MonomialMoments μ Z J) :
    Integrable (fun x => J x * rowIntegrand row n f (Z x)) μ ∧
    (∫ x, J x * rowIntegrand row n f (Z x) ∂μ) = (Character.value n row f : ℂ) := by
  let d := row.length - 1
  have e : addr d (Character.target row) (row.getLast?.getD 0) =
      fun i : Fin (d+1) => Character.target row i.val := by
    funext i
    unfold addr
    split
    · next h => rw [h,List.getLast?_eq_getElem?]; rfl
    · rfl
  have eq := value_laurent row n f
  dsimp only at eq
  rw [eq,e]
  have hh := h.extract (normalisedV d * cycleProduct d n f)
    (fun i : Fin (d+1) => Character.target row i.val)
  dsimp only [d] at hh
  simp only [map_mul, normalisedV, evaluate_vandermonde_prefix, evaluate_cycles _ n hn,
    laurentMon, Pi.neg_apply] at hh
  exact hh

theorem character_integral (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin (row.length-1+1) → ℂˣ} (h : MonomialMoments μ Z J) :
    (∫ x, J x * rowIntegrand row n f (Z x) ∂μ) = (Character.value n row f : ℂ) :=
  (character_extraction row n hn f h).2

end Hopkins
