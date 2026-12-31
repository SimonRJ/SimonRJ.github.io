import SignLaws.MasterCluster

/-!
# Several clusters: the exact factorisation

The nodes are averaged over permutations inside each cluster. The average over a list of
clusters splits off its first cluster, a cross product and the average over the rest.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Metric
open scoped ComplexConjugate

/-- A cluster: ratio, cosine, saddle, half the number of rows and gap. -/
structure Part where
  q : ℝ
  u : ℝ
  a : ℂ
  m : ℕ
  g : ℕ

def size : List Part → ℕ
  | [] => 0
  | c::l => 2*c.m + size l

/-- The rows of one cluster. -/
def rowsOf (t : ℕ) (c : Part) : List ℕ := (t+c.g) :: List.replicate (2*c.m-1) t

def tail (t : ℝ → ℕ) : List Part → List ℕ
  | [] => []
  | c::l => rowsOf (t c.q) c ++ tail t l

theorem rowsOf_length (t : ℕ) {c : Part} (h : 0 < c.m) : (rowsOf t c).length = 2*c.m := by
  simp [rowsOf]; omega

theorem tail_length (t : ℝ → ℕ) {l : List Part} (h : ∀ c ∈ l, 0 < c.m) : (tail t l).length = size l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [tail,List.length_append,rowsOf_length _ (h c List.mem_cons_self),
      ih fun d hd => h d (List.mem_cons_of_mem _ hd),size]

variable {a b : ℕ}

def pairPerm (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

theorem pairPerm_left (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin a) :
    pairPerm σ τ (Fin.castAdd b i) = Fin.castAdd b (σ i) := by simp [pairPerm]

theorem pairPerm_right (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (i : Fin b) :
    pairPerm σ τ (Fin.natAdd a i) = Fin.natAdd a (τ i) := by simp [pairPerm]

theorem pairPerm_injective : Function.Injective
    (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => pairPerm p.1 p.2) := by
  rintro ⟨σ,τ⟩ ⟨σ',τ'⟩ h
  have h' (i) : pairPerm σ τ i = pairPerm σ' τ' i := congrFun (congrArg DFunLike.coe h) i
  have h1 : σ = σ' := by
    ext i
    have := h' (Fin.castAdd b i)
    rw [pairPerm_left,pairPerm_left] at this
    simpa [Fin.ext_iff] using this
  have h2 : τ = τ' := by
    ext i
    have := h' (Fin.natAdd a i)
    rw [pairPerm_right,pairPerm_right] at this
    simpa [Fin.ext_iff] using this
  rw [h1,h2]

theorem append_pairPerm (u : Fin a → ℂˣ) (v : Fin b → ℂˣ) (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin b)) : Fin.append u v ∘ pairPerm σ τ = Fin.append (u ∘ σ) (v ∘ τ) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [pairPerm_left,Fin.append_left]
  · simp [pairPerm_right,Fin.append_right]

/-- Permutations inside the clusters. -/
def shuffles : (l : List Part) → Finset (Equiv.Perm (Fin (size l)))
  | [] => {1}
  | c::l => (univ ×ˢ shuffles l).map ⟨fun p => pairPerm p.1 p.2,pairPerm_injective⟩

theorem shuffles_nonempty (l : List Part) : (shuffles l).Nonempty := by
  induction l with
  | nil => exact singleton_nonempty _
  | cons c l ih => exact (univ_nonempty.product ih).map

theorem front_append (Q : Finset (Equiv.Perm (Fin b))) (T T' : List ℕ) (ht : T.length = a)
    (u : Fin a → ℂˣ) (v : Fin b → ℂˣ) :
    front ((univ ×ˢ Q).map ⟨fun p => pairPerm p.1 p.2,pairPerm_injective⟩) (T++T') (Fin.append u v) =
      front univ T u * front Q T' v * crossProduct u v := by
  have cr (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
      crossProduct (u ∘ σ) (v ∘ τ) = crossProduct u v := by
    unfold crossProduct
    rw [← Equiv.prod_comp τ (fun j => ∏ i, (1 - (v j:ℂ)/(u i:ℂ)))]
    refine prod_congr rfl fun j _ => ?_
    exact Equiv.prod_comp σ (fun i => (1 - (v (τ j):ℂ)/(u i:ℂ)))
  unfold front
  rw [card_map,card_product,sum_map,sum_product]
  simp only [Function.Embedding.coeFn_mk,append_pairPerm,targetProduct_append _ _ _ _ ht,
    weylProduct_append,cr]
  have e : ∑ σ : Equiv.Perm (Fin a), ∑ τ ∈ Q, targetProduct T (u ∘ σ) * targetProduct T' (v ∘ τ) *
      (weylProduct (u ∘ σ) * (crossProduct u v * weylProduct (v ∘ τ))) =
      (∑ σ : Equiv.Perm (Fin a), targetProduct T (u ∘ σ) * weylProduct (u ∘ σ)) *
        (∑ τ ∈ Q, targetProduct T' (v ∘ τ) * weylProduct (v ∘ τ)) * crossProduct u v := by
    rw [sum_mul_sum,sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun τ _ => ?_
    ring
  rw [e]; push_cast; rw [mul_inv]; ring

theorem one_row_at {N : ℕ} (hN : 0 < N) (u : Fin N → ℂˣ) (g : ℕ) :
    ∑ σ : Equiv.Perm (Fin N), (((u ∘ σ) ⟨0,hN⟩:ℂ)⁻¹)^g * weylProduct (u ∘ σ) =
      doubleWeyl u * oneRowSchur (fun j => (u j:ℂ)⁻¹) g := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  exact cluster_one_row u g

/-- The average over one cluster. -/
theorem front_cluster (t : ℕ) (c : Part) (hm : 0 < c.m) (u : Fin (2*c.m) → ℂˣ) :
    front univ (rowsOf t c) u = (((2*c.m).factorial:ℂ))⁻¹ * ((∏ j, ((u j:ℂ)^t)⁻¹) * doubleWeyl u *
      oneRowSchur (fun j => (u j:ℂ)⁻¹) c.g) := by
  have pos : 0 < 2*c.m := by omega
  have tgt (w : Fin (2*c.m) → ℂˣ) : targetProduct (rowsOf t c) w =
      (∏ j, ((w j:ℂ)^t)⁻¹) * ((w ⟨0,pos⟩:ℂ)⁻¹)^c.g := by
    unfold targetProduct
    have one (j : Fin (2*c.m)) : (w j:ℂ)^(-Character.target (rowsOf t c) j.val) =
        ((w j:ℂ)^t)⁻¹ * (if j = ⟨0,pos⟩ then ((w j:ℂ)⁻¹)^c.g else 1) := by
      obtain ⟨j,hj⟩ := j
      cases j with
      | zero =>
        simp only [Character.target,rowsOf,List.getElem?_cons_zero,Option.getD_some,if_true]
        rw [Int.ofNat_eq_coe,zpow_neg,zpow_natCast,pow_add,mul_inv,inv_pow]
      | succ j =>
        have : j < 2*c.m-1 := by omega
        have ne : (⟨j+1,hj⟩ : Fin (2*c.m)) ≠ ⟨0,pos⟩ := by simp [Fin.ext_iff]
        simp only [Character.target,rowsOf,List.getElem?_cons_succ,ne,if_false,mul_one]
        rw [List.getElem?_replicate_of_lt this,Option.getD_some,Int.ofNat_eq_coe,zpow_neg,zpow_natCast]
    simp only [one,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  unfold front
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  congr 1
  simp only [tgt]
  have p (σ : Equiv.Perm (Fin (2*c.m))) : ∏ j, (((u ∘ σ) j:ℂ)^t)⁻¹ = ∏ j, ((u j:ℂ)^t)⁻¹ :=
    Equiv.prod_comp σ fun j => ((u j:ℂ)^t)⁻¹
  simp only [p,mul_assoc]
  rw [← mul_sum]
  congr 1
  exact one_row_at pos u c.g

end SignLaws.Master
