import SignLaws.ColourTests
import SignLaws.ColourWindow
import SignLaws.ColourRatio
import SignLaws.ColouredGap
import SignLaws.ColourSupply

/-!
# Almost every tuple passes all tests

The tests of a colour fail with a probability below the power `4097` of the size. An exact total
size has at least a probability of the order of the power `4096`. So the failures are rare among
the tuples of a given total size. The largest multiplicities are bounded with the ratios of the
coloured partition numbers.
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons SignLaws.Growth

variable {N L n m c : ℕ}

/-! ## Failure of a test in a longer range -/

def ext (N : ℕ) (b : Fin m → ℝ) (i : Fin N) : ℝ := if h : i.val < m then b ⟨i,h⟩ else 0

theorem ext_sum (h : m ≤ N) (b : Fin m → ℝ) (g : ℕ → ℝ → ℝ) (g0 : ∀ i, g i 0 = 0) :
    ∑ i : Fin N, g i.val (ext N b i) = ∑ i : Fin m, g i.val (b i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have a : ∑ i : Fin k, g (Fin.natAdd m i).val (ext (m+k) b (Fin.natAdd m i)) = 0 :=
    sum_eq_zero fun i _ => by simp [ext,g0]
  rw [a,add_zero]
  exact sum_congr rfl fun i _ => by simp [ext]

theorem ext_passes {J : Type} [Fintype J] (h : m ≤ N) (b : J → Fin m → ℝ) (f : ℕ → ℕ) :
    passes L (fun j => ext N (b j)) f ↔ passes L b f := by
  unfold passes
  refine forall_congr' fun j => ?_
  have t : test L (ext N (b j)) f = test L (b j) f :=
    ext_sum h (b j) (fun i x => x*fluct (((i+1:ℕ):ℝ)/L) (f (i+1))) (by simp)
  have v : variance (ext N (b j)) = variance (b j) := ext_sum h (b j) (fun _ x => 2*x^2) (by simp)
  rw [t,v]

theorem ext_bound {b : Fin m → ℝ} (h : ∀ i, |b i| ≤ 1/2) (i : Fin N) : |ext N b i| ≤ 1/2 := by
  unfold ext; split_ifs
  · exact h _
  · norm_num

/-- The probability that one of the padded tests fails. -/
theorem fail_prob {ι : Type} [Fintype ι] (h : m ≤ N) (hL : 0 < L) (a : ι → Fin m → ℝ)
    (ha : ∀ j i, |a j i| ≤ 1/2) :
    (∑ x ∈ univ.filter (fun x : Box N => fails L (family (padded a)) (decode x) = true),
      law L x) * ((m:ℝ)+1)^4097 ≤ 1 := by
  have e : univ.filter (fun x : Box N => fails L (family (padded a)) (decode x) = true) =
      univ.filter (fun x : Box N =>
        fails L (fun j => ext N (family (padded a) j)) (decode x) = true) := by
    refine filter_congr fun x _ => ?_
    simp only [fails,decide_eq_true_eq,ext_passes h]
  rw [e]
  have s := sparse_tests (N:=N) hL
    (fun i : Option (Index ι m) => ext N (Option.elim i (fun _ : Fin m => (0:ℝ)) (family a)))
    (by
      rintro (_|j) i
      · exact ext_bound (by intro i; norm_num) i
      · exact ext_bound (legal a ha j) i)
    (fun j => ext N (family (padded a) j))
    (fun j => by
      obtain ⟨i,hi⟩ := covered 4097 a j
      exact ⟨i,congrArg (ext N) hi⟩)
  set A := ∑ x ∈ univ.filter (fun x : Box N =>
    fails L (fun j => ext N (family (padded a) j)) (decode x) = true), law L x
  have nn : 0 ≤ A := sum_nonneg fun _ _ => law_nonneg hL _
  let t := Fintype.card (Index ι m)
  rw [budget,Real.exp_log (by positivity),Fintype.card_option,Nat.cast_add,Nat.cast_one] at s
  have w : ((t:ℝ)+1)*((m:ℝ)+1)^4097 ≤ (Fintype.card (Index (MoreAt ι m 4097) m):ℝ) := by
    have b : (t+1)*(m+1)^4097 ≤ Fintype.card (Index (MoreAt ι m 4097) m) := by
      generalize 4097 = d
      simp only [Index,MoreAt,Fintype.card_sum,Fintype.card_fin]
      unfold t Index
      simp only [Fintype.card_sum,Fintype.card_fin]
      omega
    generalize 4097 = d at b ⊢
    exact_mod_cast b
  have g : ∀ y : ℝ, ((t:ℝ)+1)*y ≤ (Fintype.card (Index (MoreAt ι m 4097) m):ℝ) → 0 ≤ A →
      A*(8000*((Fintype.card (Index (MoreAt ι m 4097) m):ℝ)+1)) ≤ 2*((t:ℝ)+1) → A*y ≤ 1 := by
    intro y w nn s
    have q := mul_le_mul_of_nonneg_left (show 2*(((t:ℝ)+1)*y) ≤
      8000*((Fintype.card (Index (MoreAt ι m 4097) m):ℝ)+1) by
        linarith only [w,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Index (MoreAt ι m 4097) m))]) nn
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*((t:ℝ)+1))
    refine (le_of_eq ?_).trans ((q.trans s).trans_eq (one_mul _).symm)
    ring
  exact g _ w nn s

/-! ## One colour among the tuples -/

theorem wt_sum (hL : 0 < L) (hm : m ≤ N) : ∑ j ∈ range (m+1), wt L N j ≤ 1 := by
  classical
  refine le_trans ?_ (mass_upper hL N)
  have : ∑ j ∈ range (m+1), wt L N j =
      ∑ x ∈ univ.filter (fun x : Box N => deg x ∈ range (m+1)), law L x := by
    rw [← sum_fiberwise_of_maps_to (t:=range (m+1)) (g:=fun x : Box N => deg x)
      (fun x hx => (mem_filter.mp hx).2)]
    refine sum_congr rfl fun j hj => ?_
    rw [← fiber_mass (L:=L) (show j ≤ N by have := mem_range.mp hj; omega),filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h ▸ hj,h⟩,fun h => h.2⟩
  rw [this]
  exact sum_le_univ_sum_of_nonneg (law_nonneg hL)

theorem cwt_nonneg (hL : 0 < L) (c m : ℕ) : 0 ≤ cwt c L N m :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Z_nonneg hL N) _) (exp_pos _).le)

theorem cwt_le (hL : 0 < L) (c : ℕ) : ∀ m, m ≤ N → cwt c L N m ≤ 1 := by
  induction c with
  | zero =>
    intro m _
    unfold cwt coloured
    rw [pow_zero,pow_zero,PowerSeries.coeff_one,one_mul]
    split_ifs with h
    · simp [h]
    · simp
  | succ c ih =>
    intro m hm
    rw [cwt_succ]
    refine le_trans (sum_le_sum fun j _ => ?_) (wt_sum hL hm)
    exact mul_le_of_le_one_right (wt_nonneg hL j) (ih _ (by omega))

/-- All tuples of a total size. -/
abbrev tuples (c n : ℕ) : Finset (Fin c → (ℕ → ℕ)) := families (Fin c) n 0 0

theorem tuples_card (c n : ℕ) : (tuples c n).card = coloured c n := by
  have := families_zero (C:=Fin c) n
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem mem_tuples {F : Fin c → (ℕ → ℕ)} :
    F ∈ tuples c n ↔ Profile n (fun k => ∑ x, F x k) := by
  rw [mem_families]
  exact and_iff_left fun x i hi => absurd hi (Nat.not_lt_zero i)

theorem parts_sum {F : Fin c → (ℕ → ℕ)} (h : F ∈ tuples c n) :
    (∀ i, Profile (weight n (F i)) (F i)) ∧ ∑ i, weight n (F i) = n := by
  have p := mem_tuples.mp h
  refine ⟨fun x => weight_self n _ (sum_eq_zero_iff.mp p.1 x (mem_univ x))
    fun i hi => sum_eq_zero_iff.mp (p.2.1 i hi) x (mem_univ x),?_⟩
  rw [← Growth.weight_sum]; exact p.2.2

theorem count_one (i : Fin (c+1)) (B : (ℕ → ℕ) → Bool) :
    ((tuples (c+1) n).filter (fun F => B (F i) = true)).card ≤
      ∑ m ∈ range (n+1), ((columns m).filter B).length * coloured c (n-m) := by
  classical
  let T (m : ℕ) : Finset (Fin (c+1) → (ℕ → ℕ)) :=
    (((columns m).filter B).toFinset ×ˢ tuples c (n-m)).image fun x => i.insertNth x.1 x.2
  have sub : (tuples (c+1) n).filter (fun F => B (F i) = true) ⊆ (range (n+1)).biUnion T := by
    intro F hF
    obtain ⟨h,b⟩ := mem_filter.mp hF
    obtain ⟨p,s⟩ := parts_sum h
    rw [Fin.sum_univ_succAbove _ i] at s
    refine mem_biUnion.mpr ⟨weight n (F i),mem_range.mpr (by omega),
      mem_image.mpr ⟨(F i,fun j => F (i.succAbove j)),mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(mem_columns _ _).mpr (p i),b⟩)
    · have q := mem_tuples.mp h
      rw [mem_tuples]
      have z (k : ℕ) (hk : k = 0 ∨ n < k) (j : Fin (c+1)) : F j k = 0 := by
        rcases hk with rfl | hk
        · exact sum_eq_zero_iff.mp q.1 j (mem_univ j)
        · exact sum_eq_zero_iff.mp (q.2.1 k hk) j (mem_univ j)
      have w := weight_self n (fun k => ∑ j, F (i.succAbove j) k)
        (sum_eq_zero fun j _ => z 0 (.inl rfl) _) (fun k hk => sum_eq_zero fun j _ => z k (.inr hk) _)
      rw [Growth.weight_sum n (fun j => F (i.succAbove j))] at w
      rwa [show n - weight n (F i) = ∑ j, weight n (F (i.succAbove j)) by omega]
    · funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩ <;> simp
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun m _ => ?_))
  refine card_image_le.trans ?_
  rw [card_product,tuples_card]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

theorem count_law (hL : 0 < L) (hn : n ≤ N) (i : Fin (c+1)) (B : (ℕ → ℕ) → Bool) :
    (((tuples (c+1) n).filter (fun F => B (F i) = true)).card:ℝ) *
      (Z L N^(c+1)*exp (-((n:ℝ)/L))) ≤
      ∑ x ∈ univ.filter (fun x : Box N => B (decode x) = true), law L x := by
  classical
  have q0 : 0 ≤ Z L N^(c+1)*exp (-((n:ℝ)/L)) :=
    mul_nonneg (pow_nonneg (Z_nonneg hL N) _) (exp_pos _).le
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr (count_one (n:=n) i B)) q0
  refine a.trans ?_
  push_cast
  rw [sum_mul]
  have each (m : ℕ) (hm : m ∈ range (n+1)) :
      (((columns m).filter B).length:ℝ)*(coloured c (n-m):ℝ)*(Z L N^(c+1)*exp (-((n:ℝ)/L))) ≤
      ∑ x ∈ univ.filter (fun x : Box N => deg x = m ∧ B (decode x) = true), law L x := by
    have mn : m ≤ n := by have := mem_range.mp hm; omega
    rw [Tilt.fiber L m (mn.trans hn) B]
    have e : (((columns m).filter B).length:ℝ)*(coloured c (n-m):ℝ)*
        (Z L N^(c+1)*exp (-((n:ℝ)/L))) =
        (((columns m).filter B).length:ℝ)*(Z L N*exp (-((m:ℝ)/L)))*cwt c L N (n-m) := by
      unfold cwt
      rw [Nat.cast_sub mn,show -((n:ℝ)/L) = -((m:ℝ)/L)+-(((n:ℝ)-m)/L) by ring,exp_add]
      ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Z_nonneg hL N) (exp_pos _).le)) (cwt_le hL c _ (by omega))
  refine (sum_le_sum each).trans ?_
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => law_nonneg hL _
    obtain ⟨m,-,h⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  · intro a _ b _ ne
    rw [Function.onFun,disjoint_left]
    intro x hx hy
    exact ne ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1)

end SignLaws.Colours
