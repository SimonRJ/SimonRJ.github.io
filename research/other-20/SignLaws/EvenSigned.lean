import SignLaws.WreathShares

/-!
# Every share of signs for the Weyl groups of type D

The signed permutations with an even number of minus signs form a subgroup of index two. A
class of the whole group is even or odd according to the number of its negative cycles.
Moving a cycle of length one from the positive to the negative side changes the parity and
keeps the permutation, so both parities have the same shares. A class with a cycle of length
one does not split.
-/
noncomputable section
open Filter Topology Real Finset Equiv
open scoped Classical
namespace SignLaws.Wreath
open OPAC038 OPAC038.SignCharacter OPAC038.Limit Colours

/-! ## Moving one part between two colours -/

/-- Move one part of size one from the colour `i` to the colour `j`. -/
def move {c : ℕ} (i j : Fin c) (F : Fin c → (ℕ → ℕ)) (x : Fin c) (k : ℕ) : ℕ :=
  if k = 1 then (if x = i then F x 1 - 1 else if x = j then F x 1 + 1 else F x 1) else F x k

variable {c n : ℕ}

theorem move_tot {i j : Fin c} (h : i ≠ j) {F : Fin c → (ℕ → ℕ)} (one : F i 1 ≠ 0) :
    tot (move i j F) = tot F := by
  funext k
  unfold tot
  by_cases q : k = 1
  · subst q
    have e (x : Fin c) : move i j F x 1 + (if x = i then 1 else 0) = F x 1 + if x = j then 1 else 0 := by
      unfold move
      by_cases a : x = i
      · subst a; simp [h]; omega
      · by_cases b : x = j
        · subst b; simp [a]
        · simp [a,b]
    have s := sum_congr (rfl : (univ : Finset (Fin c)) = univ) fun x _ => e x
    rw [sum_add_distrib,sum_add_distrib] at s
    simpa using s
  · exact sum_congr rfl fun x _ => by unfold move; rw [if_neg q]

theorem tuple_tot {F : Fin c → (ℕ → ℕ)} : F ∈ tuples c n ↔ Profile n (tot F) := mem_tuples

theorem move_mem {i j : Fin c} (h : i ≠ j) {F : Fin c → (ℕ → ℕ)} (one : F i 1 ≠ 0)
    (m : F ∈ tuples c n) : move i j F ∈ tuples c n := by
  rw [tuple_tot,move_tot h one]; exact tuple_tot.mp m

theorem move_inj {i j : Fin c} (h : i ≠ j) {F H : Fin c → (ℕ → ℕ)} (one : F i 1 ≠ 0)
    (one' : H i 1 ≠ 0) (e : move i j F = move i j H) : F = H := by
  funext x k
  have := congrFun (congrFun e x) k
  unfold move at this
  by_cases q : k = 1
  · subst q
    simp only [if_true] at this
    by_cases a : x = i
    · subst a; simp only [if_true] at this; omega
    · by_cases b : x = j
      · subst b; simp only [if_neg a,if_true] at this; omega
      · simpa only [if_neg a,if_neg b] using this
  · simpa only [if_neg q] using this

theorem move_num {i j : Fin c} (h : i ≠ j) (P Q : (Fin c → (ℕ → ℕ)) → Prop)
    (t : ∀ F ∈ tuples c n, F i 1 ≠ 0 → P F → Q (move i j F)) :
    num c n P ≤ num c n Q + num c n (fun F => F i 1 = 0) := by
  have a : num c n P ≤ num c n (fun F => (F i 1 ≠ 0 ∧ P F) ∨ F i 1 = 0) :=
    num_mono fun F _ p => by by_cases z : F i 1 = 0 <;> simp [z,p]
  refine a.trans ((num_or _ _).trans (Nat.add_le_add_right ?_ _))
  rw [num_eq,num_eq]
  refine card_le_card_of_injOn (move i j) (fun F hF => ?_) (fun F hF H hH e => ?_)
  · obtain ⟨m,o,p⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨move_mem h o m,t F m o p⟩
  · exact move_inj h (mem_filter.mp hF).2.1 (mem_filter.mp hH).2.1 e

/-- The number of parts of one colour is even. -/
def Even' (n : ℕ) (j : Fin c) (F : Fin c → (ℕ → ℕ)) : Prop := (∑ k ∈ range (n+1), F j k) % 2 = 0

theorem even_move {i j : Fin c} (h : i ≠ j) (n0 : 0 < n) (F : Fin c → (ℕ → ℕ)) :
    Even' n j (move i j F) ↔ ¬ Even' n j F := by
  have e (k : ℕ) : move i j F j k = F j k + if k = 1 then 1 else 0 := by
    unfold move
    by_cases q : k = 1
    · subst q; simp [h.symm]
    · simp [q]
  unfold Even'
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq' (range (n+1)) 1,if_pos (mem_range.mpr (by omega))]
  omega

/-- Both parities have nearly half of the tuples with a given property of the total. -/
theorem parity_half {i j : Fin c} (h : i ≠ j) (n0 : 0 < n) (B : (ℕ → ℕ) → Prop) :
    num c n (fun F => B (tot F)) ≤
        2 * num c n (fun F => B (tot F) ∧ Even' n j F) + num c n (fun F => F i 1 = 0) ∧
      2 * num c n (fun F => B (tot F) ∧ Even' n j F) ≤
        num c n (fun F => B (tot F)) + num c n (fun F => F i 1 = 0) := by
  have a := move_num (n:=n) h (fun F => B (tot F) ∧ ¬ Even' n j F) (fun F => B (tot F) ∧ Even' n j F)
    (fun F _ o p => ⟨by rw [move_tot h o]; exact p.1,(even_move h n0 F).mpr p.2⟩)
  have b := move_num (n:=n) h (fun F => B (tot F) ∧ Even' n j F) (fun F => B (tot F) ∧ ¬ Even' n j F)
    (fun F _ o p => ⟨by rw [move_tot h o]; exact p.1,fun q => (even_move h n0 F).mp q p.2⟩)
  have s : num c n (fun F => B (tot F)) = num c n (fun F => B (tot F) ∧ Even' n j F) +
      num c n (fun F => B (tot F) ∧ ¬ Even' n j F) := by
    rw [num_eq,num_eq,num_eq]
    have := filter_card_add_filter_neg_card_eq_card
      (s:=(tuples c n).filter (fun F => B (tot F))) (fun F => Even' n j F)
    rw [filter_filter,filter_filter] at this
    exact this.symm
  omega

/-! ## The sign of a class -/

/-- The group of signed permutations. -/
abbrev Signs (n : ℕ) := Wr ℤˣ n

/-- The product of all signs. -/
abbrev prod (n : ℕ) : Signs n →* ℤˣ := sgn (MonoidHom.id ℤˣ) n

/-- The product of the signs along a cycle. -/
def around (x : Signs n) (q : Cyc x.right) : ℤˣ := step (x^(size q)) (base q)

theorem step_prod (x : Signs n) (i : Fin n) (m : ℕ) :
    ∏ a : Fin m, step x ((x.right^(a:ℕ)) i) = step (x^m) i := by
  induction m with
  | zero => simp [step_one]
  | succ m ih => rw [Fin.prod_univ_castSucc,step_succ,mul_comm]; exact congrArg _ ih

theorem prod_around (x : Signs n) : prod n x = ∏ q, around x q := by
  have a : prod n x = ∏ i, step x i := (Equiv.prod_comp x.right (fun i => x.left i)).symm
  rw [a,← Equiv.prod_comp (points x.right) (fun i => step x i),Fintype.prod_sigma]
  exact prod_congr rfl fun q _ => step_prod x (base q) (size q)

theorem size_le (σ : Perm (Fin n)) (q : Cyc σ) : size q ≤ n := by
  have := Fintype.card_le_of_injective (fun a : Fin (size q) => points σ ⟨q,a⟩) (fun a b h => by
    have := (points σ).injective h
    simpa using this)
  simpa using this

instance : Fintype (ConjClasses ℤˣ) :=
  @Fintype.ofFinite _ (Finite.of_surjective _ ConjClasses.mk_surjective)

/-- The colours of the positive and of the negative cycles. -/
abbrev plus : Fin (col ℤˣ) := idx (ConjClasses.mk (1:ℤˣ))
abbrev minus : Fin (col ℤˣ) := idx (ConjClasses.mk (-1:ℤˣ))

theorem mk_eq {u v : ℤˣ} : ConjClasses.mk u = ConjClasses.mk v ↔ u = v := by
  rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff_eq]

theorem plus_minus : plus ≠ minus := by
  intro h
  exact absurd (mk_eq.mp ((Fintype.equivFin _).injective h)) (by decide)

theorem prod_even (x : Signs n) : prod n x = 1 ↔ Even' n minus (tup (ConjClasses.mk x)) := by
  have m : ∑ k ∈ range (n+1), tup (ConjClasses.mk x) minus k =
      (univ.filter fun q => around x q = -1).card := by
    rw [card_eq_sum_card_fiberwise (f:=fun q => size q) (t:=range (n+1))
      (fun q _ => mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (size_le _ q))))]
    refine sum_congr rfl fun k _ => ?_
    rw [tup_idx,classes_mk,count,Fintype.card_subtype,filter_filter]
    refine congrArg _ (filter_congr fun q _ => ?_)
    unfold colour around
    rw [mk_eq]
    exact and_comm
  have p : prod n x = (-1)^(univ.filter fun q => around x q = -1).card := by
    rw [prod_around,← prod_const,prod_filter]
    refine prod_congr rfl fun q _ => ?_
    split_ifs with h
    · exact h
    · exact (Int.units_eq_one_or _).resolve_right h
  unfold Even'
  rw [m,p]
  set N := (univ.filter fun q => around x q = -1).card
  rcases Nat.even_or_odd N with e | e
  · rw [e.neg_one_pow]; simpa using Nat.even_iff.mp e
  · rw [e.neg_one_pow]
    have := Nat.odd_iff.mp e
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega

/-- An element with a fixed point commutes with an odd element. -/
theorem odd_commute (x : Signs n) (h : profile x.right 1 ≠ 0) :
    ∃ s, Commute x s ∧ prod n s ≠ 1 := by
  rw [profile_cycles] at h
  obtain ⟨q,hq⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  let i := base q
  have fix : x.right i = i := len_one.mp hq
  let s : Signs n := SemidirectProduct.inl (Pi.mulSingle i (-1))
  refine ⟨s,?_,?_⟩
  · change x*s = s*x
    apply ext_step
    · rw [SemidirectProduct.mul_right,SemidirectProduct.mul_right]; simp [s]
    · intro j
      rw [step_mul,step_mul]
      have r : s.right = 1 := rfl
      have t (l : Fin n) : step s l = Pi.mulSingle (f:=fun _ => ℤˣ) i (-1) l := rfl
      rw [r,Perm.one_apply,t,t,mul_comm]
      congr 1
      by_cases e : j = i
      · rw [e,fix]
      · rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne (fun z => e (x.right.injective (z.trans fix.symm)))]
  · have : prod n s = ∏ l, Pi.mulSingle (f:=fun _ => ℤˣ) i (-1) l := rfl
    rw [this,Finset.prod_pi_mulSingle' i (-1:ℤˣ) univ]
    simp

/-! ## The classes of the subgroup -/

abbrev Even (n : ℕ) := (prod n).ker

theorem even_low (Q : ConjClasses (Signs n) → Prop) :
    Nat.card {C : ConjClasses (Signs n) // Q C ∧ Even' n minus (tup C)} ≤
      Nat.card {D : ConjClasses (Even n) // Q (IndexTwo.full (prod n) D)} := by
  have ex (C : {C : ConjClasses (Signs n) // Q C ∧ Even' n minus (tup C)}) :
      ∃ D : ConjClasses (Even n), IndexTwo.full (prod n) D = C.1 := by
    obtain ⟨C,_,e⟩ := C
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨ConjClasses.mk ⟨x,(prod_even x).mpr e⟩,rfl⟩
  choose f hf using ex
  refine Nat.card_le_card_of_injective (fun C => ⟨f C,by rw [hf]; exact C.2.1⟩) fun C C' h => ?_
  apply Subtype.ext
  rw [← hf C,← hf C',Subtype.mk.inj h]

theorem even_high : Nat.card (ConjClasses (Even n)) ≤
    Nat.card {C : ConjClasses (Signs n) // Even' n minus (tup C)} +
      2 * Nat.card {C : ConjClasses (Signs n) // tot (tup C) 1 = 0} := by
  let Z (C : ConjClasses (Signs n)) : Prop := tot (tup C) 1 = 0
  have a := IndexTwo.over_le (ε:=prod n) Z
  have b : Nat.card {D : ConjClasses (Even n) // Z (IndexTwo.full (prod n) D)} +
      Nat.card {D : ConjClasses (Even n) // ¬ Z (IndexTwo.full (prod n) D)} =
      Nat.card (ConjClasses (Even n)) :=
    SignLaws.card_compl (fun D : ConjClasses (Even n) => Z (IndexTwo.full (prod n) D))
  have d : Nat.card {D : ConjClasses (Even n) // ¬ Z (IndexTwo.full (prod n) D)} ≤
      Nat.card {C : ConjClasses (Signs n) // Even' n minus (tup C)} := by
    refine Nat.card_le_card_of_injective (fun D => ⟨IndexTwo.full (prod n) D.1,?_⟩) ?_
    · obtain ⟨D,_⟩ := D
      obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective D
      exact (prod_even (x:Signs n)).mp x.2
    · rintro ⟨D,hD⟩ ⟨D',hD'⟩ h
      apply Subtype.ext
      obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective D
      obtain ⟨y,rfl⟩ := ConjClasses.mk_surjective D'
      have h' : ConjClasses.mk (x:Signs n) = ConjClasses.mk (y:Signs n) := Subtype.mk.inj h
      obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h')
      have one : profile (x:Signs n).right 1 ≠ 0 := by
        have : ¬ tot (tup (ConjClasses.mk (x:Signs n))) 1 = 0 := hD
        rwa [tot_tup] at this
      obtain ⟨s,cs,os⟩ := odd_commute _ one
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      by_cases p : prod n g = 1
      · exact isConj_iff.mpr ⟨⟨g,p⟩,Subtype.ext hg⟩
      · have pg := (Int.units_eq_one_or _).resolve_left p
        have ps := (Int.units_eq_one_or _).resolve_left os
        refine isConj_iff.mpr ⟨⟨g*s,by rw [MonoidHom.mem_ker,map_mul,pg,ps]; decide⟩,Subtype.ext ?_⟩
        change g*s*(x:Signs n)*(g*s)⁻¹ = y
        rw [← hg,mul_inv_rev,mul_assoc g s,← cs.eq]
        group
  calc Nat.card (ConjClasses (Even n)) = _ := b.symm
    _ ≤ 2 * Nat.card {C : ConjClasses (Signs n) // Z C} +
        Nat.card {C : ConjClasses (Signs n) // Even' n minus (tup C)} := Nat.add_le_add a d
    _ = _ := Nat.add_comm _ _

theorem even_share {S E K N f z q δ : ℝ} (N0 : 0 < N) (K0 : 0 < K) (S0 : 0 ≤ S) (d0 : 0 < δ)
    (hf : f ≤ δ*N) (hz : z ≤ δ*N) (h1 : q*N ≤ 2*S + f) (h2 : 2*E ≤ N + f) (h3 : K ≤ E + 2*z)
    (q1 : q ≤ 1) : q - 6*δ ≤ S/K := by
  rw [le_div_iff₀ K0]
  rcases le_total (q-6*δ) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h K0.le).trans S0
  · have k : K ≤ (1/2+5/2*δ)*N := by linarith
    refine (mul_le_mul_of_nonneg_left k h).trans ?_
    have a : (q-6*δ)*(1/2+5/2*δ) ≤ (q-δ)/2 := by nlinarith
    have := mul_le_mul_of_nonneg_right a N0.le
    linarith only [this,h1,hf]

/-- Every share of signs for the signed permutations with an even number of minus signs. -/
theorem even_shares {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Even n) V),
      IsSimpleModule (MonoidAlgebra ℂ (Even n)) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (Even n) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses (Even n)) - a| < ε ∧
      (Nat.card {C : ConjClasses (Even n) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses (Even n)) < ε := by
  let δ := ε/28
  have d0 : 0 < δ := by unfold δ; linarith
  have few := ones_few (col_pos ℤˣ) plus
  filter_upwards [colour_rows (col_pos ℤˣ) h0 h1 δ d0,eventually_gt_atTop 0,
    few.eventually (gt_mem_nhds d0)] with n hn n0 fw
  obtain ⟨row,hv,b1,b2⟩ := hn
  have N0 : (0:ℝ) < Growth.coloured (col ℤˣ) n := by
    exact_mod_cast (Growth.coloured_law (col_pos ℤˣ)).positive n
  haveI : Nonempty (ConjClasses (Even n)) := ⟨ConjClasses.mk 1⟩
  have K0 : (0:ℝ) < Nat.card (ConjClasses (Even n)) := by exact_mod_cast Nat.card_pos
  have hf := ((div_lt_iff₀ N0).mp fw).le
  have hz : (num (col ℤˣ) n (fun F => tot F 1 = 0):ℝ) ≤ δ*Growth.coloured (col ℤˣ) n := by
    refine le_trans (Nat.cast_le.mpr (num_mono fun F _ h => ?_)) hf
    exact sum_eq_zero_iff.mp h plus (mem_univ _)
  have all := (parity_half (c:=col ℤˣ) (n:=n) plus_minus n0 (fun _ => True)).2
  have top := even_high (n:=n)
  rw [class_num (Even' n minus),class_num (fun F => tot F 1 = 0)] at top
  have full : num (col ℤˣ) n (fun _ => True) = Growth.coloured (col ℤˣ) n := by
    rw [num_eq,filter_true_of_mem fun _ _ => trivial,tuples_card]
  simp only [true_and] at all
  rw [full] at all
  have q1 (B : (ℕ → ℕ) → Prop) :
      (num (col ℤˣ) n (fun F => B (tot F)):ℝ)/Growth.coloured (col ℤˣ) n ≤ 1 := by
    rw [div_le_one N0]; exact_mod_cast num_all _
  have go (B : (ℕ → ℕ) → Prop) (Q : ConjClasses (Even n) → Prop)
      (hQ : ∀ D, Q D ↔ B (tot (tup (IndexTwo.full (prod n) D)))) :
      (num (col ℤˣ) n (fun F => B (tot F)):ℝ)/Growth.coloured (col ℤˣ) n - 6*δ ≤
        (Nat.card {D // Q D}:ℝ)/Nat.card (ConjClasses (Even n)) := by
    have low := even_low (n:=n) (fun C => B (tot (tup C)))
    rw [class_num (fun F => B (tot F) ∧ Even' n minus F)] at low
    have h := (parity_half (c:=col ℤˣ) (n:=n) plus_minus n0 B).1
    simp_rw [hQ]
    have h' : num (col ℤˣ) n (fun F => B (tot F)) ≤
        2*Nat.card {D : ConjClasses (Even n) // B (tot (tup (IndexTwo.full (prod n) D)))} +
          num (col ℤˣ) n (fun F => F plus 1 = 0) := by omega
    refine even_share (E:=(num (col ℤˣ) n (Even' n minus):ℝ)) N0 K0 (Nat.cast_nonneg _) d0 hf hz ?_
      (by exact_mod_cast all) (by exact_mod_cast top) (q1 B)
    rw [div_mul_cancel₀ _ N0.ne']
    exact_mod_cast h'
  let pr := (proj ℤˣ n).comp (Even n).subtype
  have val (D : ConjClasses (Even n)) : aboveRow pr row D =
      Character.value n row (tot (tup (IndexTwo.full (prod n) D))) := by
    obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective D
    have : IndexTwo.full (prod n) (ConjClasses.mk x) = ConjClasses.mk (x:Signs n) := rfl
    rw [aboveRow_mk,this,tot_tup]; rfl
  have g1 := go (fun f => Character.value n row f < 0) (fun D => aboveRow pr row D < 0)
    (fun D => by beta_reduce; rw [val])
  have g2 := go (fun f => 0 < Character.value n row f) (fun D => 0 < aboveRow pr row D)
    (fun D => by beta_reduce; rw [val])
  exact pulled n0 pr (sgn_surjective (MonoidHom.id ℤˣ) n) hv (δ:=7*δ)
    (by linarith) (by linarith) (by unfold δ; linarith)

end SignLaws.Wreath

namespace SignLaws

/-- Every share of signs for the wreath products. For every finite group `G`, every `a` with
`0 < a < 1`, every `ε > 0` and every large `n` some irreducible complex representation of the
wreath product of `G` with the symmetric group on `n` letters has only real traces, a
negative trace on a share of the classes that differs from `a` by less than `ε`, and the
trace zero on a share less than `ε`. The group of order two gives the Weyl groups of
type B. -/
theorem wreath_rows_open (G : Type) [Group G] [Finite G] (a : ℝ) (h0 : 0 < a) (h1 : a < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) //
          ∀ g, ConjClasses.mk g = C → (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) //
          ∀ g, ConjClasses.mk g = C → LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) < ε :=
  Wreath.wreath_shares G h0 h1 ε hε

/-- The same for the signed permutations whose number of minus signs is even, the Weyl
groups of type D. -/
theorem even_signed_rows_open (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Subgroup ((Fin n → ℤˣ) ⋊[mulAutArrow] Perm (Fin n)),
      (∀ x, x ∈ D ↔ ∏ i, x.left i = 1) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ D V),
      IsSimpleModule (MonoidAlgebra ℂ D) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses D // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses D) - a| < ε ∧
      (Nat.card {C : ConjClasses D // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses D) < ε := by
  refine (Wreath.even_shares h0 h1 ε hε).mono fun n h D hD => ?_
  have e : D = Wreath.Even n := by
    ext x
    rw [hD,MonoidHom.mem_ker]
    rfl
  subst e
  exact h

/-- An interior point near a point of the closed interval. -/
theorem inside_near {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, 0 < b ∧ b < 1 ∧ |b-a| ≤ ε/2 := by
  let δ := min (ε/2) (1/4)
  have d0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have dε : δ ≤ ε/2 := min_le_left _ _
  have d8 : δ ≤ 1/4 := min_le_right _ _
  have l : 0 ≤ (1-2*δ)*a := mul_nonneg (by linarith) h0
  have u : (1-2*δ)*a ≤ (1-2*δ)*1 := mul_le_mul_of_nonneg_left h1 (by linarith)
  refine ⟨(1-2*δ)*a + δ,by linarith,by linarith,?_⟩
  have e : (1-2*δ)*a + δ - a = δ*(1-2*a) := by ring
  rw [e,abs_mul,abs_of_pos d0]
  exact (mul_le_of_le_one_right d0.le (abs_le.mpr ⟨by linarith,by linarith⟩)).trans dε

/-- Every share of signs for the wreath products. For every finite group `G`, every `a`
between `0` and `1`, every `ε > 0` and every large `n` some irreducible complex
representation of the wreath product of `G` with the symmetric group on `n` letters has only
real traces, a negative trace on a share of the classes that differs from `a` by less than
`ε`, and the trace zero on a share less than `ε`. The group of order two gives the Weyl
groups of type B. -/
theorem every_wreath_share (G : Type) [Group G] [Finite G] (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) //
          ∀ g, ConjClasses.mk g = C → (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n)) //
          ∀ g, ConjClasses.mk g = C → LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses ((Fin n → G) ⋊[mulAutArrow] Perm (Fin n))) < ε := by
  obtain ⟨b,b0,b1,ba⟩ := inside_near h0 h1 hε
  refine (wreath_rows_open G b b0 b1 (ε/2) (by positivity)).mono ?_
  rintro n ⟨V,ad,mo,fd,ρ,si,re,x,z⟩
  exact ⟨V,ad,mo,fd,ρ,si,re,(abs_sub_le _ b a).trans_lt (by linarith),z.trans (by linarith)⟩

/-- The same for the signed permutations whose number of minus signs is even, the Weyl
groups of type D. -/
theorem every_even_signed_share (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Subgroup ((Fin n → ℤˣ) ⋊[mulAutArrow] Perm (Fin n)),
      (∀ x, x ∈ D ↔ ∏ i, x.left i = 1) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ D V),
      IsSimpleModule (MonoidAlgebra ℂ D) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses D // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses D) - a| < ε ∧
      (Nat.card {C : ConjClasses D // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses D) < ε := by
  obtain ⟨b,b0,b1,ba⟩ := inside_near h0 h1 hε
  refine (even_signed_rows_open b b0 b1 (ε/2) (by positivity)).mono fun n h D hD => ?_
  obtain ⟨V,ad,mo,fd,ρ,si,re,x,z⟩ := h D hD
  exact ⟨V,ad,mo,fd,ρ,si,re,(abs_sub_le _ b a).trans_lt (by linarith),z.trans (by linarith)⟩

end SignLaws
