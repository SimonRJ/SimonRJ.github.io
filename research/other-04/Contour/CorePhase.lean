import Contour.SaddleChart

noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
open scoped ComplexConjugate
namespace Contour
open OPAC038
open Torus Torus.Chart Torus.Spread Torus.Deformation Tilt Tilt.Growth Tilt.Sweep
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Phase
open WindowLaw Pivot Reflection EqualBlock
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {r n u M : ℕ} {row ks : List ℕ}

theorem back_spec (s k i j : ℕ) :
    (j,i) ∈ rootsBack s k ↔ s ≤ i ∧ i < j ∧ j < s+k := by
  constructor
  · exact roots_inside _ _ _
  induction k with
  | zero => omega
  | succ k ih =>
    intro h
    rw [rootsBack,List.mem_append]
    by_cases e : j < s+k
    · exact .inr (ih ⟨h.1,h.2.1,e⟩)
    · exact .inl (List.mem_map.mpr ⟨i-s,List.mem_range.mpr (by omega),
        Prod.ext (by simp;omega) (by simp;omega)⟩)

theorem back_nd (s k : ℕ) : (rootsBack s k).Nodup := by
  induction k with
  | zero => simp [rootsBack]
  | succ k ih =>
    rw [rootsBack,List.nodup_append]
    refine ⟨List.Nodup.map (by intro i j h;simp at h;omega) List.nodup_range,ih,?_⟩
    intro p a b
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
    have c := (roots_inside _ _ _ b).2.2
    exact Nat.lt_irrefl _ c

theorem all_spec (s i j : ℕ) (ks : List ℕ) :
    (j,i) ∈ reverseAll s ks ↔ s ≤ i ∧ i < j ∧ j < s+ks.sum ∧
      slot ks (i-s) = slot ks (j-s) := by
  induction ks generalizing s with
  | nil => simp [reverseAll];omega
  | cons k t ih =>
    rw [reverseAll,List.mem_append,back_spec,ih,List.sum_cons,slot,slot]
    rw [Nat.sub_sub,Nat.sub_sub]
    split_ifs <;> try omega
    simp only [and_false,iff_false];omega

theorem all_nd (s : ℕ) (ks : List ℕ) : (reverseAll s ks).Nodup := by
  induction ks generalizing s with
  | nil => simp [reverseAll]
  | cons k t ih =>
    rw [reverseAll,List.nodup_append]
    refine ⟨back_nd _ _,ih _,?_⟩
    rintro ⟨j,i⟩ a b
    have q := (back_spec _ _ _ _).mp a
    have w := (all_spec _ _ _ _).mp b
    omega

def inside (ks : List ℕ) (p : Pair) := decide (slot ks p.1 = slot ks p.2)

def along (ks : List ℕ) := (roots ks.sum).filter (inside ks)

def across (ks : List ℕ) := (roots ks.sum).filter (fun p => !inside ks p)

theorem pairing (ks : List ℕ) :
    (reverseAll 0 ks).Perm ((along ks).map Prod.swap) := by
  unfold along
  rw [List.perm_ext_iff_of_nodup (all_nd _ _) (List.Nodup.map Prod.swap_injective
    ((roots_nd ks.sum).filter (inside ks)))]
  rintro ⟨j,i⟩
  rw [all_spec,List.mem_map]
  constructor
  · rintro ⟨_,a,b,c⟩
    exact ⟨(i,j),by simp [along,inside,roots_spec,a,show j < ks.sum by omega,
      show slot ks i = slot ks j by simpa using c],rfl⟩
  · rintro ⟨⟨v,w⟩,h,e⟩
    change (w,v) = (j,i) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [along,inside,roots_spec] at h
    simpa using (show v<w ∧ w<ks.sum ∧ slot ks v = slot ks w from ⟨h.1.1,h.1.2,h.2⟩)

theorem split_roots (ks : List ℕ) : (along ks ++ across ks).Perm (roots ks.sum) :=
  List.filter_append_perm _ _

theorem slot_mono (ks : List ℕ) (i j : ℕ) (le : i ≤ j) : slot ks i ≤ slot ks j := by
  induction ks generalizing i j with
  | nil => simp [slot]
  | cons k l ih =>
    rw [slot,slot]
    have := ih (i-k) (j-k) (by omega)
    split_ifs <;> omega

theorem depth_lt (S : Sampling (index u) n M)
    {i j : ℕ} (hi : slot ks i < slot ks j) :
    depth M ks i < depth M ks j := by
  have m : 0 < M := by have := big_M S;omega
  have big : (1:ℝ) < rt M := lt_of_lt_of_le (by norm_num) (rt_le (show 2 ≤ M by have := big_M S;omega))
  unfold depth
  by_cases e : slot ks i = 0
  · rw [e,Saddle.delta,if_pos rfl]
    exact Saddle.radius_pos m (by omega)
  rw [Saddle.delta,Saddle.delta,if_neg e,if_neg (by omega : slot ks j ≠ 0)]
  apply Real.rpow_lt_rpow_of_exponent_lt big
  exact add_lt_add_left (div_lt_div_of_pos_right (by exact_mod_cast hi : (slot ks i:ℝ) < slot ks j) (by positivity)) _

def node (M : ℕ) (ks : List ℕ) (x : T r) (p : Pair) :=
  weyl ((path M ks r).radius x) p x

theorem ratio_eq (M : ℕ) (ks : List ℕ) (x : T r) (i j : Fin r) :
    node M ks x (i,j) = 1 - entry (path M ks r) 1 x j / entry (path M ks r) 1 x i := by
  have e := Spread.inverse (path M ks r) x i
  have v : entry (path M ks r) (-1) x i = (entry (path M ks r) 1 x i)⁻¹ :=
    eq_inv_of_mul_eq_one_left e
  rw [div_eq_inv_mul,← v]
  rfl

theorem inner (M : ℕ) (ks : List ℕ) (x : T r) (i j : Fin r)
    (h : slot ks i = slot ks j) :
    node M ks x (i,j) = 1 - angle x j / angle x i := by
  have e : drift M ks (pivot M ks r) i x = drift M ks (pivot M ks r) j x := by
    rw [drift,drift,displacement,displacement,depth,depth,h]
  rw [ratio_eq,path,forward,forward,e,mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem inv_angle (x : T r) (i : Fin r) : (angle x i)⁻¹ = conj (angle x i) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,angle_norm]
  norm_num

theorem partner (len : ks.sum = r) (M : ℕ) (x : T r) (p : Pair) (h : p ∈ along ks) :
    node M ks x p.swap = conj (node M ks x p) := by
  rcases p with ⟨i,j⟩
  simp only [along,List.mem_filter,roots_spec,inside,decide_eq_true_eq] at h
  let a : Fin r := ⟨i,by omega⟩
  let b : Fin r := ⟨j,by omega⟩
  change node M ks x (b.val,a.val) = conj (node M ks x (a.val,b.val))
  rw [inner M ks x b a h.2.symm,inner M ks x a b h.2]
  simp only [div_eq_mul_inv,inv_angle,map_sub,map_one,map_mul,starRingEnd_self_apply]
  ring

def wall (M : ℕ) (ks : List ℕ) (x : T r) :=
  ‖discriminant ((path M ks r).radius x) (along ks) x‖ ^ 2

theorem disc_eq (len : ks.sum = r) (M : ℕ) (x : T r) :
    discriminant ((path M ks r).radius x) (reverseAll 0 ks) x *
    discriminant ((path M ks r).radius x) (roots r) x =
    (wall M ks x:ℂ) * discriminant ((path M ks r).radius x) (across ks) x := by
  let f := node M ks x
  have a : ((reverseAll 0 ks).map f).prod = conj ((along ks).map f).prod := by
    rw [((pairing ks).map f).prod_eq,List.map_map,map_list_prod,List.map_map]
    exact congrArg List.prod (List.map_congr_left (partner len M x))
  have b := ((split_roots ks).map f).prod_eq
  rw [len,List.map_append,List.prod_append] at b
  change ((reverseAll 0 ks).map f).prod * ((roots r).map f).prod =
    (↑(‖((along ks).map f).prod‖^2):ℂ)*((across ks).map f).prod
  rw [a,← b,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]

def Pos (z : ℂ) : Prop := ∃ a : ℝ, 0 < a ∧ z = a

theorem Pos.one : Pos 1 := ⟨1,by norm_num,by simp⟩

theorem Pos.mul {z w : ℂ} (p : Pos z) (q : Pos w) : Pos (z*w) := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨a*b,by positivity,by simp⟩

theorem Pos.pow {z : ℂ} (p : Pos z) (k : ℤ) : Pos (z^k) := by
  obtain ⟨a,ha,rfl⟩ := p
  exact ⟨a^k,by positivity,by simp⟩

theorem Pos.npow {z : ℂ} (p : Pos z) (k : ℕ) : Pos (z^k) := by
  obtain ⟨a,ha,rfl⟩ := p
  exact ⟨a^k,by positivity,by simp⟩

theorem Pos.prod {α : Type} (l : List α) (f : α → ℂ)
    (h : ∀ i ∈ l, Pos (f i)) : Pos (l.map f).prod := by
  induction l with
  | nil => exact Pos.one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (h i (by simp)).mul (ih (fun a ha => h a (by simp [ha])))

theorem Pos.finprod (f : Fin r → ℂ) (h : ∀ i, Pos (f i)) : Pos (∏ i, f i) := by
  choose a p v using h
  simp_rw [v]
  exact ⟨∏ i, a i,Finset.prod_pos fun i _ => p i,by simp⟩

theorem Pos.finsum (hr : 0 < r) (f : Fin r → ℂ) (h : ∀ i, Pos (f i)) :
    Pos (∑ i, f i) := by
  choose a p v using h
  simp_rw [v]
  exact ⟨∑ i, a i,Finset.sum_pos (fun i _ => p i) ⟨⟨0,hr⟩,mem_univ _⟩,by simp⟩

theorem first_eq (M : ℕ) (ks : List ℕ) (i : Fin r) :
    entry (path M ks r) 1 0 i = (↑(exp (-depth M ks i)):ℂ) := by
  rw [flat_zero,Complex.ofReal_exp,Complex.ofReal_neg]

theorem wave_pos (M : ℕ) (ks : List ℕ) (i : Fin r) (k : ℤ) :
    Pos (wave ((path M ks r).radius 0) i k (0 : T r)) := by
  have p : Pos (entry (path M ks r) 1 0 i) := ⟨_,exp_pos _,first_eq _ _ _⟩
  have v := p.pow k
  simpa [entry,wave] using v

theorem positive_sum (hr : 0 < r) (M : ℕ) (ks : List ℕ) (k : ℤ) :
    Pos (Torus.S ((path M ks r).radius 0) k (0 : T r)) := by
  rw [Spread.sum_form]
  exact Pos.finsum hr _ fun i => wave_pos _ _ _ _

theorem others_pos (hr : 0 < r) (M : ℕ) (ks : List ℕ) (f : ℕ → ℕ) (k : ℕ) :
    Pos (highProduct ((path M ks r).radius 0) f k (0 : T r)) := by
  induction k with
  | zero => exact Pos.one
  | succ k ih => exact ((positive_sum hr M ks _).npow _).mul ih

theorem outer (S : Sampling (index u) n M) (len : ks.sum = r) (p : Pair)
    (h : p ∈ across ks) : Pos (node M ks (0 : T r) p) := by
  rcases p with ⟨i,j⟩
  simp [across,inside,roots_spec] at h
  have z := depth_lt S (lt_of_le_of_ne (slot_mono ks i j h.1.1.le) h.2)
  let a : Fin r := ⟨i,by omega⟩
  let b : Fin r := ⟨j,by omega⟩
  rw [ratio_eq M ks 0 a b,first_eq,first_eq]
  have v : exp (-depth M ks j) < exp (-depth M ks i) := exp_lt_exp.mpr (neg_lt_neg z)
  refine ⟨1-exp (-depth M ks j)/exp (-depth M ks i),?_,?_⟩
  · exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr v)
  · simp [a,b]

def reduced (M n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) (x : T (rank row)) :=
  let ρ := (path M ks (rank row)).radius x
  mon ρ (Character.target row) x * (Torus.S ρ 1 x)^(f 1-1) *
    highProduct ρ f (n-1) x * discriminant ρ (across ks) x

theorem factorization (len : ks.sum = rank row) (M n : ℕ) (f : ℕ → ℕ)
    (x : T (rank row)) :
    density n f row ks (path M ks (rank row)) x = (wall M ks x:ℂ) * reduced M n f row ks x := by
  rw [density,pivot_jac,mul_one,Torus.weight,polynomial,reduced]
  have a := disc_eq len M x
  calc
    _ = mon ((path M ks (rank row)).radius x) (Character.target row) x *
        (Torus.S ((path M ks (rank row)).radius x) 1 x)^(f 1-1) *
        highProduct ((path M ks (rank row)).radius x) f (n-1) x *
        (discriminant ((path M ks (rank row)).radius x) (reverseAll 0 ks) x *
          discriminant ((path M ks (rank row)).radius x) (roots (rank row)) x) := by ring
    _ = _ := by rw [a];ring

theorem real_center (S : Sampling (index u) n M) (len : ks.sum = rank row)
    (hr : 0 < rank row) (f : ℕ → ℕ) : Pos (reduced M n f row ks 0) := by
  refine Pos.mul (Pos.mul (Pos.mul ?_ ((positive_sum hr _ _ _).npow _))
    (others_pos hr _ _ _ _)) ?_
  · apply Pos.finprod
    intro i
    exact wave_pos _ _ i _
  · exact Pos.prod _ _ (outer S len)

theorem high_cont (D : Param r) (f : ℕ → ℕ) (k : ℕ) :
    Continuous (fun x => highProduct (D.radius x) f k x) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ((Sector.size_cont D _).pow _).mul ih

theorem reduced_cont (M n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) :
    Continuous (reduced M n f row ks) := by
  let D := path M ks (rank row)
  exact (((kc D _).mul ((Sector.size_cont D 1).pow _)).mul
    (high_cont D f _)).mul (Sector.disc_cont D _)

theorem wall_cont (M : ℕ) (ks : List ℕ) :
    Continuous (fun x : T r => wall M ks x) :=
  (Sector.disc_cont (path M ks r) (along ks)).norm.pow _

def eps : ℝ := 1/100001

def cone (z : ℂ) := ‖z‖ * cos eps < z.re

theorem cos_eps : cos eps < 1 := by
  have l := Saddle.alpha_bounds.1
  rw [Saddle.alpha,le_div_iff₀ (by positivity)] at l
  have z : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have a := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    (by unfold eps;linarith : eps ≤ π) (by unfold eps;norm_num)
  rwa [cos_zero] at a

theorem cone_of_pos {z : ℂ} (h : Pos z) : cone z := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [cone,Complex.norm_real,Real.norm_of_nonneg hx.le,Complex.ofReal_re]
  exact (mul_lt_mul_of_pos_left cos_eps hx).trans_eq (mul_one _)

def region (M n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) :=
  core (rank row) ∩ {x | cone (reduced M n f row ks x)}

theorem region_open (M n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ) :
    IsOpen (region M n f row ks) := by
  have c := reduced_cont M n f row ks
  exact (core_open _).inter (isOpen_lt (c.norm.mul continuous_const) (Complex.continuous_re.comp c))

open Filter Topology
def ramp (r : ℕ) (t : ℝ) : T r := fun i => ((i.val*t:ℝ) : UnitAddCircle)

theorem ramp_cont (r : ℕ) : Continuous (ramp r) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id')

theorem ramp_zero (r : ℕ) : ramp r 0 = 0 := by
  ext i
  simp [ramp]

theorem ramp_injective {t : ℝ} (p : 0 < t) (q : (r:ℝ)*t < 1) :
    Function.Injective (angle (ramp r t)) := by
  intro i j e
  simp only [angle,fourier_one] at e
  have a := AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0) (Circle.coe_injective e)
  have m (k : Fin r) : (k:ℝ)*t ∈ Set.Ico (0:ℝ) (0+1) :=
    ⟨by positivity, by rw [zero_add];exact
      (mul_lt_mul_of_pos_right (by exact_mod_cast k.isLt : (k.val:ℝ)<r) p).trans q⟩
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (m i) (m j)).mp a
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ p.ne' eq))

theorem wall_pos (len : ks.sum = r) (M : ℕ) (x : T r) (h : Function.Injective (angle x)) :
    0 < wall M ks x := by
  apply pow_pos
  apply norm_pos_iff.mpr
  apply List.prod_ne_zero
  intro bad
  obtain ⟨⟨i,j⟩,hi,v⟩ := List.mem_map.mp bad
  simp only [along,List.mem_filter,roots_spec,inside,decide_eq_true_eq] at hi
  let a : Fin r := ⟨i,by omega⟩
  let b : Fin r := ⟨j,by omega⟩
  change node M ks x (a.val,b.val) = 0 at v
  rw [inner M ks x a b hi.2] at v
  have ne := norm_ne_zero_iff.mp (show ‖angle x a‖ ≠ 0 by rw [angle_norm];norm_num)
  have eq := h ((div_eq_one_iff_eq ne).mp (sub_eq_zero.mp v).symm)
  exact hi.1.1.ne (congrArg Fin.val eq.symm)

theorem perturb {C : Set (T r)} (o : IsOpen C) (z : 0 ∈ C) :
    ∃ x ∈ C, Function.Injective (angle x) := by
  have a : ∀ᶠ t in 𝓝 (0:ℝ), ramp r t ∈ C :=
    (ramp_cont r).continuousAt.eventually (o.eventually_mem (by rw [ramp_zero];exact z))
  have b : ∀ᶠ t in 𝓝 (0:ℝ), (r:ℝ)*t < 1 :=
    (continuous_const.mul continuous_id').continuousAt.eventually
      (eventually_lt_nhds (by simp : (r:ℝ)*0 < 1))
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), t > 0 := self_mem_nhdsWithin
  obtain ⟨t,p,w,v⟩ := (c.and ((a.and b).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,w,ramp_injective p v⟩

variable (M n : ℕ) (f : ℕ → ℕ) (row ks : List ℕ)
def nearCenter :=
  region M n f row ks ∩
    {x | ‖reduced M n f row ks 0‖/2 < ‖reduced M n f row ks x‖}

def patch (b : ℝ) := nearCenter M n f row ks ∩
    {x | b < wall M ks x}

theorem nearCenter_open : IsOpen (nearCenter M n f row ks) :=
  (region_open _ _ _ _ _).inter (isOpen_lt continuous_const (reduced_cont _ _ _ _ _).norm)

theorem patch_open (b : ℝ) : IsOpen (patch M n f row ks b) :=
  (nearCenter_open _ _ _ _ _).inter (isOpen_lt continuous_const (wall_cont M ks))

theorem phase_integral (len : ks.sum = rank row)
    (same : matchesAt (Character.target row) 0 ks) (b : ℝ) :
    volume.real (patch M n f row ks b) * (b * (‖reduced M n f row ks 0‖/2)) ≤
    ∫ x in region M n f row ks, ‖density n f row ks (path M ks (rank row)) x‖ := by
  let D := path M ks (rank row)
  let U := patch M n f row ks b
  let F := fun x => ‖density n f row ks D x‖
  have v : Integrable F := (moments_AB n f row ks D len same).1.norm
  have a : U ⊆ region M n f row ks := fun x hx => hx.1.1
  have w : (∫ x in U, F x) ≤ ∫ x in region M n f row ks, F x :=
    setIntegral_mono_set v.integrableOn (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun _ hx => a hx))
  apply le_trans _ w
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn v.integrableOn
    (patch_open _ _ _ _ _ b).measurableSet
  intro x hx
  unfold F D
  rw [factorization len,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ wall M ks x from sq_nonneg _)]
  exact mul_le_mul hx.2.le hx.1.2.le (by positivity) (sq_nonneg _)

variable {M n row ks}

theorem center_norm (S : Sampling (index u) n M) (len : ks.sum = rank row)
    (hr : 0 < rank row) : 0 < ‖reduced M n f row ks 0‖ := by
  obtain ⟨a,p,e⟩ := real_center S len hr f
  rw [e,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact p

theorem patch_exists (S : Sampling (index u) n M) (len : ks.sum = rank row)
    (hr : 0 < rank row) :
    ∃ b : ℝ, 0 < b ∧ 0 < volume.real (patch M n f row ks b) := by
  have c := center_norm f S len hr
  have o : 0 ∈ nearCenter M n f row ks :=
    ⟨⟨core_zero _,cone_of_pos (real_center S len hr f)⟩,by
      change ‖reduced M n f row ks 0‖/2 < ‖reduced M n f row ks 0‖;linarith⟩
  obtain ⟨x,hx,a⟩ := perturb (nearCenter_open _ _ _ _ _) o
  have v := wall_pos len M x a
  refine ⟨wall M ks x / 2,by positivity,?_⟩
  have b : (patch M n f row ks (wall M ks x/2)).Nonempty :=
    ⟨x,hx,show wall M ks x/2 < wall M ks x by linarith⟩
  exact ENNReal.toReal_pos ((patch_open _ _ _ _ _ _).measure_pos volume b).ne'
    (measure_ne_top _ _)

theorem positive (S : Sampling (index u) n M)
    (len : ks.sum = rank row) (same : matchesAt (Character.target row) 0 ks)
    (hr : 0 < rank row) :
    0 < ∫ x in region M n f row ks, ‖density n f row ks (path M ks (rank row)) x‖ := by
  obtain ⟨b,p,q⟩ := patch_exists f S len hr
  exact lt_of_lt_of_le (mul_pos q (mul_pos p (half_pos (center_norm f S len hr))))
    (phase_integral _ _ _ _ _ len same b)

end Phase

namespace Phase
open WindowLaw EqualBlock Pivot Singletons
variable {u n M : ℕ} {row ks : List ℕ}
local instance circleHaar' : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

end Phase

open WindowLaw Phase Pivot
end Contour

namespace Contour
open OPAC038
namespace TransportPhase
open Torus Torus.Chart Clipped Mollify WindowLaw
variable {r N n : ℕ} {R : ℝ}

end TransportPhase

end Contour
