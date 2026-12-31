import Contour.ShiftAverage
import AllScaleUnique

/-! The fitted rows of the contour argument are exactly the rows of
Section 2, with the same rounding rules at every step. For several colours the
scale is the square root of the number of colours times the degree. -/
noncomputable section
open Real Finset
namespace Contour.Shift
open Tilt Tilt.Growth Tilt.Layout Tilt.Sweep
variable [Setup] {n M : ℕ}

theorem step_scale (e : rt M = √((n:ℕ):ℝ)) (h : 0 ≤ log (rt M)) :
    step M = OPAC038.AllScale.v n := by
  unfold step OPAC038.AllScale.v OPAC038.AllScale.U OPAC038.AllScale.Tn OPAC038.AllScale.M
  rw [← e,rpow_neg h]

theorem goal_scale (e : rt M = √((n:ℕ):ℝ)) : goal M = OPAC038.AllScale.goal gam n := by
  unfold goal OPAC038.AllScale.goal OPAC038.AllScale.c OPAC038.AllScale.M
  rw [← e]
  rfl

theorem index_scale (e : rt M = √((n:ℕ):ℝ)) :
    firstIndex M = OPAC038.AllScale.exponent n := by
  unfold firstIndex firstSize OPAC038.AllScale.exponent OPAC038.AllScale.base
    OPAC038.AllScale.Tn OPAC038.AllScale.M
  rw [← e]

theorem odd_scale (x : ℝ) : nextOdd x = OPAC038.Tilt.Growth.nextOdd x := rfl

theorem second_scale (e : rt M = √((n:ℕ):ℝ)) (h : 0 ≤ log (rt M)) :
    second M = OPAC038.AllScale.B n := by
  unfold second OPAC038.AllScale.B OPAC038.AllScale.N
  rw [step_scale e h,index_scale e,odd_scale]

theorem chain_scale (e : rt M = √((n:ℕ):ℝ)) (h : 0 ≤ log (rt M)) {p : ℕ} {t : List ℕ}
    (g : Tail M p t) : OPAC038.AllScale.Chain gam n p t := by
  induction g with
  | stop p a => exact .stop p (by rw [← goal_scale e]; exact a)
  | more p t a _ ih =>
    rw [step_scale e h] at ih ⊢
    exact .more p t (by rw [← goal_scale e]; exact a) ih

theorem height_scale (e : rt M = √((n:ℕ):ℝ)) (pos : 0 < rt M) (L l R b : ℕ) :
    Saddle.height M L l R b = OPAC038.AllScale.H n L l R b := by
  have d : Saddle.delta M L l = OPAC038.AllScale.depth n L l := by
    unfold Saddle.delta OPAC038.AllScale.depth OPAC038.AllScale.M
    rw [← e]
  have r : Saddle.rawHeight M L l R b = OPAC038.AllScale.ideal n L l R b := by
    unfold Saddle.rawHeight Saddle.centre OPAC038.AllScale.ideal
    rw [d,show OPAC038.AllScale.M n = rt M from e.symm]
    change _ = (rt M/Saddle.alpha * log (1+(b:ℝ)/R)/b - R) / _
    have s := Real.sqrt_pos.2 pos
    have q := Real.sq_sqrt pos.le
    have a := Saddle.alpha_pos
    have c : √(rt M) * (log (1+(b:ℝ)/R)/(Saddle.alpha*(b/√(rt M))) - R/√(rt M)) =
        rt M/Saddle.alpha * log (1+(b:ℝ)/R)/b - R := by
      generalize log (1+(b:ℝ)/R) = y
      by_cases hb : (b:ℝ) = 0
      · rw [hb]
        field_simp
        ring
      · field_simp
        linear_combination (√(rt M)*b*y*Saddle.alpha)*q
    rw [div_mul_eq_mul_div,c]
  unfold Saddle.height OPAC038.AllScale.H
  rw [r]

theorem blocks_scale (e : rt M = √((n:ℕ):ℝ)) (pos : 0 < rt M) (L : ℕ) (t : List ℕ) (l R : ℕ) :
    Saddle.heights M L l R t = OPAC038.AllScale.blocks n L l R t := by
  induction t generalizing l R with
  | nil => rfl
  | cons b xs ih =>
    rw [Saddle.heights,OPAC038.AllScale.blocks,ih,height_scale e pos]

theorem expand_scale (t : List (ℕ × ℕ)) : expand t = OPAC038.Tilt.Layout.expand t := by
  induction t with
  | nil => rfl
  | cons p t ih => rcases p with ⟨m,h⟩; rw [expand,OPAC038.Tilt.Layout.expand,ih]

/-- The rows of Section 2 with the scale of `c * n` and with `n` boxes. -/
def Constructed (c : ℕ) (γ : ℝ) (n : ℕ) (row : List ℕ) : Prop :=
  (OPAC038.AllScale.N (c*n):ℝ) < OPAC038.AllScale.goal γ (c*n) ∧ ∃ t : List ℕ,
    OPAC038.AllScale.Chain γ (c*n) (OPAC038.AllScale.N (c*n)+OPAC038.AllScale.B (c*n)) t ∧
    ∃ x y : ℕ, OPAC038.AllScale.Hfirst (c*n) t ≤ y ∧
      y < OPAC038.AllScale.Hfirst (c*n) t + OPAC038.AllScale.N (c*n) ∧
      row = OPAC038.Fit.shape (OPAC038.AllScale.N (c*n)) (OPAC038.AllScale.B (c*n)) x y
        (OPAC038.Tilt.Layout.expand (OPAC038.AllScale.rest (c*n) t)) ∧ row.sum = n

omit [Setup] in
theorem constructed_one (γ : ℝ) (n : ℕ) (row : List ℕ) :
    Constructed 1 γ n row ↔ OPAC038.AllScale.Constructed γ n row := by
  unfold Constructed OPAC038.AllScale.Constructed
  rw [one_mul]

omit [Setup] in
private theorem correct_unique {x y x' y' N B H : ℕ}
    (cop : N.Coprime B) (hn : 0 < N)
    (l : H ≤ y) (h : y < H+N) (l' : H ≤ y') (h' : y' < H+N)
    (eq : N*x+B*y = N*x'+B*y') : x = x' ∧ y = y' := by
  have d : N ∣ B * (y'-y) := by
    refine ⟨x-x',?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have e : N ∣ B * (y-y') := by
    refine ⟨x'-x,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  have u : y'-y = 0 := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left d) (by omega)
  have v : y-y' = 0 := Nat.eq_zero_of_dvd_of_lt (cop.dvd_of_dvd_mul_left e) (by omega)
  have hy : y = y' := by omega
  subst y'
  exact ⟨Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel eq),rfl⟩

omit [Setup] in
theorem Constructed.unique {c : ℕ} {γ : ℝ} {row row' : List ℕ}
    (h : OPAC038.AllScale.Ready γ (c*n))
    (a : Constructed c γ n row) (b : Constructed c γ n row') : row = row' := by
  obtain ⟨_,t,g,x,y,l,j,rfl,s⟩ := a
  obtain ⟨_,u,k,x',y',l',j',rfl,s'⟩ := b
  have ht := g.unique k
  subst u
  have cop : (OPAC038.AllScale.N (c*n)).Coprime (OPAC038.AllScale.B (c*n)) := by
    have q : Nat.Coprime 2 (OPAC038.AllScale.B (c*n)) :=
      Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (OPAC038.AllScale.B_bounds h).1)
    exact q.pow_left (OPAC038.AllScale.exponent (c*n))
  rw [OPAC038.Fit.shape,List.sum_append,OPAC038.Fit.join,OPAC038.Fit.join] at s s'
  have eq : OPAC038.AllScale.N (c*n)*x+OPAC038.AllScale.B (c*n)*y =
      OPAC038.AllScale.N (c*n)*x'+OPAC038.AllScale.B (c*n)*y' := by omega
  obtain ⟨rfl,rfl⟩ := correct_unique cop
    (by unfold OPAC038.AllScale.N; positivity) l j l' j' eq
  rfl

theorem Sample.constructed (a : Sample) : Constructed col gam a.n a.row := by
  have e : rt a.M = √((col*a.n:ℕ):ℝ) := by
    rw [Nat.cast_mul,← a.S.root,Real.sqrt_sq (rt_nonneg _)]
  have pos : 0 < rt a.M := rt_pos (by have := big_M a.S; omega)
  have hl : 0 ≤ log (rt a.M) :=
    (by norm_num : (0:ℝ) ≤ 10000^3).trans (log_large a.h a.S).1
  have eN : 2^firstIndex a.M = OPAC038.AllScale.N (col*a.n) := by
    rw [index_scale e,OPAC038.AllScale.N]
  have eB := second_scale e hl
  have eH : a.fittedPlan.H = OPAC038.AllScale.Hfirst (col*a.n) a.L := by
    change Saddle.height a.M (a.L.length+1) 1 (Saddle.startBlock a.M) (second a.M) = _
    rw [height_scale e pos,Saddle.startBlock,eN,eB,OPAC038.AllScale.Hfirst]
  refine ⟨?_,a.L,?_,a.x,a.y,?_,?_,?_,a.fit.valid.1⟩
  · have g := (first_bounds (Saddle.initial a.h) a.S).2.2.1
    rw [← goal_scale e,← eN]
    push_cast
    exact g
  · have g := chain_scale e hl a.g.follows
    rwa [eN,eB] at g
  · rw [← eH]; exact a.fit.adjustment.1
  · rw [← eH,← eN]; exact a.fit.adjustment.2
  · change OPAC038.Fit.shape (2^firstIndex a.M) (second a.M) a.x a.y
      (expand (Saddle.heights a.M (a.L.length+1) 2 (Saddle.startBlock a.M+second a.M) a.L)) = _
    rw [blocks_scale e pos,expand_scale,Saddle.startBlock,eN,eB,OPAC038.AllScale.rest]

/-- The later block sizes of Section 2 exist, stop, and keep the rank below
the test used by the contour argument. -/
theorem finish {p : ℕ} (sv : 0 < step M) (v : step M ≤ thin) (pos : 0 < p)
    (safe : (p:ℝ) ≤ (1+thin)*goal M+1) :
    ∃ t, Tail M p t ∧ (∀ i ∈ t, 1 ≤ i) ∧ goal M ≤ (↑(p+t.sum):ℝ) ∧
      (↑(p+t.sum):ℝ) ≤ (1+thin)*goal M+1 := by
  by_cases h : goal M ≤ (p:ℝ)
  · exact ⟨[],.stop p h,by simp,by simpa using h,by simpa using safe⟩
  have h' := lt_of_not_ge h
  let j := ⌈step M*p⌉₊
  have c : 0 < step M*p := by positivity
  have jp : 0 < j := Nat.ceil_pos.mpr c
  have n : (↑(p+j):ℝ) ≤ (1+thin)*goal M+1 := by
    have a := Nat.ceil_lt_add_one c.le
    have b := mul_le_mul v h'.le (Nat.cast_nonneg p) thin_pos.le
    push_cast
    change (j:ℝ) < _ at a
    linarith only [a,b,h']
  obtain ⟨t,a,b,l,w⟩ := finish sv v (by omega : 0 < p+j) n
  refine ⟨j::t,.more _ _ h' a,?_,?_,?_⟩
  · simpa using (show (1 ≤ j ∧ ∀ i ∈ t, 1 ≤ i) from ⟨jp,b⟩)
  · rw [List.sum_cons,← Nat.add_assoc];exact l
  · rw [List.sum_cons,← Nat.add_assoc];exact w
termination_by ⌈goal M⌉₊ - p
decreasing_by
  have q : p < ⌈goal M⌉₊ := Nat.lt_ceil.mpr (lt_of_not_ge h)
  have jp : 0 < ⌈step M*p⌉₊ := Nat.ceil_pos.mpr (by positivity)
  omega

theorem recipe {u : ℕ} (h : onset ≤ u) (S : Sampling (index u) n M) :
    ∃ t, Recipe M t := by
  obtain ⟨sv,v⟩ := step_fine h S
  obtain ⟨_,_,lt,two,_⟩ := first_bounds h S
  have big := big_M S
  have e := (odd_bounds (show 0 < step M * ↑(2^firstIndex M : ℕ) by positivity)).2.1
  have th := thin_pos
  have g0 := goal_nonneg M
  have k : 2 ≤ thin*goal M := two.trans
    (mul_le_mul v lt.le (by positivity) th.le)
  have b : (↑(2^firstIndex M + second M):ℝ) ≤ (1+thin)*goal M+1 := by
    have a := mul_le_mul v lt.le (by positivity) th.le
    push_cast at e ⊢
    rw [second]
    push_cast
    linarith only [e,a,lt]
  obtain ⟨t,a,g,l,q⟩ := finish sv v (by positivity : 0 < 2^firstIndex M + second M) b
  have cap : Cap (2^firstIndex M+second M+t.sum) M := by
    have r : (↑(2^firstIndex M+second M+t.sum):ℝ) ≤ (1+2*thin)*goal M := by
      linarith only [q,k]
    have s := pow_le_pow_left₀ (Nat.cast_nonneg _) r 2
    rw [mul_pow,goal_sq] at s
    refine s.trans ?_
    rw [← mul_assoc,rcap]
    apply mul_le_mul_of_nonneg_right _ (rt_nonneg M)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ Saddle.alpha_pos.le
    have x : thin ≤ slk/10^6 := by
      unfold thin
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith only [slk_pos,gam_lt]
    have y : thin ≤ 1/400 := by linarith only [thin_le]
    have z := gam_pos
    have w := gam_lt
    have f : thin*gam ≤ thin := by nlinarith only [th,w]
    have f' : thin*thin*gam ≤ thin := by
      have := mul_le_mul f y th.le th.le
      nlinarith only [this,th]
    linarith only [f,f',x,slk_pos,show (1+2*thin)^2*gam = gam+4*(thin*gam)+4*(thin*thin*gam) by ring]
  exact ⟨t,a,g,l,cap,cap.nat (by omega)⟩

/-- Every row of Section 2 at a sampled degree occurs. -/
theorem sample_of_row {u : ℕ} {row : List ℕ} (h : Saddle.threshold ≤ u)
    (S : Sampling (index u) n M) (r : OPAC038.AllScale.Ready gam (col*n))
    (hr : Constructed col gam n row) :
    ∃ a : Sample, a.u = u ∧ a.n = n ∧ a.M = M ∧ a.row = row := by
  obtain ⟨L,g⟩ := recipe (Saddle.initial h) S
  obtain ⟨x,y,B⟩ := build S (plan g (Saddle.analyticHeights h S g))
  let a : Sample := ⟨u,n,M,L,h,S,g,x,y,B⟩
  exact ⟨a,rfl,rfl,rfl,Constructed.unique r a.constructed hr⟩

/-- Such rows exist, they are partitions of `n` and their last part is one. -/
theorem row_exists {u : ℕ} (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M) :
    ∃ row : List ℕ, Constructed col gam n row ∧ OPAC038.Reduction.Valid n row ∧
      row.getLast? = some 1 := by
  obtain ⟨L,g⟩ := recipe (Saddle.initial h) S
  obtain ⟨x,y,B⟩ := build S (plan g (Saddle.analyticHeights h S g))
  let a : Sample := ⟨u,n,M,L,h,S,g,x,y,B⟩
  exact ⟨a.row,a.constructed,B.valid,B.last⟩

end Contour.Shift
