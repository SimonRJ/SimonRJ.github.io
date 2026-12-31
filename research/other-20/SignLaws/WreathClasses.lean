import SignLaws.WreathCycles
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Action.End

/-!
# The conjugacy classes of a wreath product

The wreath product of a finite group `G` with the symmetric group consists of the pairs of a
function `Fin n → G` and a permutation. To each cycle belongs the product of the group
elements along the cycle, which is well defined up to conjugacy. Two elements are conjugate
if and only if they have the same number of cycles of each length and each class of `G`, and
all possible numbers occur.
-/
noncomputable section
open Equiv Equiv.Perm Function OPAC038 OPAC038.SignCharacter
open scoped Classical
namespace SignLaws.Wreath

/-- The wreath product of `G` with the symmetric group on `n` letters. -/
abbrev Wr (G : Type) [Group G] (n : ℕ) := (Fin n → G) ⋊[mulAutArrow] Perm (Fin n)

variable {G : Type} [Group G] {n : ℕ}

/-- The group element that is met on the way from `i` to its image. -/
def step (x : Wr G n) (i : Fin n) : G := x.left (x.right i)

theorem step_mul (x y : Wr G n) (i : Fin n) :
    step (x*y) i = step x (y.right i) * step y i := by
  change x.left _ * y.left (x.right⁻¹ (x.right (y.right i))) = _
  rw [Perm.inv_apply_self]
  rfl

theorem step_one (i : Fin n) : step (1 : Wr G n) i = 1 := rfl

theorem right_pow (x : Wr G n) (k : ℕ) : (x^k).right = x.right^k :=
  map_pow (SemidirectProduct.rightHom (φ := mulAutArrow (G:=Perm (Fin n)) (M:=G))) x k

theorem step_add (x : Wr G n) (a b : ℕ) (i : Fin n) :
    step (x^(a+b)) i = step (x^a) ((x.right^b) i) * step (x^b) i := by
  rw [pow_add,step_mul,right_pow]

theorem step_succ (x : Wr G n) (a : ℕ) (i : Fin n) :
    step (x^(a+1)) i = step x ((x.right^a) i) * step (x^a) i := by
  rw [add_comm,step_add,pow_one]

theorem ext_step {x y : Wr G n} (h : x.right = y.right) (e : ∀ i, step x i = step y i) : x = y := by
  apply SemidirectProduct.ext _ h
  funext i
  have := e (x.right⁻¹ i)
  unfold step at this
  rw [← h,Perm.apply_inv_self] at this
  exact this

/-- The class of the product along the cycle through a point. -/
def colour (x : Wr G n) (i : Fin n) : ConjClasses G :=
  ConjClasses.mk (step (x^(len x.right i)) i)

theorem conj_step {x y z : Wr G n} (h : z*x = y*z) (m : ℕ) (i : Fin n) :
    step (y^m) (z.right i) * step z i = step z ((x.right^m) i) * step (x^m) i := by
  have e : z*x^m = y^m*z := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,h,← mul_assoc,← pow_succ]
  rw [← right_pow,← step_mul,← step_mul,e]

theorem conj_len {x y z : Wr G n} (h : z*x = y*z) (i : Fin n) :
    len y.right (z.right i) = len x.right i := by
  have r : ∀ m, (y.right^m) (z.right i) = z.right ((x.right^m) i) := by
    intro m
    have e := congrArg SemidirectProduct.right h
    rw [SemidirectProduct.mul_right,SemidirectProduct.mul_right] at e
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',Perm.mul_apply,ih,← Perm.mul_apply,← e,pow_succ']; rfl
  unfold len
  apply Nat.dvd_antisymm <;> rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  · change _^[_] _ = _
    rw [← iter,r,iter,iterate_minimalPeriod]
  · change _^[_] _ = _
    apply z.right.injective
    rw [← iter,← r,iter,iterate_minimalPeriod]

theorem conj_colour {x y z : Wr G n} (h : z*x = y*z) (i : Fin n) :
    colour y (z.right i) = colour x i := by
  unfold colour
  rw [conj_len h,ConjClasses.mk_eq_mk_iff_isConj]
  have e := conj_step h (len x.right i) i
  rw [show (x.right^(len x.right i)) i = i by rw [iter]; exact iterate_minimalPeriod] at e
  exact (isConj_iff.mpr ⟨step z i,by rw [← e,mul_inv_cancel_right]⟩).symm

theorem colour_same (x : Wr G n) {i j : Fin n} (h : SameCycle x.right i j) :
    colour x i = colour x j := by
  obtain ⟨k,_,hk⟩ := h.exists_pow_eq''
  have c := conj_colour (x:=x) (y:=x) (z:=x^k) (by rw [← pow_succ,← pow_succ']) i
  rw [right_pow,hk.2] at c
  exact c.symm

/-- The number of cycles of length `k` whose product lies in the class `C`. -/
def count (x : Wr G n) (C : ConjClasses G) (k : ℕ) : ℕ :=
  Fintype.card {q : Cyc x.right // size q = k ∧ colour x (base q) = C}

theorem count_points (x : Wr G n) (C : ConjClasses G) (k : ℕ) :
    Fintype.card {i : Fin n // len x.right i = k ∧ colour x i = C} = count x C k * k := by
  have h := point_count (σ:=x.right) (fun q => size q = k ∧ colour x (base q) = C) k
    fun _ h => h.1
  unfold count
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← h]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  beta_reduce
  rw [size_cyc,colour_same x (cyc_eq.mp (cyc_base (cyc x.right i)))]

theorem count_conj {x y : Wr G n} (h : IsConj x y) : count x = count y := by
  obtain ⟨z,hz⟩ := isConj_iff.mp h
  have e : z*x = y*z := by rw [← hz,inv_mul_cancel_right]
  funext C k
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have z (u : Wr G n) : count u C 0 = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun q => (size_pos q.1).ne' q.2.1⟩
    rw [z,z]
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [← count_points,← count_points]
  exact Fintype.card_congr (z.right.subtypeEquiv fun i => by rw [conj_len e,conj_colour e])

section Converse
variable {x y : Wr G n}

theorem step_shift (x : Wr G n) (q : Cyc x.right) (j : ℕ) :
    step (x^(j+size q)) (base q) = step (x^j) (base q) * step (x^(size q)) (base q) := by
  rw [step_add]
  congr 2
  rw [iter]
  exact iterate_minimalPeriod

theorem conj_of_count (h : count x = count y) : IsConj x y := by
  have fib : ∀ c : ConjClasses G × ℕ,
      Nonempty ({q : Cyc x.right // (colour x (base q),size q) = c} ≃
        {q : Cyc y.right // (colour y (base q),size q) = c}) := by
    rintro ⟨C,k⟩
    have c := congrFun (congrFun h C) k
    unfold count at c
    refine ⟨(Equiv.subtypeEquivRight fun q => ?_).trans
      ((Fintype.equivOfCardEq c).trans (Equiv.subtypeEquivRight fun q => ?_))⟩ <;>
    · rw [Prod.mk.injEq]; tauto
  let e : Cyc x.right ≃ Cyc y.right := Equiv.ofFiberEquiv fun c => (fib c).some
  have he (q : Cyc x.right) : (colour y (base (e q)),size (e q)) = (colour x (base q),size q) :=
    Equiv.ofFiberEquiv_map (fun c => (fib c).some) q
  have es (q) : size (e q) = size q := (Prod.mk.inj (he q)).2
  have ec (q) : ∃ r : G, step (y^(size q)) (base (e q)) * r = r * step (x^(size q)) (base q) := by
    have := (Prod.mk.inj (he q)).1
    unfold colour at this
    rw [ConjClasses.mk_eq_mk_iff_isConj] at this
    obtain ⟨r,hr⟩ := isConj_iff.mp this.symm
    refine ⟨r,?_⟩
    have hr' : r * step (x^(size q)) (base q) * r⁻¹ = step (y^(size (e q))) (base (e q)) := hr
    rw [es] at hr'
    rw [← hr',inv_mul_cancel_right]
  choose r hr using ec
  let T : Fin n ≃ Fin n := (points x.right).symm.trans
    ((Equiv.sigmaCongr e fun q => finCongr (es q).symm).trans (points y.right))
  have hT (q : Cyc x.right) (j : ℕ) :
      T ((x.right^j) (base q)) = (y.right^j) (base (e q)) := by
    let a : Fin (size q) := ⟨j % size q,Nat.mod_lt _ (size_pos q)⟩
    have p : (x.right^j) (base q) = points x.right ⟨q,a⟩ :=
      (pow_eq_iff _).mpr (Nat.mod_modEq _ _).symm
    rw [p]
    simp only [T,Equiv.trans_apply,Equiv.symm_apply_apply]
    change (y.right^(j % size q)) (base (e q)) = _
    apply (pow_eq_iff _).mpr
    change _ ≡ _ [MOD size (e q)]
    rw [es]
    exact Nat.mod_modEq _ _
  let W (q : Cyc x.right) (j : ℕ) : G :=
    step (y^j) (base (e q)) * r q * (step (x^j) (base q))⁻¹
  have hW (q) (j m : ℕ) : W q (j+size q*m) = W q j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih,Nat.mul_succ,← add_assoc]
      generalize j+size q*m = l
      have t := step_shift y (e q) l
      rw [es] at t
      simp only [W]
      rw [t,step_shift x q l,mul_assoc (step (y^l) _),hr]
      group
  have hW' (q) (j : ℕ) : W q (j % size q) = W q j := by
    conv_rhs => rw [← Nat.mod_add_div j (size q)]
    rw [hW]
  let Z (i : Fin n) : G := W (cyc x.right i) (pos (σ:=x.right) i)
  have hZ (q) (j : ℕ) : Z ((x.right^j) (base q)) = W q j := by
    simp only [Z]
    have s := pos_spec (σ:=x.right) ((x.right^j) (base q))
    rw [cyc_pow] at s ⊢
    rw [← hW' q j,← hW',show pos (σ:=x.right) ((x.right^j) (base q)) % size q = j % size q from
      (pow_eq_iff _).mp s]
  let z : Wr G n := ⟨fun i => Z (T.symm i),T⟩
  have sz (i) : step z i = Z i := by
    simp only [step,z,Equiv.symm_apply_apply]
  refine isConj_iff.mpr ⟨z,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  have key : ∀ i, T (x.right i) = y.right (T i) ∧
      Z (x.right i) * step x i = step y (T i) * Z i := by
    intro i
    have s := pos_spec (σ:=x.right) i
    generalize cyc x.right i = q at s
    generalize pos (σ:=x.right) i = j at s
    subst s
    have sx (u : Perm (Fin n)) (i : Fin n) : u ((u^j) i) = (u^(j+1)) i := by rw [pow_succ']; rfl
    rw [sx,hT,hT,hZ,hZ,sx]
    refine ⟨rfl,?_⟩
    simp only [W]
    rw [step_succ,step_succ]
    group
  apply ext_step
  · ext i
    exact congrArg Fin.val (key i).1
  · intro i
    rw [step_mul,step_mul,sz,sz]
    exact (key i).2

end Converse

/-! ## All numbers occur -/

theorem count_total (x : Wr G n) [Fintype (ConjClasses G)] (k : ℕ) :
    ∑ C, count x C k = profile x.right k := by
  rw [profile_cycles]
  unfold count
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr ⟨fun p => ⟨p.2.1,p.2.2.1⟩,fun q => ⟨_,⟨q.1,q.2,rfl⟩⟩,
    fun ⟨C,q,a,b⟩ => by subst b; rfl,fun _ => rfl⟩

theorem count_realised [Fintype (ConjClasses G)] {F : ConjClasses G → ℕ → ℕ}
    (hF : Profile n fun k => ∑ C, F C k) : ∃ x : Wr G n, count x = F := by
  obtain ⟨σ,hσ⟩ := realised hF
  have fib (k : ℕ) : Nonempty ({q : Cyc σ // size q = k} ≃ (C : ConjClasses G) × Fin (F C k)) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [← profile_cycles,hσ,Fintype.card_sigma]
    simp only [Fintype.card_fin]
  let e (k) := (fib k).some
  let lab (q : Cyc σ) : ConjClasses G := (e (size q) ⟨q,rfl⟩).1
  let g (C : ConjClasses G) : G := Quotient.out C
  have hg (C) : ConjClasses.mk (g C) = C := Quotient.out_eq C
  let x : Wr G n := ⟨fun i => if i = base (cyc σ i) then g (lab (cyc σ i)) else 1,σ⟩
  have small (q : Cyc σ) (j : ℕ) (hj : j < size q) : step (x^j) (base q) = 1 := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [step_succ,ih (by omega),mul_one]
      have s : x.right ((x.right^j) (base q)) = (σ^(j+1)) (base q) := by rw [pow_succ']; rfl
      unfold step
      rw [s]
      change (if _ = base (cyc σ _) then _ else _) = _
      rw [cyc_pow,if_neg]
      intro h
      have := (pow_eq_iff σ (b:=0)).mp h
      have := Nat.ModEq.eq_of_lt_of_lt this hj (size_pos q)
      omega
  have col (q : Cyc σ) : colour x (base q) = lab q := by
    unfold colour
    change ConjClasses.mk (step (x^(size q)) (base q)) = _
    obtain ⟨j,hj⟩ : ∃ j, size q = j+1 := ⟨size q-1,by have := size_pos q; omega⟩
    rw [hj,step_succ,small q j (by omega),mul_one]
    have s : x.right ((x.right^j) (base q)) = base q := by
      have : x.right ((x.right^j) (base q)) = (σ^(j+1)) (base q) := by rw [pow_succ']; rfl
      rw [this,← hj,iter]
      exact iterate_minimalPeriod
    unfold step
    rw [s]
    change ConjClasses.mk (if _ = base (cyc σ _) then g (lab (cyc σ (base q))) else _) = _
    rw [cyc_base,if_pos rfl,hg]
  refine ⟨x,?_⟩
  funext C k
  unfold count
  change Fintype.card {q : Cyc σ // size q = k ∧ colour x (base q) = C} = _
  have eq : {q : Cyc σ // size q = k ∧ colour x (base q) = C} ≃ Fin (F C k) :=
    calc
      _ ≃ {q : {q : Cyc σ // size q = k} // (e k q).1 = C} :=
        ⟨fun q => ⟨⟨q.1,q.2.1⟩,by obtain ⟨q,rfl,b⟩ := q; rw [col] at b; exact b⟩,
          fun q => ⟨q.1.1,q.1.2,by obtain ⟨⟨q,rfl⟩,b⟩ := q; rw [col]; exact b⟩,
          fun _ => rfl,fun _ => rfl⟩
      _ ≃ {p : (C : ConjClasses G) × Fin (F C k) // p.1 = C} :=
        (e k).subtypeEquiv fun _ => Iff.rfl
      _ ≃ Fin (F C k) := ⟨fun p => p.2 ▸ p.1.2,fun b => ⟨⟨C,b⟩,rfl⟩,
        by rintro ⟨⟨_,b⟩,rfl⟩; rfl,fun _ => rfl⟩
  rw [Fintype.card_congr eq,Fintype.card_fin]

/-- The conjugacy classes of the wreath product are the families of cycle counts. -/
def classes [Fintype (ConjClasses G)] :
    ConjClasses (Wr G n) ≃ {F : ConjClasses G → ℕ → ℕ // Profile n fun k => ∑ C, F C k} := by
  refine Equiv.ofBijective (Quotient.lift (fun x => ⟨count x,?_⟩) fun x y h => ?_) ⟨?_,?_⟩
  · simp only [count_total]
    exact valid _
  · exact Subtype.ext (count_conj h)
  · rintro ⟨x⟩ ⟨y⟩ h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (conj_of_count (Subtype.mk.inj h))
  · rintro ⟨F,hF⟩
    obtain ⟨x,hx⟩ := count_realised hF
    exact ⟨ConjClasses.mk x,Subtype.ext hx⟩

theorem classes_mk [Fintype (ConjClasses G)] (x : Wr G n) :
    (classes (ConjClasses.mk x)).1 = count x := rfl

end SignLaws.Wreath
