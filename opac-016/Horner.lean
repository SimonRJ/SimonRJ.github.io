import TailTable

/-! Validated sign checking of univariate polynomials with integer
coefficients. The only computation used for the sign oracle is reduction in
the kernel. Intervals may have arbitrarily large endpoints. -/
namespace Horner
abbrev P := List ℤ
variable {F : Type*} [Field F]

def eval (x : F) : P → F
 | [] => 0
 | c::p => c + x * eval x p

def linear (a b : ℤ) (p : P) : P :=
  let rec aux (c : ℤ) : P → P
    | [] => [c]
    | i::is => (c+a*i)::aux (b*i) is
  aux 0 p

def addC (t : ℤ) : P → P
  | [] => [t]
  | c::p => (t+c)::p

def shift (a b : ℤ) : P → P
  | [] => []
  | c::p => addC c (linear a b (shift a b p))

def lower (w : ℤ) : P → ℤ
  | [] => 0
  | c::p => c + min 0 (w * lower w p)

def segment (p : P) (l r : ℤ) : ℕ → Bool
  | 0 => decide (0 ≤ lower (r-l) (shift l 1 p))
  | n+1 => if 0 ≤ lower (r-l) (shift l 1 p) then true
    else segment p l ((l+r)/2) n && segment p ((l+r)/2) r n

def ray (p : P) (a b span : ℤ) : Bool :=
  segment (shift a b p) 0 span 12 &&
    (shift (a+b*span) b p).all (fun c => decide (0 ≤ c))

theorem eval_lin_aux (x : F) (a b c : ℤ) (p : P) :
    eval x (linear.aux a b c p) = c + (a+b*x) * eval x p := by
  induction p generalizing c with
  | nil => simp [linear.aux,eval]
  | cons i is ih =>
    rw [linear.aux,eval,ih,eval]
    push_cast;ring

theorem eval_linear (x : F) (a b : ℤ) (p : P) :
    eval x (linear a b p) = (a+b*x)*eval x p := by simp [linear,eval_lin_aux]

theorem eval_add (x : F) (t : ℤ) (p : P) :
    eval x (addC t p) = t + eval x p := by
  cases p <;> simp [addC,eval,add_assoc]

theorem eval_shift (x : F) (a b : ℤ) (p : P) :
    eval x (shift a b p) = eval (a+b*x) p := by
  induction p with
  | nil => rfl
  | cons t p ih => rw [shift,eval_add,eval_linear,ih,eval]

variable [LinearOrder F] [IsStrictOrderedRing F]
theorem lower_ok (x : F) (w : ℤ) (p : P) (hx : 0 ≤ x) (hw : x ≤ w) :
    (lower w p : F) ≤ eval x p := by
  induction p with
  | nil => simp [eval,lower]
  | cons c p ih =>
    rw [lower,eval,Int.cast_add]
    apply add_le_add_left
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hx)
    rcases le_total (lower w p) 0 with h|h
    · apply le_trans _ (mul_le_mul_of_nonpos_right hw (by exact_mod_cast h))
      exact_mod_cast (min_le_right (0:ℤ) (w * lower w p))
    · apply le_trans _ (mul_nonneg hx (show (0:F) ≤ (lower w p : F) by exact_mod_cast h))
      exact_mod_cast (min_le_left (0:ℤ) (w * lower w p))

theorem local_ok (x : F) (p : P) (l r : ℤ) (hx : (l:F) ≤ x) (hr : x ≤ r)
    (h : 0 ≤ lower (r-l) (shift l 1 p)) : 0 ≤ eval x p := by
  have b : x-l ≤ ((r-l:ℤ):F) := by rw [Int.cast_sub];linarith
  have q := lower_ok _ _ (shift l 1 p) (sub_nonneg.mpr hx) b
  rw [eval_shift,Int.cast_one,one_mul,add_sub_cancel] at q
  exact le_trans (by exact_mod_cast h) q

theorem segment_ok (x : F) (p : P) (l r : ℤ) (n : ℕ)
    (h : segment p l r n = true) (hx : (l:F) ≤ x) (hr : x ≤ r) : 0 ≤ eval x p := by
  induction n generalizing l r with
  | zero => exact local_ok x p l r hx hr (of_decide_eq_true h)
  | succ n ih =>
    rw [segment] at h
    split at h
    · exact local_ok x p l r hx hr (by assumption)
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    rcases le_total x (((l+r)/2:ℤ):F) with u|u
    · exact ih _ _ s hx u
    exact ih _ _ t u hr

theorem eval_nonneg (x : F) (p : P) (hx : 0 ≤ x)
    (h : p.all (fun c => decide (0 ≤ c)) = true) : 0 ≤ eval x p := by
  induction p with
  | nil => exact le_refl _
  | cons c p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

theorem ray_ok (x : F) (p : P) (a b span : ℤ) (h : ray p a b span = true)
    (hx : 0 ≤ x) : 0 ≤ eval (a+b*x) p := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  rcases le_total x (span:F) with z|z
  · rw [← eval_shift]
    exact segment_ok x _ 0 span 12 s (by simpa) z
  have q := eval_nonneg (x-span) _ (sub_nonneg.mpr z) t
  rw [eval_shift, Int.cast_add, Int.cast_mul] at q
  rwa [show (a:F)+b*span+b*(x-span)=(a:F)+b*x by ring] at q

#print axioms segment_ok
#print axioms ray_ok
end Horner
