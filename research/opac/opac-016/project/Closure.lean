import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace OPAC016
open Finset
abbrev ZSeq := ℤ → ℤ
def Turn (g : ZSeq) : Prop := ∀ a b, a < b → g a < 0 → g b ≤ 0
def diff (g : ZSeq) : ZSeq := fun i => g i - g (i-1)
def TP (f : ZSeq) : Prop :=
  (∀ i, 0 ≤ f i) ∧ ∀ a b i j : ℤ, a < b → i < j →
    f (i-b)*f (j-a) ≤ f (i-a)*f (j-b)
def conv (S : Finset ℤ) (f g : ZSeq) : ZSeq :=
  fun i => ∑ a ∈ S, f (i-a) * g a
def pos (g : ZSeq) : ZSeq := fun a => max (g a) 0
def neg (g : ZSeq) : ZSeq := fun a => max (-g a) 0

theorem splitConv (S : Finset ℤ) (f g : ZSeq) (i : ℤ) :
    conv S f g i = conv S f (pos g) i - conv S f (neg g) i := by
  unfold conv
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← mul_sub]
  have z : g a = pos g a - neg g a := by unfold pos neg; omega
  exact congrArg (fun b => f (i-a)*b) z

theorem preserve (S : Finset ℤ) (f g : ZSeq) (hf : TP f) (hg : Turn g) :
    Turn (conv S f g) := by
  intro i j hij hneg
  by_contra! hpos
  rw [splitConv] at hneg hpos
  have cross : conv S f (pos g) j * conv S f (neg g) i ≤
               conv S f (pos g) i * conv S f (neg g) j := by
    unfold conv
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro a _
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro b _
    by_cases ha : 0 < g a
    · by_cases hb : g b < 0
      · have hab : a < b := by
          rcases lt_trichotomy a b with l|q|r
          · exact l
          · subst b; omega
          · have := hg b a r hb
            omega
        have hn : 0 ≤ pos g a * neg g b := mul_nonneg (le_max_right _ _) (le_max_right _ _)
        have hh := mul_le_mul_of_nonneg_right (hf.2 a b i j hab hij) hn
        linarith only [hh]
      · have : neg g b = 0 := by unfold neg; omega
        simp [this]
    · have : pos g a = 0 := by unfold pos; omega
      simp [this]
  have a : 0 ≤ conv S f (pos g) i :=
    sum_nonneg fun k _ => mul_nonneg (hf.1 _) (le_max_right _ _)
  have b : 0 ≤ conv S f (neg g) j :=
    sum_nonneg fun k _ => mul_nonneg (hf.1 _) (le_max_right _ _)
  have t := mul_lt_mul_of_pos_right (show conv S f (neg g) j < conv S f (pos g) j by omega)
    (show 0 < conv S f (neg g) i by omega)
  have u := mul_le_mul_of_nonneg_left (show conv S f (pos g) i ≤ conv S f (neg g) i by omega) b
  linarith

theorem preserveDiff (S : Finset ℤ) (f g h : ZSeq) (hf : TP f) (hg : Turn (diff g))
    (he : diff h = conv S f (diff g)) : Turn (diff h) := by
  rw [he]
  exact preserve _ _ _ hf hg

#print axioms preserve

/-- A finite interval of positive support, with no internal zeros. -/
def Supported (f : ZSeq) (n : ℤ) : Prop :=
  ∀ i, (0 ≤ i ∧ i ≤ n → 0 < f i) ∧ (i < 0 ∨ n < i → f i = 0)
def LC (f : ZSeq) := ∀ i, f (i-1)*f (i+1) ≤ f i * f i

theorem tp_of_lc {f : ZSeq} {n : ℤ} (h : Supported f n) (lc : LC f) : TP f := by
  have nn : ∀ i, 0 ≤ f i := by
    intro i
    by_cases z : 0 ≤ i ∧ i ≤ n
    · exact ((h i).1 z).le
    rw [(h i).2 (by omega)]
  have inner : ∀ a b, a ≤ b → 0 < f a → 0 < f b → ∀ c, a ≤ c → c ≤ b → 0 < f c := by
    intro a b _ ha hb c h1 h2
    apply (h c).1
    have e := (h a).2
    have d := (h b).2
    omega
  have step : ∀ (k : ℕ) (x : ℤ), f x * f (x+k+2) ≤ f (x+1) * f (x+k+1) := by
    intro k
    induction k with
    | zero =>
      intro x
      simpa [show x+2=x+1+1 by omega] using lc (x+1)
    | succ k ih =>
      intro x
      by_cases z : 0 < f x ∧ 0 < f (x+(k+1:ℕ)+2)
      · have p := inner _ _ (by omega) z.1 z.2 (x+k+1) (by omega) (by omega)
        push_cast at *
        have w := mul_le_mul_of_nonneg_right (ih x) (nn (x+k+1+2))
        have v := mul_le_mul_of_nonneg_left (lc (x+k+2)) (nn x)
        have e := mul_le_mul_of_nonneg_right (ih x) (nn (x+k+2))
        have m := mul_le_mul_of_nonneg_right (lc (x+k+2)) (nn (x+1))
        rw [show x+(k+1:ℤ)+2=x+k+2+1 by omega,show x+(k+1:ℤ)+1=x+k+2 by omega]
        rw [show x+k+2-1=x+k+1 by omega] at m v
        apply le_of_mul_le_mul_right _ (inner _ _ (by omega) z.1 z.2 (x+k+2) (by omega) (by omega))
        rw [show x+k+1+2=x+k+2+1 by omega] at w
        linarith only [w,m]
      · have e : f x = 0 ∨ f (x+(k+1:ℕ)+2) = 0 := by
          have := nn x
          have := nn (x+(k+1:ℕ)+2)
          omega
        rcases e with e|e <;> rw [e] <;> simp <;> exact mul_nonneg (nn _) (nn _)
  have contract : ∀ (k : ℕ) (x y : ℤ), x+k ≤ y-k → f x*f y ≤ f (x+k)*f (y-k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y hxy
      have z := step (y-x-2).toNat x
      rw [show x+((y-x-2).toNat:ℤ)+2=y by omega,
          show x+((y-x-2).toNat:ℤ)+1=y-1 by omega] at z
      have r := ih (x+1) (y-1) (by omega)
      rw [show x+1+k=x+(k+1:ℕ) by omega,show y-1-k=y-(k+1:ℕ) by omega] at r
      exact z.trans r
  refine ⟨nn,?_⟩
  intro a b i j hab hij
  by_cases z : i-a ≤ j-b
  · have w := contract (b-a).toNat (i-b) (j-a) (by omega)
    rwa [show i-b+((b-a).toNat:ℤ)=i-a by omega,show j-a-((b-a).toNat:ℤ)=j-b by omega] at w
  · have w := contract (j-i).toNat (i-b) (j-a) (by omega)
    rwa [show i-b+((j-i).toNat:ℤ)=j-b by omega,show j-a-((j-i).toNat:ℤ)=i-a by omega,mul_comm (f (j-b))] at w
#print axioms tp_of_lc
end OPAC016
