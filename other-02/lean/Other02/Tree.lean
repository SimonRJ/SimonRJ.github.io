import Other02.Growth

/-!
# A transfer program that the kernel can run

`run n L` lists, for each remaining cost `d < 8`, the numbers `gen L s (dd d)` for all states `s` of
width `n + 1`, stored in ternary trees.  Entries that cannot lead to eight extrema in all are left
out.  The program is written with plain recursors so that the kernel evaluates it quickly.
This file proves that it is correct: `E8 (run n L) = total L n (dd 8)`.
-/

open Finset

set_option linter.unusedVariables false

namespace Miura8
namespace DP

inductive T | nil | leaf (a : Nat) | node (a b c : T)
inductive L | nil | cons (r : Nat) (t : T) (tl : L)
noncomputable def chA0 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r (.leaf x) ih) (fun x y z _ _ _ => .cons r (.node x y z) ih) a) t) es
noncomputable def chA1 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => Nat.rec (motive := fun _ => L) ih (fun r' _ =>
    T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r' (.leaf x) ih) (fun x y z _ _ _ => .cons r' (.node x y z) ih) a) t) r) es
noncomputable def chB0 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r (.leaf x) ih) (fun x y z _ _ _ => .cons r (.node x y z) ih) b) t) es
noncomputable def chB1 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => Nat.rec (motive := fun _ => L) ih (fun r' _ =>
    T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r' (.leaf x) ih) (fun x y z _ _ _ => .cons r' (.node x y z) ih) b) t) r) es
noncomputable def chC0 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r (.leaf x) ih) (fun x y z _ _ _ => .cons r (.node x y z) ih) c) t) es
noncomputable def chC1 (es acc : L) : L :=
  L.rec (motive := fun _ => L) acc (fun r t _ ih => Nat.rec (motive := fun _ => L) ih (fun r' _ =>
    T.rec (motive := fun _ => L) ih (fun _ => ih) (fun a b c _ _ _ => T.rec (motive := fun _ => L) ih (fun x => .cons r' (.leaf x) ih) (fun x y z _ _ _ => .cons r' (.node x y z) ih) c) t) r) es
/-- sum of leaves with r = 0 -/
noncomputable def sum0 (es : L) (acc : Nat) : Nat :=
  L.rec (motive := fun _ => Nat) acc (fun r t _ ih => Nat.rec (motive := fun _ => Nat)
    (T.rec (motive := fun _ => Nat) ih (fun a => Nat.add a ih) (fun _ _ _ _ _ _ => ih) t) (fun _ _ => ih) r) es
noncomputable def sum1 (es : L) (acc : Nat) : Nat :=
  L.rec (motive := fun _ => Nat) acc (fun r t _ ih => Nat.rec (motive := fun _ => Nat) ih (fun r' _ =>
    Nat.rec (motive := fun _ => Nat) (T.rec (motive := fun _ => Nat) ih (fun a => Nat.add a ih) (fun _ _ _ _ _ _ => ih) t) (fun _ _ => ih) r') r) es
def pc (v : Bool) (l r : Option Bool) : Bool :=
  match v with
  | true => (l != some true) && (r != some false)
  | false => (l != some false) && (r != some true)
def lastc (v : Bool) (l r : Option Bool) : Bool := match v with
  | true => (l != some false) && (r != some true)
  | false => (l != some true) && (r != some false)
/-- build a node, evaluating the children -/
noncomputable def mkC (a b c : T) : T :=
  T.rec (motive := fun _ => T) (.node a b .nil) (fun x => .node a b (.leaf x)) (fun x y z _ _ _ => .node a b (.node x y z)) c
noncomputable def mkC0 (c : T) : T :=
  T.rec (motive := fun _ => T) .nil (fun x => .node .nil .nil (.leaf x)) (fun x y z _ _ _ => .node .nil .nil (.node x y z)) c
noncomputable def mk (a b c : T) : T :=
  T.rec (motive := fun _ => T)
    (T.rec (motive := fun _ => T) (mkC0 c) (fun x => mkC .nil (.leaf x) c) (fun x y z _ _ _ => mkC .nil (.node x y z) c) b)
    (fun x' => T.rec (motive := fun _ => T) (mkC (.leaf x') .nil c) (fun x => mkC (.leaf x') (.leaf x) c) (fun x y z _ _ _ => mkC (.leaf x') (.node x y z) c) b)
    (fun x' y' z' _ _ _ => T.rec (motive := fun _ => T) (mkC (.node x' y' z') .nil c) (fun x => mkC (.node x' y' z') (.leaf x) c) (fun x y z _ _ _ => mkC (.node x' y' z') (.node x y z) c) b)
    a
noncomputable def leafN (s : Nat) : T := Nat.rec .nil (fun k _ => .leaf (Nat.succ k)) s
/-- `f` unless both lists are empty -/
noncomputable def run2 (f : L → L → T) (LT LF : L) : T :=
  L.rec (motive := fun _ => T) (L.rec (motive := fun _ => T) .nil (fun r t tl _ => f .nil (.cons r t tl)) LF)
    (fun r t tl _ => f (.cons r t tl) LF) LT
/-- spend one unit of budget -/
noncomputable def spd (f : Nat → L → L → T) (b : Nat) (LT LF : L) : T := Nat.rec .nil (fun b' _ => run2 (f b') LT LF) b
noncomputable def fre (f : Nat → L → L → T) (b : Nat) (LT LF : L) : T := run2 (f b) LT LF
inductive Ctx | t1 | t2 | t3 | f1 | f2 | f3
def sp0 (f : L → L → T) (b : Nat) (LT LF : L) : T := f LT LF
noncomputable def sp1 (f : L → L → T) (b : Nat) (LT LF : L) : T := Nat.rec .nil (fun _ _ => f LT LF) b
abbrev G := Nat → L → L → T
noncomputable def fin11 : L → L → T := fun LT LF => leafN (sum0 LT (sum1 LF 0))
noncomputable def fin00 : L → L → T := fun LT LF => leafN (sum0 LT (sum0 LF 0))
noncomputable def fin10 : L → L → T := fun LT LF => leafN (sum1 LT (sum0 LF 0))
/-- three children from the lists after an up step and after a down step -/
noncomputable def nd3 (su sd : L → L → T) (fl : L → L → T) (uT uF dT dF : L) : T := mk (su uT uF) (sd dT dF) (fl dT dF)
noncomputable def nu3 (su sd : L → L → T) (fl : L → L → T) (uT uF dT dF : L) : T := mk (su uT uF) (sd dT dF) (fl uT uF)
noncomputable def go : Nat → Ctx → G := fun k => Nat.rec (motive := fun _ => Ctx → G)
  (fun c => Ctx.rec (motive := fun _ => G) (sp0 fin11) (sp1 fin00) (sp1 fin11) (sp0 fin10) (sp1 fin00) (sp1 fin10) c)
  (fun _ g c => Ctx.rec (motive := fun _ => G)
    (fun b LT LF => nd3 (fre (g .t1) b) (fre (g .t2) b) (fre (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC1 LF .nil)) (chB1 LF .nil))
    (fun b LT LF => nd3 (spd (g .t1) b) (fre (g .t2) b) (spd (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nd3 (spd (g .t1) b) (fre (g .t2) b) (spd (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC1 LF .nil)) (chB1 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (fre (g .f1) b) (fre (g .t3) b) (chA1 LT .nil) (chA0 LF (chC1 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (spd (g .f1) b) (spd (g .t3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (spd (g .f1) b) (spd (g .t3) b) (chA1 LT .nil) (chA0 LF (chC1 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    c) k
noncomputable def bud (i : Bool) (b : Nat) (k : Nat → T) : T :=
  Bool.rec (k b) (Nat.rec .nil (fun b' _ => k b') b) i
noncomputable def ini : Nat → Nat → Nat → Bool → Option Bool → Option Bool → T
  | 0, b, w, v, l, lx => bud (pc v lx none) b fun _ => bud (lastc v l none) w fun w => Nat.rec (.leaf 1) (fun _ _ => .nil) w
  | k+1, b, w, v, l, lx =>
    let f := fun (x' x v1 : Bool) => bud (pc v lx (some x)) b fun b => bud (lastc v l (some x')) w fun w => ini k b w v1 (some x') (some x)
    mk (f true true v) (f false false v) (f (!v) v (!v))
noncomputable def budN (i : Bool) (b : Nat) (k : Nat → Nat) : Nat :=
  Bool.rec (k b) (Nat.rec 0 (fun b' _ => k b') b) i
/-- total over states with prior (first-row) cost exactly b -/
noncomputable def tot : T → Nat → Bool → Option Bool → Nat
  | .nil, _, _, _ => 0
  | .leaf a, b, v, lx => budN (pc v lx none) b fun b => Nat.rec a (fun _ _ => 0) b
  | .node a b' c, b, v, lx =>
     Nat.add (budN (pc v lx (some true)) b fun b => tot a b v (some true))
      (Nat.add (budN (pc v lx (some false)) b fun b => tot b' b v (some false))
        (budN (pc v lx (some v)) b fun b => tot c b (!v) (some v)))
/-- family of trees for d = 0,1,..: pair (v=T, v=F) -/
inductive P | nil | cons (a b : T) (tl : P)
noncomputable def selT (p : P) : Nat → L := P.rec (fun _ => .nil) (fun a _ _ ih d => T.rec (motive := fun _ => L) (Nat.rec .nil (fun d' _ => ih d') d) (fun x => .cons d (.leaf x) (Nat.rec .nil (fun d' _ => ih d') d)) (fun x y z _ _ _ => .cons d (.node x y z) (Nat.rec .nil (fun d' _ => ih d') d)) a) p
noncomputable def selF (p : P) : Nat → L := P.rec (fun _ => .nil) (fun _ a _ ih d => T.rec (motive := fun _ => L) (Nat.rec .nil (fun d' _ => ih d') d) (fun x => .cons d (.leaf x) (Nat.rec .nil (fun d' _ => ih d') d)) (fun x y z _ _ _ => .cons d (.node x y z) (Nat.rec .nil (fun d' _ => ih d') d)) a) p
noncomputable def consP (a b : T) (p : P) : P :=
  T.rec (motive := fun _ => P) (T.rec (motive := fun _ => P) (.cons .nil .nil p) (fun x => .cons .nil (.leaf x) p) (fun x y z _ _ _ => .cons .nil (.node x y z) p) b)
   (fun _ => .nil) (fun x y z _ _ _ => T.rec (motive := fun _ => P) (.cons (.node x y z) .nil p) (fun _ => .nil) (fun x' y' z' _ _ _ => .cons (.node x y z) (.node x' y' z') p) b) a
/-- trees for d = 8 - b .. , b counting down -/
noncomputable def steps (n : Nat) (p : P) : Nat → Nat → P
  | 0, _ => .nil
  | b+1, d => consP (go n .t3 (b+1) (selT p d) (selF p d)) (go n .f3 (b+1) (selT p d) (selF p d)) (steps n p b (d+1))
noncomputable def inis (n : Nat) : Nat → Nat → P
  | 0, _ => .nil
  | b+1, d => consP (ini n (b+1) d true none none) (ini n (b+1) d false none none) (inis n b (d+1))
noncomputable def run (n : Nat) : Nat → P
  | 0 => inis n 8 0
  | L+1 => steps n (run n L) 8 0
noncomputable def E8 (p : P) : Nat := P.rec (fun _ => 0) (fun a b _ ih k => Nat.add (Nat.add (tot a k true none) (tot b k false none)) (ih (Nat.pred k))) p 8

noncomputable def eqT (a : T) : T → Bool :=
  T.rec (motive := fun _ => T → Bool)
    (fun s => T.rec (motive := fun _ => Bool) true (fun _ => false) (fun _ _ _ _ _ _ => false) s)
    (fun a s => T.rec (motive := fun _ => Bool) false (fun b => Nat.beq a b) (fun _ _ _ _ _ _ => false) s)
    (fun _ _ _ ha hb hc s => T.rec (motive := fun _ => Bool) false (fun _ => false)
      (fun x y z _ _ _ => Bool.rec false (Bool.rec false (hc z) (hb y)) (ha x)) s) a
noncomputable def eqP (a : P) : P → Bool :=
  P.rec (motive := fun _ => P → Bool)
    (fun s => P.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) s)
    (fun a b _ h s => P.rec (motive := fun _ => Bool) false
      (fun x y z _ => Bool.rec false (Bool.rec false (h z) (eqT b y)) (eqT a x)) s) a

lemma eqT_sound : ∀ a b : T, eqT a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> first | rfl | (simp [eqT] at h)
  | leaf a =>
    intro b h
    cases b with
    | leaf b => exact congrArg T.leaf (Nat.eq_of_beq_eq_true h)
    | nil => simp [eqT] at h
    | node => simp [eqT] at h
  | node a b c ha hb hc =>
    intro s h
    cases s with
    | nil => simp [eqT] at h
    | leaf => simp [eqT] at h
    | node x y z =>
      have h' : (Bool.rec false (Bool.rec false (eqT c z) (eqT b y)) (eqT a x) : Bool) = true := h
      cases h1 : eqT a x <;> cases h2 : eqT b y <;> rw [h1, h2] at h' <;>
        first | exact Bool.noConfusion h' | skip
      rw [ha x h1, hb y h2, hc z h']

lemma eqP_sound : ∀ a b : P, eqP a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> first | rfl | (simp [eqP] at h)
  | cons a b p ih =>
    intro s h
    cases s with
    | nil => simp [eqP] at h
    | cons x y z =>
      have h' : (Bool.rec false (Bool.rec false (eqP p z) (eqT b y)) (eqT a x) : Bool) = true := h
      cases h1 : eqT a x <;> cases h2 : eqT b y <;> rw [h1, h2] at h' <;>
        first | exact Bool.noConfusion h' | skip
      rw [eqT_sound a x h1, eqT_sound b y h2, ih z h']

/-! ### Meaning of the trees -/

/-- entry of a tree at a move list -/
def look : T → List Mv → ℕ
  | .leaf a, [] => a
  | .node a _ _, Mv.su :: t => look a t
  | .node _ b _, Mv.sd :: t => look b t
  | .node _ _ c, Mv.fl :: t => look c t
  | _, _ => 0

@[simp] lemma look_nil (t : List Mv) : look .nil t = 0 := by cases t <;> rfl
@[simp] lemma look_leaf_cons (a : ℕ) (m : Mv) (t : List Mv) : look (.leaf a) (m :: t) = 0 := rfl

def cA : T → T | .node a _ _ => a | _ => .nil
def cB : T → T | .node _ b _ => b | _ => .nil
def cC : T → T | .node _ _ c => c | _ => .nil

lemma look_su (T : T) (t : List Mv) : look T (Mv.su :: t) = look (cA T) t := by cases T <;> simp [cA, look]
lemma look_sd (T : T) (t : List Mv) : look T (Mv.sd :: t) = look (cB T) t := by cases T <;> simp [cB, look]
lemma look_fl (T : T) (t : List Mv) : look T (Mv.fl :: t) = look (cC T) t := by cases T <;> simp [cC, look]

/-- a sum over the entries of a list -/
def sumL (g : ℕ → T → ℕ) : L → ℕ
  | .nil => 0
  | .cons r t tl => g r t + sumL g tl

lemma sumL_add (g h : ℕ → T → ℕ) : ∀ es, sumL (fun r t => g r t + h r t) es = sumL g es + sumL h es
  | .nil => rfl
  | .cons r t tl => by simp only [sumL, sumL_add g h tl]; ring

lemma sumL_congr {g h : ℕ → T → ℕ} (H : ∀ r t, g r t = h r t) (es : L) : sumL g es = sumL h es := by
  have : g = h := by funext r t; exact H r t
  rw [this]

lemma sumL_zero : ∀ es, sumL (fun _ _ => 0) es = 0
  | .nil => rfl
  | .cons r t tl => by simp [sumL, sumL_zero tl]

/-- spend one unit of cost -/
def dec (g : ℕ → T → ℕ) : ℕ → T → ℕ
  | 0, _ => 0
  | r + 1, t => g r t

section lists
variable (g : ℕ → T → ℕ) (hg : ∀ r, g r .nil = 0)
include hg

lemma sumL_chA0 (acc : L) : ∀ es, sumL g (chA0 es acc) = sumL (fun r t => g r (cA t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons r t tl => by
    have ih := sumL_chA0 acc tl
    cases t with
    | nil => change sumL g (chA0 tl acc) = _; simp [sumL, cA, hg, ih]
    | leaf x => change sumL g (chA0 tl acc) = _; simp [sumL, cA, hg, ih]
    | node a b c =>
      cases a with
      | nil => change sumL g (chA0 tl acc) = _; simp [sumL, cA, hg, ih]
      | leaf x => change g r (.leaf x) + sumL g (chA0 tl acc) = _; simp [sumL, cA, ih]; ring
      | node x y z => change g r (.node x y z) + sumL g (chA0 tl acc) = _; simp [sumL, cA, ih]; ring

lemma sumL_chA1 (acc : L) : ∀ es, sumL g (chA1 es acc) = sumL (dec fun r t => g r (cA t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons 0 t tl => by
    have ih := sumL_chA1 acc tl
    change sumL g (chA1 tl acc) = _; simp [sumL, dec, ih]
  | .cons (r + 1) t tl => by
    have ih := sumL_chA1 acc tl
    cases t with
    | nil => change sumL g (chA1 tl acc) = _; simp [sumL, cA, hg, ih, dec]
    | leaf x => change sumL g (chA1 tl acc) = _; simp [sumL, cA, hg, ih, dec]
    | node a b c =>
      cases a with
      | nil => change sumL g (chA1 tl acc) = _; simp [sumL, cA, hg, ih, dec]
      | leaf x => change g r (.leaf x) + sumL g (chA1 tl acc) = _; simp [sumL, cA, ih, dec]; ring
      | node x y z => change g r (.node x y z) + sumL g (chA1 tl acc) = _; simp [sumL, cA, ih, dec]; ring

lemma sumL_chB0 (acc : L) : ∀ es, sumL g (chB0 es acc) = sumL (fun r t => g r (cB t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons r t tl => by
    have ih := sumL_chB0 acc tl
    cases t with
    | nil => change sumL g (chB0 tl acc) = _; simp [sumL, cB, hg, ih]
    | leaf x => change sumL g (chB0 tl acc) = _; simp [sumL, cB, hg, ih]
    | node a b c =>
      cases b with
      | nil => change sumL g (chB0 tl acc) = _; simp [sumL, cB, hg, ih]
      | leaf x => change g r (.leaf x) + sumL g (chB0 tl acc) = _; simp [sumL, cB, ih]; ring
      | node x y z => change g r (.node x y z) + sumL g (chB0 tl acc) = _; simp [sumL, cB, ih]; ring

lemma sumL_chB1 (acc : L) : ∀ es, sumL g (chB1 es acc) = sumL (dec fun r t => g r (cB t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons 0 t tl => by
    have ih := sumL_chB1 acc tl
    change sumL g (chB1 tl acc) = _; simp [sumL, dec, ih]
  | .cons (r + 1) t tl => by
    have ih := sumL_chB1 acc tl
    cases t with
    | nil => change sumL g (chB1 tl acc) = _; simp [sumL, cB, hg, ih, dec]
    | leaf x => change sumL g (chB1 tl acc) = _; simp [sumL, cB, hg, ih, dec]
    | node a b c =>
      cases b with
      | nil => change sumL g (chB1 tl acc) = _; simp [sumL, cB, hg, ih, dec]
      | leaf x => change g r (.leaf x) + sumL g (chB1 tl acc) = _; simp [sumL, cB, ih, dec]; ring
      | node x y z => change g r (.node x y z) + sumL g (chB1 tl acc) = _; simp [sumL, cB, ih, dec]; ring

lemma sumL_chC0 (acc : L) : ∀ es, sumL g (chC0 es acc) = sumL (fun r t => g r (cC t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons r t tl => by
    have ih := sumL_chC0 acc tl
    cases t with
    | nil => change sumL g (chC0 tl acc) = _; simp [sumL, cC, hg, ih]
    | leaf x => change sumL g (chC0 tl acc) = _; simp [sumL, cC, hg, ih]
    | node a b c =>
      cases c with
      | nil => change sumL g (chC0 tl acc) = _; simp [sumL, cC, hg, ih]
      | leaf x => change g r (.leaf x) + sumL g (chC0 tl acc) = _; simp [sumL, cC, ih]; ring
      | node x y z => change g r (.node x y z) + sumL g (chC0 tl acc) = _; simp [sumL, cC, ih]; ring

lemma sumL_chC1 (acc : L) : ∀ es, sumL g (chC1 es acc) = sumL (dec fun r t => g r (cC t)) es + sumL g acc
  | .nil => by simp [sumL]; rfl
  | .cons 0 t tl => by
    have ih := sumL_chC1 acc tl
    change sumL g (chC1 tl acc) = _; simp [sumL, dec, ih]
  | .cons (r + 1) t tl => by
    have ih := sumL_chC1 acc tl
    cases t with
    | nil => change sumL g (chC1 tl acc) = _; simp [sumL, cC, hg, ih, dec]
    | leaf x => change sumL g (chC1 tl acc) = _; simp [sumL, cC, hg, ih, dec]
    | node a b c =>
      cases c with
      | nil => change sumL g (chC1 tl acc) = _; simp [sumL, cC, hg, ih, dec]
      | leaf x => change g r (.leaf x) + sumL g (chC1 tl acc) = _; simp [sumL, cC, ih, dec]; ring
      | node x y z => change g r (.node x y z) + sumL g (chC1 tl acc) = _; simp [sumL, cC, ih, dec]; ring

end lists

lemma sumL_sum0 (acc : ℕ) : ∀ es, sum0 es acc = sumL (fun r t => if r = 0 then look t [] else 0) es + acc
  | .nil => by simp [sumL]; rfl
  | .cons (r + 1) t tl => by
    have ih := sumL_sum0 acc tl
    change sum0 tl acc = _; simp [sumL, ih]
  | .cons 0 t tl => by
    have ih := sumL_sum0 acc tl
    cases t with
    | nil => change sum0 tl acc = _; simp [sumL, ih]
    | leaf x => change x + sum0 tl acc = _; simp [sumL, ih, look]; ring
    | node a b c => change sum0 tl acc = _; simp [sumL, ih, look]

lemma sumL_sum1 (acc : ℕ) : ∀ es, sum1 es acc = sumL (fun r t => if r = 1 then look t [] else 0) es + acc
  | .nil => by simp [sumL]; rfl
  | .cons 0 t tl => by
    have ih := sumL_sum1 acc tl
    change sum1 tl acc = _; simp [sumL, ih]
  | .cons (r + 2) t tl => by
    have ih := sumL_sum1 acc tl
    change sum1 tl acc = _; simp [sumL, ih]
  | .cons 1 t tl => by
    have ih := sumL_sum1 acc tl
    cases t with
    | nil => change sum1 tl acc = _; simp [sumL, ih]
    | leaf x => change x + sum1 tl acc = _; simp [sumL, ih, look]; ring
    | node a b c => change sum1 tl acc = _; simp [sumL, ih, look]

lemma look_leafN (s : ℕ) : look (leafN s) [] = s := by cases s <;> rfl

lemma look_mk (a b c : T) (m : Mv) (t : List Mv) : look (mk a b c) (m :: t) = look (.node a b c) (m :: t) := by
  cases a <;> cases b <;> cases c <;> first | rfl | (cases m <;> simp [mk, mkC0, look])

/-! ### Correctness of one step -/

/-- contribution of a tree with remaining cost `r` -/
def val (v : Bool) (l : Option Bool) (v' : Bool) (t : List Mv) (r : ℕ) (T : T) : ℕ :=
  ((tr v l v' t).map fun e => if e.1 + e.2.1 = r then look T e.2.2 else 0).sum

lemma val_nil (v : Bool) (l : Option Bool) (v' : Bool) (t : List Mv) (r : ℕ) :
    val v l v' t r .nil = 0 := by
  unfold val; simp

lemma list_sum_zero {ι : Type*} (l : List ι) (f : ι → ℕ) (h : ∀ i ∈ l, f i = 0) : (l.map f).sum = 0 := by
  apply List.sum_eq_zero; intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact h i hi

/-- the child for a straight move with horizontal step `x` -/
def cX (x : Bool) : T → T := bif x then cA else cB

lemma val_cons (v : Bool) (l : Option Bool) (v' : Bool) (m : Mv) (t : List Mv) (r : ℕ) (T : T) :
    val v l v' (m :: t) r T =
      (if mcell v v' l (some (m.x v)) ≤ r then val (m.vn v) (some (m.x v)) v' t
        (r - mcell v v' l (some (m.x v))) (cX (m.x v) T) else 0) +
      if v' = m.x v then (if mcell v v' l (some (m.x v)) ≤ r then val (m.vn v) (some (m.x v)) (!v') t
        (r - mcell v v' l (some (m.x v))) (cC T) else 0) else 0 := by
  unfold val
  rw [tr, List.map_append, List.sum_append, List.map_map]
  congr 1
  · split_ifs with h
    · congr 1; apply List.map_congr_left; intro e _
      have : look T (Mv.st (m.x v) :: e.2.2) = look (cX (m.x v) T) e.2.2 := by
        cases m.x v <;> [exact look_sd _ _; exact look_su _ _]
      simp only [Function.comp, this, mcell] at h ⊢
      congr 1; apply propext; omega
    · apply list_sum_zero; intro e _
      simp only [Function.comp, mcell] at h ⊢
      rw [if_neg]; omega
  · split_ifs with h1 h
    · rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
      simp only [Function.comp, look_fl, mcell] at h ⊢
      congr 1; apply propext; omega
    · rw [List.map_map]; apply list_sum_zero; intro e _
      simp only [Function.comp, mcell] at h ⊢
      rw [if_neg]; omega
    · rfl

/-- the three data of a context: vertical step, left step, left step of the previous row -/
def Ctx.v : Ctx → Bool | .t1 | .t2 | .t3 => true | _ => false
def Ctx.l : Ctx → Bool | .t1 | .t3 | .f2 => true | _ => false
def Ctx.lx : Ctx → Bool | .t1 | .f2 | .f3 => true | _ => false

/-- value of a pair of lists at a move list -/
def V (v : Bool) (l : Option Bool) (t : List Mv) (LT LF : L) : ℕ :=
  sumL (val v l true t) LT + sumL (val v l false t) LF

lemma look_run2 (f : L → L → T) (LT LF : L) (t : List Mv) (h : look (f .nil .nil) t = 0) :
    look (run2 f LT LF) t = look (f LT LF) t := by
  cases LT <;> cases LF <;> first | rfl | exact h.symm

/-- specification of `go` with context `c` -/
def Spec (k : ℕ) (c : Ctx) (g : G) : Prop := ∀ (b : ℕ) (LT LF : L) (t : List Mv), t.length = k →
  look (g b LT LF) t = if fc c.v (some c.lx) t ≤ b then V c.v (some c.l) t LT LF else 0

lemma Spec.fre {k : ℕ} {c : Ctx} {g : G} (h : Spec k c g) (b : ℕ) (LT LF : L) (t : List Mv)
    (ht : t.length = k) : look (DP.fre g b LT LF) t =
      if fc c.v (some c.lx) t ≤ b then V c.v (some c.l) t LT LF else 0 := by
  rw [DP.fre, look_run2, h b LT LF t ht]
  rw [h b _ _ t ht]; simp [V, sumL]

lemma Spec.spd {k : ℕ} {c : Ctx} {g : G} (h : Spec k c g) (b : ℕ) (LT LF : L) (t : List Mv)
    (ht : t.length = k) : look (DP.spd g b LT LF) t =
      if 1 + fc c.v (some c.lx) t ≤ b then V c.v (some c.l) t LT LF else 0 := by
  cases b with
  | zero => rw [if_neg (by omega)]; exact look_nil t
  | succ b =>
    have := h.fre b LT LF t ht
    change look (DP.fre g b LT LF) t = _
    rw [this]; congr 1; apply propext; omega

/-- one recursion step of `go` -/
noncomputable def goS (g : Ctx → G) (c : Ctx) : G := Ctx.rec (motive := fun _ => G)
    (fun b LT LF => nd3 (fre (g .t1) b) (fre (g .t2) b) (fre (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC1 LF .nil)) (chB1 LF .nil))
    (fun b LT LF => nd3 (spd (g .t1) b) (fre (g .t2) b) (spd (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nd3 (spd (g .t1) b) (fre (g .t2) b) (spd (g .f3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC1 LF .nil)) (chB1 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (fre (g .f1) b) (fre (g .t3) b) (chA1 LT .nil) (chA0 LF (chC1 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (spd (g .f1) b) (spd (g .t3) b) (chA0 LT .nil) (chA0 LF (chC0 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    (fun b LT LF => nu3 (fre (g .f2) b) (spd (g .f1) b) (spd (g .t3) b) (chA1 LT .nil) (chA0 LF (chC1 LT .nil)) (chB0 LT (chC0 LF .nil)) (chB0 LF .nil))
    c

lemma go_succ (k : ℕ) (c : Ctx) : go (k + 1) c = goS (go k) c := rfl

lemma dec_eq (g : ℕ → T → ℕ) : dec g = fun r t => if 1 ≤ r then g (r - 1) t else 0 := by
  funext r t; cases r <;> simp [dec]

/-- The program `go` computes the sum over all transitions, within the budget. -/
lemma go_spec : ∀ (k : ℕ) (c : Ctx), Spec k c (go k c) := by
  intro k
  induction k with
  | zero =>
    intro c b LT LF t ht
    obtain rfl := List.length_eq_zero_iff.1 ht
    have h0 : ∀ es, sumL (fun r t => if r = 0 then look t [] else 0) es =
        sumL (fun r t => if 0 = r then look t [] else 0) es :=
      fun es => sumL_congr (fun r t => by simp [eq_comm]) es
    have h1 : ∀ es, sumL (fun r t => if r = 1 then look t [] else 0) es =
        sumL (fun r t => if 1 = r then look t [] else 0) es :=
      fun es => sumL_congr (fun r t => by simp [eq_comm]) es
    have hv : ∀ v l v' es, sumL (val v l v' []) es =
        sumL (fun r t => if mcell v v' l none = r then look t [] else 0) es :=
      fun v l v' es => sumL_congr (fun r t => by simp [val, tr, mcell]) es
    cases c
    · change look (fin11 LT LF) [] = _
      simp [fin11, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
    · cases b with
      | zero => change look .nil [] = _; simp [fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx]
      | succ b =>
        change look (fin00 LT LF) [] = _
        simp [fin00, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
    · cases b with
      | zero => change look .nil [] = _; simp [fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx]
      | succ b =>
        change look (fin11 LT LF) [] = _
        simp [fin11, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
    · change look (fin10 LT LF) [] = _
      simp [fin10, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
    · cases b with
      | zero => change look .nil [] = _; simp [fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx]
      | succ b =>
        change look (fin00 LT LF) [] = _
        simp [fin00, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
    · cases b with
      | zero => change look .nil [] = _; simp [fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx]
      | succ b =>
        change look (fin10 LT LF) [] = _
        simp [fin10, look_leafN, sumL_sum0, sumL_sum1, V, hv, mcell, fc_nil, fcell, Ctx.v, Ctx.l, Ctx.lx, h0, h1]
  | succ k ih =>
    intro c b LT LF t ht
    obtain ⟨m, t, rfl⟩ : ∃ m t', t = m :: t' := by
      cases t with
      | nil => simp at ht
      | cons m t => exact ⟨m, t, rfl⟩
    have ht' : t.length = k := by simpa using ht
    have n1 : ∀ v l v' r, val v l v' t r .nil = 0 := fun v l v' r => val_nil v l v' t r
    rw [go_succ, V, sumL_congr (val_cons _ _ _ m t), sumL_congr (val_cons _ _ _ m t), fc_cons]
    cases c <;> cases m <;>
      simp only [goS, nd3, nu3, look_mk, look] <;>
      first
      | rw [(ih _).fre _ _ _ _ ht']
      | rw [(ih _).spd _ _ _ _ ht']
    all_goals
      simp only [V, sumL_chA0 _ (n1 _ _ _), sumL_chA1 _ (n1 _ _ _), sumL_chB0 _ (n1 _ _ _),
        sumL_chB1 _ (n1 _ _ _), sumL_chC0 _ (n1 _ _ _), sumL_chC1 _ (n1 _ _ _), sumL, add_zero,
        Ctx.v, Ctx.l, Ctx.lx, Mv.x, Mv.vn, Mv.px, mcell, fcell, hmn_t, hmn_nf, hmn_ff, hmn_nt, hmn_ft,
        hmx_f, hmx_nt, hmx_tt, hmx_nf, hmx_tf, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.and_true, Bool.and_false, Bool.toNat_true, Bool.toNat_false, zero_add,
        Nat.zero_le, if_true, Nat.sub_zero, reduceCtorEq, if_false, cX, cond_true, cond_false,
        sumL_add, dec_eq]
      try (first | rfl | (split_ifs <;> ring))

/-! ### Shape of the trees -/

/-- trees of depth `k` -/
def Sh : ℕ → T → Prop
  | _, .nil => True
  | 0, .leaf _ => True
  | 0, .node _ _ _ => False
  | _ + 1, .leaf _ => False
  | k + 1, .node a b c => Sh k a ∧ Sh k b ∧ Sh k c

lemma sh_nil (k : ℕ) : Sh k .nil := by cases k <;> trivial

lemma sh_mk {k : ℕ} {a b c : T} (ha : Sh k a) (hb : Sh k b) (hc : Sh k c) : Sh (k + 1) (mk a b c) := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨ha, hb, hc⟩ | exact sh_nil _

lemma sh_leafN (s : ℕ) : Sh 0 (leafN s) := by cases s <;> trivial

lemma sh_fre {k : ℕ} {g : G} (h : ∀ b LT LF, Sh k (g b LT LF)) (b : ℕ) (LT LF : L) :
    Sh k (fre g b LT LF) := by
  cases LT <;> cases LF <;> first | exact sh_nil k | exact h _ _ _

lemma sh_spd {k : ℕ} {g : G} (h : ∀ b LT LF, Sh k (g b LT LF)) (b : ℕ) (LT LF : L) :
    Sh k (spd g b LT LF) := by
  cases b with
  | zero => exact sh_nil k
  | succ b => exact sh_fre h b LT LF

lemma sh_go : ∀ (k : ℕ) (c : Ctx) (b : ℕ) (LT LF : L), Sh k (go k c b LT LF) := by
  intro k
  induction k with
  | zero =>
    intro c b LT LF
    cases c <;> first
      | exact sh_leafN _
      | (cases b <;> first | exact sh_nil 0 | exact sh_leafN _)
  | succ k ih =>
    intro c b LT LF
    rw [go_succ]
    cases c <;> refine sh_mk ?_ ?_ ?_ <;>
      first | exact sh_fre (ih _) _ _ _ | exact sh_spd (ih _) _ _ _

/-! ### The starting trees -/

lemma sh_bud {k : ℕ} (i : Bool) (b : ℕ) (f : ℕ → T) (h : ∀ b, Sh k (f b)) : Sh k (bud i b f) := by
  cases i
  · exact h b
  · cases b
    · exact sh_nil k
    · exact h _

lemma look_bud (i : Bool) (b : ℕ) (f : ℕ → T) (t : List Mv) :
    look (bud i b f) t = if i.toNat ≤ b then look (f (b - i.toNat)) t else 0 := by
  cases i
  · simp; rfl
  · cases b
    · exact look_nil t
    · simp; rfl

lemma pc_eq (v : Bool) (l r : Option Bool) : (pc v l r).toNat = fcell v l r := by
  cases v <;> rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> rfl
lemma lastc_eq (v : Bool) (l r : Option Bool) : (lastc v l r).toNat = lcell v l r := by
  cases v <;> rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> rfl

lemma sh_ini : ∀ (k b w : ℕ) (v : Bool) (l lx : Option Bool), Sh k (ini k b w v l lx)
  | 0, b, w, v, l, lx => sh_bud _ _ _ fun _ => sh_bud _ _ _ fun w => by cases w <;> trivial
  | k + 1, b, w, v, l, lx => sh_mk
      (sh_bud _ _ _ fun _ => sh_bud _ _ _ fun _ => sh_ini k _ _ _ _ _)
      (sh_bud _ _ _ fun _ => sh_bud _ _ _ fun _ => sh_ini k _ _ _ _ _)
      (sh_bud _ _ _ fun _ => sh_bud _ _ _ fun _ => sh_ini k _ _ _ _ _)

lemma ini_spec : ∀ (k b w : ℕ) (v : Bool) (l lx : Option Bool) (t : List Mv), t.length = k →
    look (ini k b w v l lx) t = if fc v lx t ≤ b ∧ lc v l t = w then 1 else 0
  | 0, b, w, v, l, lx, t, ht => by
    obtain rfl := List.length_eq_zero_iff.1 ht
    have hr : ∀ w : ℕ, look (Nat.rec (.leaf 1) (fun _ _ => .nil) w : T) [] = if w = 0 then 1 else 0 := by
      intro w; cases w <;> rfl
    rw [ini, look_bud, look_bud, hr, pc_eq, lastc_eq, fc_nil, lc_nil]
    split_ifs <;> first | rfl | (exfalso; omega)
  | k + 1, b, w, v, l, lx, t, ht => by
    obtain ⟨m, t, rfl⟩ : ∃ m t', t = m :: t' := by
      cases t with
      | nil => simp at ht
      | cons m t => exact ⟨m, t, rfl⟩
    have ht' : t.length = k := by simpa using ht
    rw [ini, look_mk, fc_cons, lc_cons]
    cases m
    all_goals
      simp only [look, look_bud, pc_eq, lastc_eq, Mv.x, Mv.px, Mv.vn]
      rw [ini_spec k _ _ _ _ _ t ht']
      split_ifs <;> first | rfl | (exfalso; omega)

/-! ### The final sum -/

lemma budN_eq (i : Bool) (b : ℕ) (f : ℕ → ℕ) :
    budN i b f = if i.toNat ≤ b then f (b - i.toNat) else 0 := by
  cases i
  · simp; rfl
  · cases b
    · rfl
    · simp; rfl

lemma tot_spec : ∀ (k : ℕ) (a : T) (b : ℕ) (v : Bool) (lx : Option Bool), Sh k a →
    tot a b v lx = ((allM k).map fun t => if fc v lx t = b then look a t else 0).sum
  | k, .nil, b, v, lx, _ => by simp [tot]
  | 0, .leaf a, b, v, lx, _ => by
    have hr : ∀ b : ℕ, (Nat.rec a (fun _ _ => 0) b : ℕ) = if b = 0 then a else 0 := by
      intro w; cases w <;> rfl
    rw [tot, budN_eq, pc_eq, hr]
    simp only [allM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fc_nil, look]
    split_ifs <;> first | rfl | (exfalso; omega)
  | 0, .node _ _ _, _, _, _, h => h.elim
  | k + 1, .leaf _, _, _, _, h => h.elim
  | k + 1, .node a b' c, b, v, lx, h => by
    have key : ∀ (T : T) (m : Mv) (hT : Sh k T), budN (pc v lx (some (m.px v))) b
        (fun b => tot T b (m.vn v) (some (m.px v))) =
        ((allM k).map fun t => if fc v lx (m :: t) = b then look T t else 0).sum := by
      intro T m hT
      rw [budN_eq, pc_eq, tot_spec k T _ _ _ hT]
      split_ifs with h1
      · congr 1; apply List.map_congr_left; intro t _
        rw [fc_cons]; congr 1; apply propext; omega
      · symm; apply list_sum_zero; intro t _
        rw [fc_cons, if_neg (by omega)]
    rw [tot]
    simp only [allM, List.map_append, List.sum_append, List.map_map]
    have e1 := key a .su h.1
    have e2 := key b' .sd h.2.1
    have e3 := key c .fl h.2.2
    simp only [Mv.px, Mv.vn] at e1 e2 e3
    rw [e1, e2, e3, add_assoc]; rfl

/-! ### The list of trees -/

/-- the tree for remaining cost `d` and first vertical step `v` -/
def getP : P → Bool → ℕ → T
  | .nil, _, _ => .nil
  | .cons a b _, v, 0 => bif v then a else b
  | .cons _ _ p, v, d + 1 => getP p v d

lemma sumL_consT (g : ℕ → T → ℕ) (hg : ∀ r, g r .nil = 0) (r : ℕ) (t : T) (acc : L) :
    sumL g (T.rec (motive := fun _ => L) acc (fun x => .cons r (.leaf x) acc)
      (fun x y z _ _ _ => .cons r (.node x y z) acc) t) = g r t + sumL g acc := by
  cases t <;> simp [sumL, hg]

lemma selT_spec (g : ℕ → T → ℕ) (hg : ∀ r, g r .nil = 0) : ∀ (p : P) (d : ℕ),
    sumL g (selT p d) = ∑ e ∈ range (d + 1), g (d - e) (getP p true e)
  | .nil, d => by simp [getP, hg]; rfl
  | .cons a b p, 0 => by
    refine (sumL_consT g hg 0 a .nil).trans ?_
    simp [getP, sumL]
  | .cons a b p, d + 1 => by
    refine (sumL_consT g hg (d + 1) a (selT p d)).trans ?_
    rw [selT_spec g hg p d, sum_range_succ' _ (d + 1)]
    simp only [getP, cond_true, cond_false, Nat.add_sub_add_right, Nat.sub_zero]
    exact Nat.add_comm _ _

lemma selF_spec (g : ℕ → T → ℕ) (hg : ∀ r, g r .nil = 0) : ∀ (p : P) (d : ℕ),
    sumL g (selF p d) = ∑ e ∈ range (d + 1), g (d - e) (getP p false e)
  | .nil, d => by simp [getP, hg]; rfl
  | .cons a b p, 0 => by
    refine (sumL_consT g hg 0 b .nil).trans ?_
    simp [getP, sumL]
  | .cons a b p, d + 1 => by
    refine (sumL_consT g hg (d + 1) b (selF p d)).trans ?_
    rw [selF_spec g hg p d, sum_range_succ' _ (d + 1)]
    simp only [getP, cond_true, cond_false, Nat.add_sub_add_right, Nat.sub_zero]
    exact Nat.add_comm _ _

lemma consP_eq {k : ℕ} {a b : T} (ha : Sh (k + 1) a) (hb : Sh (k + 1) b) (p : P) :
    consP a b p = .cons a b p := by
  cases a <;> cases b <;> first | rfl | exact ha.elim | exact hb.elim

lemma get_steps (k : ℕ) (p : P) : ∀ (b d j : ℕ) (v : Bool), j < b →
    getP (steps (k + 1) p b d) v j =
      go (k + 1) (bif v then .t3 else .f3) (b - j) (selT p (d + j)) (selF p (d + j))
  | 0, _, _, _, h => by omega
  | b + 1, d, 0, v, _ => by
    rw [steps, consP_eq (sh_go _ _ _ _ _) (sh_go _ _ _ _ _)]; cases v <;> rfl
  | b + 1, d, j + 1, v, h => by
    rw [steps, consP_eq (sh_go _ _ _ _ _) (sh_go _ _ _ _ _), getP, get_steps k p b (d + 1) j v (by omega)]
    rw [show b + 1 - (j + 1) = b - j by omega, show d + 1 + j = d + (j + 1) by omega]

lemma get_inis (k : ℕ) : ∀ (b d j : ℕ) (v : Bool), j < b →
    getP (inis (k + 1) b d) v j = ini (k + 1) (b - j) (d + j) v none none
  | 0, _, _, _, h => by omega
  | b + 1, d, 0, v, _ => by
    rw [inis, consP_eq (sh_ini _ _ _ _ _ _) (sh_ini _ _ _ _ _ _)]; cases v <;> rfl
  | b + 1, d, j + 1, v, h => by
    rw [inis, consP_eq (sh_ini _ _ _ _ _ _) (sh_ini _ _ _ _ _ _), getP, get_inis k b (d + 1) j v (by omega)]
    rw [show b + 1 - (j + 1) = b - j by omega, show d + 1 + j = d + (j + 1) by omega]

/-- number of trees -/
def len : P → ℕ | .nil => 0 | .cons _ _ p => len p + 1

lemma len_steps (k : ℕ) (p : P) : ∀ b d, len (steps (k + 1) p b d) = b
  | 0, _ => rfl
  | b + 1, d => by rw [steps, consP_eq (sh_go _ _ _ _ _) (sh_go _ _ _ _ _), len, len_steps k p b]

lemma len_inis (k : ℕ) : ∀ b d, len (inis (k + 1) b d) = b
  | 0, _ => rfl
  | b + 1, d => by rw [inis, consP_eq (sh_ini _ _ _ _ _ _) (sh_ini _ _ _ _ _ _), len, len_inis k b]

/-! ### Correctness -/

/-- the border behaves as after a flip -/
lemma tr_border (v v' : Bool) (t : List Mv) : tr v none v' t = tr v (some v) v' t := by
  cases t with
  | nil => cases v <;> cases v' <;> rfl
  | cons m t => cases v <;> cases v' <;> cases m <;> rfl

lemma fc_border (v : Bool) (t : List Mv) : fc v none t = fc v (some (!v)) t := by
  cases t with
  | nil => cases v <;> rfl
  | cons m t => rw [fc_cons, fc_cons]; congr 1; cases v <;> cases m <;> rfl

/-- The prior cost of the next state is at most the prior cost plus the cost of the step. -/
lemma fc_le_tr : ∀ (t : List Mv) (v : Bool) (l lx : Option Bool) (v' : Bool), (lx = l ∨ l = some v) →
    ∀ e ∈ tr v l v' t, fc v' l e.2.2 ≤ e.1 + e.2.1 + fc v lx t := by
  have cell : ∀ (v v' : Bool) (l lx : Option Bool) (m : Mv), (lx = l ∨ l = some v) →
      fcell v' l (some (m.x v)) ≤ mcell v v' l (some (m.x v)) + fcell v lx (some (m.px v)) := by
    intro v v' l lx m h
    revert h
    cases v <;> cases v' <;> rcases l with _ | _ | _ <;> rcases lx with _ | _ | _ <;> cases m <;> decide
  have cell0 : ∀ (v v' : Bool) (l lx : Option Bool), (lx = l ∨ l = some v) →
      fcell v' l none ≤ mcell v v' l none + fcell v lx none := by
    intro v v' l lx h
    revert h
    cases v <;> cases v' <;> rcases l with _ | _ | _ <;> rcases lx with _ | _ | _ <;> decide
  intro t
  induction t with
  | nil =>
    intro v l lx v' hl e he
    simp only [tr, List.mem_singleton] at he; subst he
    exact cell0 v v' l lx hl
  | cons m t ih =>
    intro v l lx v' hl e he
    simp only [tr, List.mem_append] at he
    have hnext : (some (m.px v) : Option Bool) = some (m.x v) ∨
        (some (m.x v) : Option Bool) = some (m.vn v) := by
      cases m <;> simp [Mv.px, Mv.x, Mv.vn]
    have c := cell v v' l lx m hl
    rw [fc_cons]
    rcases he with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
      have h1 : (Mv.st (m.x v)).px v' = m.x v := by cases m.x v <;> rfl
      have h2 : (Mv.st (m.x v)).vn v' = v' := by cases m.x v <;> rfl
      have := ih _ _ (some (m.px v)) v' hnext e he'
      rw [fc_cons, h1, h2]
      simp only [mcell] at c ⊢; omega
    · split_ifs at he with h
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        have := ih _ _ (some (m.px v)) (!v') hnext e he'
        rw [fc_cons, show Mv.fl.px v' = v' from rfl, show Mv.fl.vn v' = !v' from rfl]
        rw [← h] at c this ⊢
        simp only [mcell] at c ⊢; omega
      · simp at he

/-- what the trees should contain after `L` steps -/
def Good (k L : ℕ) (p : P) : Prop := len p = 8 ∧ ∀ d < 8, ∀ v, Sh (k + 1) (getP p v d) ∧
  ∀ t : List Mv, t.length = k + 1 →
    look (getP p v d) t = if fc v none t + d ≤ 8 then gen L (v, t) (dd d) else 0

lemma good_inis (k : ℕ) : Good k 0 (inis (k + 1) 8 0) := by
  refine ⟨len_inis k 8 0, fun d hd v => ?_⟩
  rw [get_inis k 8 0 d v hd]
  refine ⟨sh_ini _ _ _ _ _ _, fun t ht => ?_⟩
  rw [ini_spec _ _ _ _ _ _ t ht, gen, dd]
  simp only [zero_add, lc]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma good_steps (k L : ℕ) (p : P) (h : Good k L p) : Good k (L + 1) (steps (k + 1) p 8 0) := by
  refine ⟨len_steps k p 8 0, fun d hd v => ?_⟩
  rw [get_steps k p 8 0 d v hd, zero_add]
  refine ⟨sh_go _ _ _ _ _, fun t ht => ?_⟩
  rw [go_spec (k + 1) _ _ _ _ t ht]
  have hv : (bif v then Ctx.t3 else Ctx.f3).v = v := by cases v <;> rfl
  have hl : (bif v then Ctx.t3 else Ctx.f3).l = v := by cases v <;> rfl
  have hx : (bif v then Ctx.t3 else Ctx.f3).lx = !v := by cases v <;> rfl
  rw [hv, hl, hx, ← fc_border]
  by_cases hb : fc v none t ≤ 8 - d
  swap
  · rw [if_neg hb, if_neg (by omega)]
  rw [if_pos hb, if_pos (by omega), V, selT_spec _ (val_nil _ _ _ _), selF_spec _ (val_nil _ _ _ _)]
  -- one half of the sum
  have half : ∀ v' : Bool, ∑ e ∈ range (d + 1), val v (some v) v' t (d - e) (getP p v' e) =
      ((tr v none v' t).map fun e => gen L (v', e.2.2) fun a b => dd d (e.1 + a) (e.2.1 + b)).sum := by
    intro v'
    unfold val
    rw [← tr_border]
    have swap : ∀ l : List (ℕ × ℕ × List Mv), ∑ e ∈ range (d + 1),
        (l.map fun x => if x.1 + x.2.1 = d - e then look (getP p v' e) x.2.2 else 0).sum =
        (l.map fun x => ∑ e ∈ range (d + 1),
          if x.1 + x.2.1 = d - e then look (getP p v' e) x.2.2 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    rw [swap]
    congr 1; apply List.map_congr_left; intro x hx
    rw [gen_dd_shift]
    split_ifs with hc
    · rw [sum_eq_single (d - (x.1 + x.2.1))]
      · rw [if_pos (by omega), ((h.2 _ (by omega) v').2 _ ((tr_length _ _ _ _ x hx).trans ht)), if_pos]
        have := fc_le_tr t v none none v' (Or.inl rfl) x hx
        omega
      · intro e he hne
        rw [if_neg]; rw [mem_range] at he; omega
      · intro hne; exact absurd (mem_range.2 (by omega)) hne
    · apply sum_eq_zero; intro e he
      rw [mem_range] at he
      rw [if_neg (by omega)]
  rw [half true, half false, gen, trans, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

theorem good_run (k : ℕ) : ∀ L, Good k L (run (k + 1) L)
  | 0 => good_inis k
  | L + 1 => good_steps k L _ (good_run k L)

/-- sum of the last program step -/
noncomputable def E8s (p : P) : ℕ → ℕ :=
  P.rec (fun _ => 0) (fun a b _ ih k => Nat.add (Nat.add (tot a k true none) (tot b k false none)) (ih (Nat.pred k))) p

lemma E8s_eq : ∀ (p : P) (k : ℕ), len p ≤ k → E8s p k =
    ∑ d ∈ range (len p), (tot (getP p true d) (k - d) true none + tot (getP p false d) (k - d) false none)
  | .nil, k, _ => by simp [len]; rfl
  | .cons a b p, 0, h => by simp [len] at h
  | .cons a b p, k + 1, h => by
    have h' : len p ≤ k := by simpa [len] using h
    change tot a (k + 1) true none + tot b (k + 1) false none + E8s p k = _
    rw [E8s_eq p k h', len, sum_range_succ']
    simp only [getP, cond_true, cond_false, Nat.sub_zero, Nat.add_sub_add_right]
    ring

/-- **The program is correct.** -/
theorem E8_of_good (k L : ℕ) (p : P) (h : Good k L p) : E8 p = total L (k + 1) (dd 8) := by
  have h1 : E8 p = E8s p 8 := rfl
  rw [h1, E8s_eq p 8 h.1.le, h.1, total, allS, List.map_append, List.sum_append, List.map_map,
    List.map_map, sum_add_distrib]
  have hlen : ∀ t ∈ allM (k + 1), t.length = k + 1 := by
    have hM : ∀ k, ∀ t ∈ allM k, t.length = k := by
      intro k
      induction k with
      | zero => intro t ht; simp [allM] at ht; simp [ht]
      | succ k ih =>
        intro t ht
        simp only [allM, List.mem_append, List.mem_map] at ht
        rcases ht with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> simp [ih t ht]
    exact hM _
  have half : ∀ v : Bool, ∑ d ∈ range 8, tot (getP p v d) (8 - d) v none =
      ((allM (k + 1)).map fun t => gen L (v, t) fun a b => dd 8 (fmin v none t + a) (fmax v none t + b)).sum := by
    intro v
    rw [sum_congr rfl fun d hd => tot_spec (k + 1) _ _ _ _ ((h.2 d (mem_range.1 hd) v).1)]
    have swap : ∀ l : List (List Mv), ∑ d ∈ range 8,
        (l.map fun t => if fc v none t = 8 - d then look (getP p v d) t else 0).sum =
        (l.map fun t => ∑ d ∈ range 8, if fc v none t = 8 - d then look (getP p v d) t else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    rw [swap]
    congr 1; apply List.map_congr_left; intro t ht
    rw [gen_dd_shift]
    have hfirst := ((first_aux t v none).1 (by simp)).1
    change 1 ≤ fc v none t at hfirst
    change _ = if fc v none t ≤ 8 then gen L (v, t) (dd (8 - fc v none t)) else 0
    split_ifs with hc
    · rw [sum_eq_single (8 - fc v none t)]
      · rw [if_pos (by omega), (h.2 _ (by omega) v).2 t (hlen t ht), if_pos (by omega)]
      · intro e he hne
        rw [if_neg]; rw [mem_range] at he; omega
      · intro hne; exact absurd (mem_range.2 (by omega)) hne
    · apply sum_eq_zero; intro e he
      rw [if_neg (by omega)]
  rw [half true, half false]
  rfl

end DP
end Miura8
