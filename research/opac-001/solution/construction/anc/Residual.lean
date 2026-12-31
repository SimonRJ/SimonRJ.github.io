import Splice
namespace Strip
open OPAC Classical
noncomputable section
structure Edge (X Y : Type) where
  xs : List X
  ys : List Y
  left : ∀ x, x ∈ xs
  right : ∀ y, y ∈ ys
  g : X → Y
  r : Y → X
  rg : ∀ x, r (g x)=x
  gr : ∀ y, g (r y)=y
  U : X → Prop
  V : Y → Prop
  S : X → Y
  R : Y → X
  sv : ∀ x, U x → V (S x)
  ru : ∀ y, V y → U (R y)
  rs : ∀ x, U x → R (S x)=x
  sr : ∀ y, V y → S (R y)=y
namespace Edge
variable {X Y : Type} (e : Edge X Y)
def wiring : Splice (Sum X Y) where
  nodes := e.xs.map Sum.inl ++ e.ys.map Sum.inr
  full := by intro z;cases z <;> simp [e.left,e.right]
  a := Sum.elim (fun x => .inr (e.g x)) (fun y => .inl (e.r y))
  b := Sum.elim (fun x => if e.U x then .inr (e.S x) else .inl x)
    (fun y => if e.V y then .inl (e.R y) else .inr y)
  aa := by intro z;cases z <;> simp [e.rg,e.gr]
  bb := by
    intro z
    cases z with
    | inl x =>
      by_cases q : e.U x
      · simp [q,e.sv x q,e.rs x q]
      · simp [q]
    | inr y =>
      by_cases q : e.V y
      · simp [q,e.ru y q,e.sr y q]
      · simp [q]
  sign := Sum.elim (fun _ => false) (fun _ => true)
  flip := by intro z;cases z <;> rfl
  inner := by intro z;cases z <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> split <;> simp
def Rel (x : X) (y : Y) := e.wiring.Path (.inl x) (.inr y) ∧ e.wiring.Path (.inr y) (.inl x)
theorem forward (x : X) (u : ¬e.U x) : ∃ y, ¬e.V y ∧ e.Rel x y := by
  obtain ⟨z,a,b,c,d,_⟩ := e.wiring.splice (x:=.inl x) (by simp [wiring,u])
  cases z with
  | inl w => simp [wiring] at d
  | inr y => exact ⟨y,by intro v;simp [wiring,v] at c,a,b⟩
theorem backward (y : Y) (v : ¬e.V y) : ∃ x, ¬e.U x ∧ e.Rel x y := by
  obtain ⟨z,a,b,c,d,_⟩ := e.wiring.splice (x:=.inr y) (by simp [wiring,v])
  cases z with
  | inr w => simp [wiring] at d
  | inl x => exact ⟨x,by intro u;simp [wiring,u] at c,b,a⟩
def F (x : {x // ¬e.U x}) : {y // ¬e.V y} :=
  ⟨(e.forward _ x.property).choose,(e.forward _ x.property).choose_spec.1⟩
def G (y : {y // ¬e.V y}) : {x // ¬e.U x} :=
  ⟨(e.backward _ y.property).choose,(e.backward _ y.property).choose_spec.1⟩
theorem inverse : (∀ x, e.G (e.F x)=x) ∧ (∀ y, e.F (e.G y)=y) := by
  constructor
  · intro x
    exact Subtype.ext (Sum.inl.inj (e.wiring.only (e.backward _ (e.F x).property).choose_spec.2.2 _
      (e.forward _ x.property).choose_spec.2.2))
  · intro y
    exact Subtype.ext (Sum.inr.inj (e.wiring.only (e.forward _ (e.G y).property).choose_spec.2.1 _
      (e.backward _ y.property).choose_spec.2.1))
#print axioms inverse
