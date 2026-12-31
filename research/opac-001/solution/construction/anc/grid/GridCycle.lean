import MapLaws
import Reflect
namespace OPAC.Grid
def Prog (p n : Nat) := (p=5 ∧ n%5=4) ∨ (p=7 ∧ n%7=5)
def EqualTotals (p n : Nat) := ∀ r t : Int, cap p n r []=cap p n t []

-- The implementation reads one array of prefix counts per query.
@[noinline] def byTable (p n : Nat) (d : DP.Table) (r t : Int) (x : Shape) : Shape :=
  decode n (send (DP.query p n d r) (DP.query p n d t) (2*n+1) (encode n x))
def push (p n : Nat) (d : DP.Table) (i : Nat) (x : Shape) :=
  if i=0 then x else if 2*i<p then byTable p n d 0 i x
  else conjugate (byTable p n d 0 (p-i : Nat) (conjugate x))
def pull (p n : Nat) (d : DP.Table) (i : Nat) (x : Shape) :=
  if i=0 then x else if 2*i<p then byTable p n d i 0 x
  else conjugate (byTable p n d (p-i : Nat) 0 (conjugate x))
def jump (p n k : Nat) (x : Shape) :=
  let d:=DP.table p n
  let i:=rankMod p x
  push p n d ((i+k)%p) (pull p n d i x)
def forward (p n : Nat) := jump p n 1
def backward (p n : Nat) := jump p n (p-1)

variable {p n i : Nat} {x : Shape}
theorem raw (h : p=5 ∨ p=7) (c : EqualTotals p n) {r t : Int} (v : validInput p n r x) :
    validInput p n t (byTable p n (DP.table p n) r t x) ∧
    byTable p n (DP.table p n) t r (byTable p n (DP.table p n) r t x)=x :=
  transfer h (c r t) v

theorem neg (h : p=5 ∨ p=7) {r t : Int} (v : validInput p n r x)
    (b : (r+t)%p=0) : validInput p n t (conjugate x) := by
  obtain ⟨V,S,R⟩ := v
  obtain ⟨f,z,m,_⟩ := conjugation _ V
  exact ⟨f,m.trans S,by rw [z];rcases h with rfl|rfl <;> omega⟩

theorem toResidue (h : p=5 ∨ p=7) (c : EqualTotals p n) (l : i<p) (v : validInput p n 0 x) :
    let y := push p n (DP.table p n) i x
    validInput p n i y ∧ pull p n (DP.table p n) i y=x := by
  unfold push pull
  by_cases w : i=0
  · subst i;exact ⟨v,rfl⟩
  by_cases a : 2*i<p
  · simp only [ite_eq_right w,ite_eq_left a];exact raw h c v
  simp only [ite_eq_right w,ite_eq_right a]
  obtain ⟨g,e⟩ := raw h c (t:=(p-i:Nat)) (neg h (t:=0) v (by simp))
  refine ⟨neg h g (by rcases h with rfl|rfl <;> omega),?_⟩
  rw [(conjugation _ g.1).2.2.2,e,(conjugation _ v.1).2.2.2]

theorem toZero (h : p=5 ∨ p=7) (c : EqualTotals p n) (l : i<p) (v : validInput p n i x) :
    let y := pull p n (DP.table p n) i x
    validInput p n 0 y ∧ push p n (DP.table p n) i y=x := by
  unfold push pull
  by_cases w : i=0
  · subst i;exact ⟨v,rfl⟩
  by_cases a : 2*i<p
  · simp only [ite_eq_right w,ite_eq_left a];exact raw h c v
  simp only [ite_eq_right w,ite_eq_right a]
  obtain ⟨g,e⟩ := raw h c (t:=0) (neg h (t:=(p-i:Nat)) v (by rcases h with rfl|rfl <;> omega))
  refine ⟨neg h g (by simp),?_⟩
  rw [(conjugation _ g.1).2.2.2,e,(conjugation _ v.1).2.2.2]

theorem mirror (h : p=5 ∨ p=7) (c : EqualTotals p n) (l : i<p) (v : validInput p n 0 x) :
    conjugate (push p n (DP.table p n) i x)=push p n (DP.table p n) ((p-i)%p) (conjugate x) := by
  by_cases w : i=0
  · subst i;simp [push]
  rw [Nat.mod_eq_of_lt (by omega : p-i<p)]
  have g : p-i≠0 := by omega
  by_cases a : 2*i<p
  · simp only [push,ite_eq_right w,ite_eq_right g,ite_eq_left a,
      ite_eq_right (show ¬2*(p-i)<p by omega),Nat.sub_sub_self (Nat.le_of_lt l),
      (conjugation _ v.1).2.2.2]
  · have b : 2*(p-i)<p := by omega
    simp only [push,ite_eq_right w,ite_eq_right g,ite_eq_right a,ite_eq_left b]
    -- The conjugated interior is valid only after the root count law.
    exact (conjugation _ (raw h c (t:=(p-i:Nat)) (neg h (t:=0) v (by simp))).1.1).2.2.2
end OPAC.Grid
