import Std
namespace OPAC
-- X is the type of partitions of the fixed weight, S its zero-rank fibre.
-- atR is the transport of a seed, back its inverse on the given fibre.
structure Frame (X S : Type) (p : Nat) where
  pos : 0 < p
  residue : X → Nat
  bound : ∀ x, residue x < p
  atR : Nat → S → X
  back : X → S
  index : ∀ r, r < p → ∀ s, residue (atR r s) = r
  retract : ∀ r, r < p → ∀ s, back (atR r s) = s
  sectionLaw : ∀ x, atR (residue x) (back x) = x

namespace Frame
variable {X S : Type} {p : Nat} (F : Frame X S p)

def turn (x : X) := F.atR ((F.residue x + 1)%p) (F.back x)
def run (x : X) : Nat → X
| 0 => x
| k+1 => F.turn (run x k)

theorem orbit (x : X) (k : Nat) :
    F.run x k = F.atR ((F.residue x + k)%p) (F.back x) := by
  induction k with
  | zero => simp [run,Nat.mod_eq_of_lt (F.bound x),F.sectionLaw]
  | succ k ih =>
    rw [run,ih,turn,F.index _ (Nat.mod_lt _ F.pos),F.retract _ (Nat.mod_lt _ F.pos),
      Nat.mod_add_mod,Nat.add_assoc]

theorem rankLaw (x : X) (k : Nat) :
    F.residue (F.run x k) = (F.residue x + k)%p := by
  rw [F.orbit,F.index _ (Nat.mod_lt _ F.pos)]

theorem exactPeriod (x : X) : F.run x p=x ∧ ∀ k, 0<k → k<p → F.run x k ≠ x := by
  constructor
  · rw [F.orbit,Nat.add_mod_right,Nat.mod_eq_of_lt (F.bound x), F.sectionLaw]
  intro k lo hi h
  have h' := F.rankLaw x k
  rw [h] at h'
  have := F.bound x
  by_cases d : F.residue x+k<p
  · rw [Nat.mod_eq_of_lt d] at h'; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h';omega

theorem inverseLaw (x : X) :
    F.turn (F.run x (p-1)) = x ∧ F.run (F.turn x) (p-1) = x := by
  have hp := F.pos
  have h : ∀ k, F.run (F.turn x) k = F.run x (k+1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih]; rfl
  have e := (F.exactPeriod x).1
  rw [h, Nat.sub_add_cancel hp]
  exact ⟨by change F.run x (p-1+1)=x; rwa [Nat.sub_add_cancel hp],e⟩

-- Given conjugation transported on the fibres, reflection inverts the turn.
theorem reversed (j : X → X) (j0 : S → S)
    (reflect : ∀ r, r<p → ∀ s, j (F.atR r s) = F.atR ((p-r)%p) (j0 s))
    (x : X) : F.turn (j (F.turn x)) = j x := by
  have b := F.bound x
  have hp := F.pos
  have q : j x = F.atR ((p-F.residue x)%p) (j0 (F.back x)) := by
    simpa [F.sectionLaw] using reflect _ b (F.back x)
  rw [q,turn,turn,reflect _ (Nat.mod_lt _ hp),F.index _ (Nat.mod_lt _ hp),
    F.retract _ (Nat.mod_lt _ hp),Nat.mod_add_mod]
  by_cases eq : F.residue x+1=p
  · rw [eq,Nat.mod_self,Nat.sub_zero,Nat.add_mod_left,show p-F.residue x=1 by omega]
  · rw [Nat.mod_eq_of_lt (show F.residue x+1<p by omega),
        show p-(F.residue x+1)+1=p-F.residue x by omega]
#print axioms exactPeriod
#print axioms inverseLaw
#print axioms reversed
end Frame
end OPAC
