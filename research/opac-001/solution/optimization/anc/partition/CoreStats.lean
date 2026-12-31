import Main
import Cuts
namespace OPAC.Core

def beads : Shape → List Nat
| [] => []
| x :: xs => (x + xs.length) :: beads xs

def isCore (p : Shape) : Bool :=
  let b := beads p
  b.all (fun t => t < 10 || b.contains (t-10))

def cores (n : Nat) := (parts n).filter isCore

theorem coreSpec (n : Nat) (p : Shape) : p ∈ cores n ↔
    (IsPart p ∧ p.sum = n) ∧ ∀ b ∈ beads p, 10 ≤ b → b-10 ∈ beads p := by
  simp [cores, Port.partsEq, isCore, List.all_eq_true]
  intro _ _
  constructor
  · intro h b m k; exact (h b m).resolve_left (by omega)
  · intro h b m; by_cases e : b < 10; exact .inl e; exact .inr (h b m (by omega))

theorem coreUnique (n : Nat) : (cores n).Nodup :=
  List.Pairwise.filter _ (unique _ _ _ (by omega))

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def bg : Shape → Int
| [] => 0
| x :: xs => ((x%2:Nat):Int) - bg xs

def content (k : Nat) : Shape → Int
| [] => 0
| x :: xs => (((x+4-k%5)/5:Nat):Int) + content (k+1) xs

def crank (x : Shape) : Int :=
  let a := content 0 x
  let b := content 1 x
  let c := content 2 x
  let d := content 3 x
  let e := content 4 x
  let u := (3*(a-b)+2*(b-c)+(c-d)-(e-a)-1)/5
  (a-c-2*u) + 2*(a-d-2*u) + 3*(a-e-u) + 4*u

def keys (n : Nat) := (cores n).map (fun x => (bg x, crank x))

end OPAC.Core
