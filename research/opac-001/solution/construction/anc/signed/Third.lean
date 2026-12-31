import Flat
import Reflect
namespace OPAC.Cell
open Lattice (cost T shift)

def six (b n u : Int) :
    Solved 3 (b+1) n ⇄ Solved 3 (b+1+6*u) (n+2*cost b u) := by
  have a := along (fun j => Solved 3 (b+1+6*j) (n+2*cost b j)) (by
    intro j
    have z := both 3 (b+1+6*j) (n+2*cost b j)
    rw [show nxt 3 (b+1+6*j) = b+1+6*(j+1) by unfold nxt;omega,
      show n+2*cost b j+shift 3 (b+1+6*j)=n+2*cost b (j+1) by
        rw [Lattice.six];unfold shift T;omega] at z
    exact z) u
  simpa [cost] using a

def byBase (b n i u : Int) (h : i=b+1+6*u)
    (g : Solved 3 (b+1) (n-2*cost b u)) : Solved 3 i n := by
  have a := (six b _ u).mp g
  rw [Int.sub_add_cancel,←h] at a;exact a

def bases (r : Int) (hr : r=0 ∨ r=1) (l : Nat) :
    ∀ n : Int, n<l → Solved 3 (r-3+1) n × Solved 3 (r+1) n := by
  induction l with
  | zero =>
    intro n h
    exact ⟨negative _ _ _ (by omega),negative _ _ _ (by omega)⟩
  | succ l ih =>
    intro n hn
    have base : Solved 3 (r-3+1) n := by
      apply peel 3 _ n 2 (.inr rfl) (.inr rfl) (moveGroup _ _ _ (.inr ⟨rfl,by omega⟩))
      intro t ht
      by_cases even : t%2=0
      · let u := t/2
        have p := (Lattice.weightedDrop r u hr).1 (by unfold u;omega)
        apply byBase (r-3) _ _ u (by unfold u;omega)
        apply (ih _ _).1
        unfold u at *;omega
      · let u := (t-1)/2
        have p := (Lattice.weightedDrop r u hr).2
        apply byBase r _ _ u (by unfold u;omega)
        apply (ih _ _).2
        unfold u at *;omega
    refine ⟨base,?_⟩
    apply peel 3 _ n 0 (.inr rfl) (.inl rfl) (flat _ _ (by omega))
    intro t ht
    rw [Int.zero_mul,Int.sub_zero]
    by_cases even : t%2=0
    · let u := t/2
      have p := Lattice.strict r u (by omega) (by omega) (by unfold u;omega)
      apply byBase r _ _ u (by unfold u;omega)
      exact (ih _ (by omega)).2
    · let u := (t+1)/2
      have p := (Lattice.flatTie r u hr).1
      apply byBase (r-3) _ _ u (by unfold u;omega)
      by_cases q : cost (r-3) u=0
      · simpa [q] using base
      · exact (ih _ (by omega)).1

def nearThird (i n : Int) (h : i%3≠0) : Solved 3 i n := by
  let r := (i-1)%3
  have hr : r=0 ∨ r=1 := by unfold r;omega
  have all (m : Int) := bases r hr (m.toNat+1) m (by omega)
  by_cases e : (i-1-r)%6=0
  · apply byBase r _ _ ((i-1-r)/6) (by omega)
    exact (all _).2
  · apply byBase (r-3) _ _ ((i-1-r+3)/6) (by unfold r at *;omega)
    exact (all _).1

def third (i n : Int) : Solved 3 i n := by
  by_cases v : i%3=0
  · exact reflection _ _ (nearThird _ _ (by omega))
  · exact nearThird _ _ v

def threeSignedIdentities (k i n : Int) (v : k=1 ∨ k=2 ∨ k=3) :
    Solved k i n := by
  by_cases h : k=1
  · subst k;exact first _ _
  by_cases g : k=2
  · subst k;exact second _ _
  have e : k=3 := by omega
  subst k;exact third _ _
#print axioms third
#print axioms threeSignedIdentities
end OPAC.Cell
