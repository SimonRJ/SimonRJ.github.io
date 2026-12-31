import CrankWin
import CrankPositive
/-!
The four rows on the actual crank statistics. Both the large-size
comparisons from m=2 onward and the finite comparisons are internal.
No conjectures or outside analytic inequalities are premises.
-/
namespace OPAC.Crank.Tail
open Fibre
variable {n p b k : Nat}

theorem decreasing (v : 2≤n) (h : 130≤n) : Decreasing v := by
  intro m l r
  have e := JZ.crankComparison m.toNat n (by omega) (by omega) (by omega)
  rw [show (m.toNat:Int)=m by omega] at e
  simpa only [M,Int.toNat_natCast,dite_eq_left v] using e

theorem centralCount (v : 2≤n) (r : row p b n) :
    let z := quotient v p b 0-(OPAC.Tail.s n:Int)
    if deficit n then z= -2 ∧ quotient v p b b=1 else if tied p b n then z=0 else 0<z :=
  central v r (decreasing v)

theorem quotientData (v : 2≤n) (r : row p b n) :
    finite (quotient v p b) ∧
    (family v p b).n=Fibre.expand (p/2) b (quotient v p b) ∧
    (∀ i, 0≤quotient v p b i) ∧
    (deficit n → quotient v p b 0=(OPAC.Tail.s n:Int)-2 ∧ quotient v p b b=1) ∧
    (¬deficit n → (OPAC.Tail.s n:Int)≤quotient v p b 0) :=
  complete v r (decreasing v) (everyRow v r)

theorem crankIntervals (v : 2≤n) (r : listed p b k n) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ k≠1 :=
  anySize v r (decreasing v)

theorem fiveModified (k : Nat) :
    (∃ f, Laws (adjusted (show 2≤5*k+4 by omega) 5) 2 1 f) ↔ k≠1 :=
  crankIntervals (p:=5) (b:=1) (n:=5*k+4) (by omega) (.inl ⟨rfl,.inl rfl,rfl⟩)

theorem sevenModified (k : Nat) :
    (∃ f, Laws (adjusted (show 2≤7*k+5 by omega) 7) 3 1 f) ↔ k≠1 :=
  crankIntervals (p:=7) (b:=1) (n:=7*k+5) (by omega) (.inr (.inl ⟨rfl,rfl,rfl⟩))

theorem elevenModified (k : Nat) :
    (∃ f, Laws (adjusted (show 2≤11*k+6 by omega) 11) 5 1 f) ↔ k≠1 :=
  crankIntervals (p:=11) (b:=1) (n:=11*k+6) (by omega) (.inr (.inr ⟨rfl,rfl,rfl⟩))

theorem fiveOrdinary (k : Nat) :
    (∃ f, Laws (ordinary (show 2≤5*k+4 by omega)) 2 2 f) ↔ k≠1 :=
  crankIntervals (p:=5) (b:=2) (n:=5*k+4) (by omega) (.inl ⟨rfl,.inr rfl,rfl⟩)

#print axioms decreasing
#print axioms centralCount
#print axioms quotientData
#print axioms crankIntervals
#print axioms fiveModified
#print axioms sevenModified
#print axioms elevenModified
#print axioms fiveOrdinary
end OPAC.Crank.Tail
