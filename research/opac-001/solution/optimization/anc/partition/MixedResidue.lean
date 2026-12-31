import DissectIdentity

/-!
Every unshifted product and mock factor is supported on multiples
of 2p in doubled units, hence on multiples of p in the original q
exponents. These support statements also recover the unbranched sums
of the two dissection formulas.
-/
namespace OPAC.Dissect
noncomputable section

def supported (d : Int) (f : Series) := ∀ n, f n≠0 → d ∣ n

theorem splitSupport {d u n : Int} (e : d ∣ u) (h : ¬d ∣ n) : ¬d ∣ n-u := by
  intro t
  have a := Int.dvd_add t e
  rw [Int.sub_add_cancel] at a
  exact h a

theorem supported.unit (d : Int) : supported d unitS := by
  intro n a
  have e : n=0 := by unfold unitS at a;grind
  rw [e];exact Int.dvd_zero _

theorem supported.atom {d u : Int} {f : Series} (e : d ∣ u) (h : supported d f) :
    supported d (mulAtom u f) := by
  intro n a
  by_cases b : d ∣ n
  · exact b
  have v : f n=0 := Classical.byContradiction (fun w => b (h n w))
  have t : f (n-u)=0 := Classical.byContradiction (fun w => splitSupport e b (h _ w))
  simp [mulAtom,v,t] at a

theorem supported.run {d u v : Int} {f : Series} (e : d ∣ u) (t : d ∣ v)
    (k : Nat) (h : supported d f) : supported d (mulRun u v k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact supported.atom (Int.dvd_add e (Int.dvd_mul_of_dvd_left t)) ih

theorem supported.convolution {d : Int} {a b : Series} (u : supported d a)
    (v : supported d b) : supported d (conv a b) := by
  intro n t
  by_cases e : d ∣ n
  · exact e
  apply False.elim
  apply t
  apply zeroTotal
  intro j _
  by_cases q : a j=0
  · rw [q,Int.zero_mul]
  have y : b (n-j)=0 := Classical.byContradiction
    (fun w => splitSupport (u _ q) e (v _ w))
  rw [y,Int.mul_zero]

theorem supported.quotient {d : Int} {b a : Series} (u : supported d b)
    (v : supported d a) : supported d (divide b a) := by
  have z (k : Nat) : supported d (divStep b a k) := by
    induction k with
    | zero => intro n w;exact False.elim (w rfl)
    | succ k ih =>
      intro n w
      by_cases e : d ∣ n
      · exact e
      have g : a n=0 := Classical.byContradiction (fun y => e (v _ y))
      have t : total (List.range n.toNat)
          (fun j => b ((j:Int)+1)*divStep b a k (n-((j:Int)+1)))=0 := by
        apply zeroTotal
        intro j _
        by_cases q : b ((j:Int)+1)=0
        · rw [q,Int.zero_mul]
        have y : divStep b a k (n-((j:Int)+1))=0 := Classical.byContradiction
          (fun m => splitSupport (u _ q) e (ih _ m))
        rw [y,Int.mul_zero]
      simp [divStep,g,t] at w
  exact fun n h => z (n.toNat+1) n h

theorem eulerResidue (p : Int) : supported (2*p) (Euler p) :=
  fun N => supported.run (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _)
    N.toNat (supported.unit (2*p)) N

theorem jacResidue (p r : Int) : supported (2*p) (Jac p r) := by
  have a : 2*p ∣ 2*p*p := Int.dvd_mul_right _ _
  have b : 2*p ∣ 2*p*r := Int.dvd_mul_right _ _
  exact fun N => supported.run a a N.toNat (supported.run b a N.toNat
    (supported.run (Int.dvd_sub a b) a N.toNat (supported.unit _))) N

theorem AResidue (p r : Int) : supported (2*p) (A p r) :=
  (jacResidue p r).quotient ((eulerResidue p).convolution (eulerResidue p))

theorem BResidue (p r j k : Int) : supported (2*p) (B p r j k) :=
  (jacResidue p r).quotient ((jacResidue p j).quotient
    ((jacResidue p k).convolution ((eulerResidue p).convolution (eulerResidue p))))

theorem mockResidue (p r : Int) (b : Bool) : supported (2*p) (mockSeries p r b) := by
  intro N h
  obtain ⟨z,_,e⟩ := genSupport _ _ _ _ h
  exact ⟨p*z.1.sum+r*(rank z.1+z.2),by rw [←e];unfold mockEnergy;grind⟩

theorem supported.residue {p : Int} {f : Series} (h : supported (2*p) f)
    (N : Int) (g : f N≠0) : N%p=0 :=
  Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_mul_left _ _) (h N g))

theorem supported.off {p : Int} {f : Series} (h : supported (2*p) f)
    (N : Int) (g : N%p≠0) : f N=0 :=
  Classical.byContradiction (fun t => g (h.residue N t))

theorem ASupport (p r N : Int) (h : A p r N≠0) : N%p=0 := (AResidue p r).residue N h
theorem BSupport (p r j k N : Int) (h : B p r j k N≠0) : N%p=0 :=
  (BResidue p r j k).residue N h
theorem mockSupport (p r : Int) (b : Bool) (N : Int) (h : mockSeries p r b N≠0) :
    N%p=0 := (mockResidue p r b).residue N h


-- Ordinary Laurent coordinates, with all terms in the sum displayed
-- simultaneously. The shifts are doubled, so 2*n+10 corresponds to
-- the coefficient of q^n in q^(-5) times the mock factor.
theorem fullDissection5 (n : Nat) (i : Fin 5) :
    rankCount 5 n i.val - rankCount 5 n 0 =
      U 5 i.val*B 5 1 1 2 (2*n) + Z 5 2 2 i.val*mockSeries 5 1 true (2*n) +
      U 5 i.val*A 5 1 (2*n-2) + C 5 1 i.val*A 5 2 (2*n-4) -
      C 5 1 i.val*B 5 2 2 1 (2*n-6) + Z 5 1 2 i.val*mockSeries 5 2 true (2*n+4) := by
  rw [rankDissection5,rhs5]
  dsimp only
  have a := (BResidue 5 1 1 2).off (2*n)
  have b := (mockResidue 5 1 true).off (2*n)
  have c := (AResidue 5 1).off (2*n-2)
  have e := (AResidue 5 2).off (2*n-4)
  have f := (BResidue 5 2 2 1).off (2*n-6)
  have g := (mockResidue 5 2 true).off (2*n+4)
  repeat' split
  all_goals grind

theorem fullDissection7 (n : Nat) (i : Fin 7) :
    rankCount 7 n i.val - rankCount 7 n 0 =
      (C 7 1 i.val-U 7 i.val)*B 7 1 2 3 (2*n) +
      (2*U 7 i.val-C 7 1 i.val)*mockSeries 7 1 false (2*n) +
      U 7 i.val*A 7 1 (2*n-2) + C 7 1 i.val*B 7 3 1 2 (2*n-4) +
      (C 7 1 i.val-C 7 2 i.val)*mockSeries 7 3 true (2*n+10) +
      (U 7 i.val+C 7 2 i.val)*A 7 2 (2*n-6) - C 7 2 i.val*A 7 3 (2*n-8) -
      (U 7 i.val+C 7 3 i.val)*B 7 2 3 1 (2*n-12) +
      (C 7 2 i.val-C 7 3 i.val)*mockSeries 7 2 true (2*n+2) := by
  rw [rankDissection7,rhs7]
  dsimp only
  have a := (BResidue 7 1 2 3).off (2*n)
  have b := (mockResidue 7 1 false).off (2*n)
  have c := (AResidue 7 1).off (2*n-2)
  have d := (BResidue 7 3 1 2).off (2*n-4)
  have e := (mockResidue 7 3 true).off (2*n+10)
  have f := (AResidue 7 2).off (2*n-6)
  have g := (AResidue 7 3).off (2*n-8)
  have j := (BResidue 7 2 3 1).off (2*n-12)
  have k := (mockResidue 7 2 true).off (2*n+2)
  repeat' split
  all_goals grind

#print axioms AResidue
#print axioms BResidue
#print axioms mockResidue
#print axioms fullDissection5
#print axioms fullDissection7
end
end OPAC.Dissect
