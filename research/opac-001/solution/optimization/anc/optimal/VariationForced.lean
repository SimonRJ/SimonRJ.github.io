import VariationProfiles

/-! Every extremal word of optimal spread is forced as a set.
A single exceptional orbit, if permitted, has the full diameter. -/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps
variable {p K : Int}

theorem sameResidue (hp : 3 ≤ p) {o : Cycle p} {x y : Int}
    (hx : x∈o.xs) (hy : y∈o.xs) (c : x%p=y%p) : x=y := by
  have a := (repSpec hp o y).2.2
  exact (a _ hx c).trans (a _ hy rfl).symm

theorem forced (hp : 3 ≤ p) {o : Cycle p} (m : Fits o (p+1)) {j : Int}
    (lo : j∈o.xs) (hi : j+p+1∈o.xs) (x : Int) :
    x∈o.xs ↔ Exceptional p j x := by
  have subset (y : Int) (u : y∈o.xs) : Exceptional p j y := by
    have a := m j lo y u
    have b := m y u _ hi
    have q : y≠j+p := by
      intro z
      have := sameResidue hp u lo (by rw [z,Int.add_emod_right])
      omega
    have t : y≠j+1 := by
      intro z
      have := sameResidue hp hi u (by rw [show j+p+1=y+p by omega,Int.add_emod_right])
      omega
    unfold Exceptional
    omega
  refine ⟨subset x,?_⟩
  intro u
  obtain ⟨y,v,c,_⟩ := transversal hp o x
  have t := subset y v
  have a := gap c
  have b := gap c.symm
  have d := gap (x:=x+p) (p:=p) (d:=y) (by rw [Int.add_emod_right,c])
  have e := gap (x:=y+p) (p:=p) (d:=x) (by rw [Int.add_emod_right,c])
  have f := gap (x:=x+p+p) (p:=p) (d:=y) (by rw [Int.add_emod_right,Int.add_emod_right,c])
  have g := gap (x:=y+p+p) (p:=p) (d:=x) (by rw [Int.add_emod_right,Int.add_emod_right,c])
  unfold Exceptional at u t
  have z : x=y := by omega
  rw [z]
  exact v

theorem forcedEnds (hp : 3 ≤ p) {o : Cycle p} (e : Ends K o) (m : Fits o (p+1)) :
    (-K∈o.xs → ∀ x, x∈o.xs ↔ Exceptional p (-K) x) ∧
    (K∈o.xs → ∀ x, x∈o.xs ↔ Exceptional p (K-p-1) x) := by
  constructor
  · intro l
    obtain ⟨x,u,y,v,c⟩ := endsWide hp e (.inl l)
    have a := e x u
    have b := m _ l _ v
    have z : y= -K+p+1 := by omega
    rw [z] at v
    exact forced hp m l v
  · intro l
    obtain ⟨x,u,y,v,c⟩ := endsWide hp e (.inr l)
    have a := e y v
    have b := m _ u _ l
    have z : x=K-p-1 := by omega
    rw [z] at u
    exact forced hp m u (by rw [show K-p-1+p+1=K by omega];exact l)

theorem oneExceptional (hp : 3 ≤ p) {os : List (Cycle p)} (s : Support K os)
    (c : count os exceptional=1) :
    ∃ o∈os, -K∈o.xs ∧ K∈o.xs ∧ Wide o (2*K) ∧ Fits o (2*K) := by
  apply Classical.byContradiction
  intro z
  have aux (ys : List (Cycle p)) (sub : ∀ o∈ys, o∈os) :
      count ys (hit (-K))+count ys (hit K) ≤ count ys exceptional := by
    induction ys with
    | nil => simp [count]
    | cons o ys ih =>
      have b := ih (fun y m => sub y (List.mem_cons_of_mem _ m))
      have r := sub o (by simp)
      have a := s.ends o r
      have f : ¬(-K∈o.xs ∧ K∈o.xs) := by
        rintro ⟨l,h⟩
        apply z
        refine ⟨o,r,l,h,⟨-K,l,K,h,by omega⟩,?_⟩
        intro x u y v
        have := a x u
        have := a y v
        omega
      have g : hit (-K) o+hit K o ≤ exceptional o := by
        unfold hit exceptional
        by_cases t : -K∈o.xs ∨ K∈o.xs
        · obtain ⟨x,u,y,v,w⟩ := endsWide hp a t
          have j : ¬Fits o (p-1) := by intro l;have := l x u y v;omega
          rw [ite_eq_right j]
          split <;> split <;> grind
        · have t₁ : -K∉o.xs := fun m => t (.inl m)
          have t₂ : K∉o.xs := fun m => t (.inr m)
          rw [ite_eq_right t₁,ite_eq_right t₂];split <;> omega
      rw [count_cons,count_cons,count_cons];omega
  have v := aux os (fun _ m => m)
  rw [s.low,s.high,c] at v
  omega

#print axioms forced
#print axioms forcedEnds
#print axioms oneExceptional
end OPAC.Variation
