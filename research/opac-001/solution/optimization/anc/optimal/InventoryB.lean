import Shape
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z Y' Z' : Type} {A : World X} {F : Bij X X} {h : Nat}
variable {B : World Y} {D : World Z} {B' : World Y'} {D' : World Z'}

theorem limitedCount (D : World Z) (N : Nat) : Fibre.total (span N) D.n ≤ (D.all.length:Int) := by
  unfold World.n num
  rw [totalSwap (span N) D.all (fun i x => ind (D.wt x=i))]
  have v (x : Z) : Fibre.total (span N) (fun i => ind (D.wt x=i)) ≤ 1 := by
    by_cases m : D.wt x∈span N
    · rw [onePoint (ndSpan N) m _ (by intro i _ ne;exact no (Ne.symm ne)),yes rfl]
      exact Int.le_refl _
    · rw [byTerms _ (g:=fun _ => 0) (by intro i mi;exact no (fun e => m (e.symm ▸ mi))),totalConst]
      omega
  have := totalLE D.all v
  rwa [totalConst,Int.mul_one] at this

theorem fullCount (D : World Z) {N : Nat} (lim : limit D.n N) :
    Fibre.total (span N) D.n = (D.all.length:Int) := by
  unfold World.n num
  rw [totalSwap (span N) D.all (fun i x => ind (D.wt x=i))]
  have v (x : Z) : Fibre.total (span N) (fun i => ind (D.wt x=i)) = 1 := by
    have m := spanMem.mpr (every D lim x)
    rw [onePoint (ndSpan N) m _ (by intro i _ ne;exact no (Ne.symm ne)),yes rfl]
  rw [byTerms D.all (g:=fun _ => 1) (fun x _ => v x),totalConst,Int.mul_one]

theorem tightCount (D : World Z) {N : Nat} {d : Int → Int} (lim : limit d N)
    (le : ∀ i, d i≤D.n i) (eq : Fibre.total (span N) d=(D.all.length:Int)) : D.n=d := by
  have uniform (l : List Int) (nd : l.Nodup) (z : Fibre.total l d=(D.all.length:Int)) (i : Int) (mi : i∈l)
      (v : Fibre.total l D.n ≤ (D.all.length:Int)) : D.n i=d i := by
    have a := totalLE l (f:=fun j => if j=i then D.n i else d j) (g:=D.n)
      (by intro j;split;next e => rw [e];exact Int.le_refl _
          exact le _)
    have t : Fibre.total l (fun j => (if j=i then D.n i else d j)-d j)=D.n i-d i := by
      rw [onePoint nd mi _ (by intro j _ ne;simp [ne])];simp
    rw [totalSub] at t
    have := le i;omega
  funext i
  by_cases m : i∈span N
  · exact uniform _ (ndSpan N) eq i m (limitedCount D N)
  · have e := lim i (by rw [spanMem] at m;omega)
    have a : Fibre.total (i::span N) D.n ≤ (D.all.length:Int) := by
      unfold World.n num
      rw [totalSwap (i::span N) D.all (fun j x => ind (D.wt x=j))]
      have v (x : Z) : Fibre.total (i::span N) (fun j => ind (D.wt x=j)) ≤ 1 := by
        by_cases p : D.wt x∈i::span N
        · rw [onePoint (List.nodup_cons.mpr ⟨m,ndSpan N⟩) p _ (by intro j _ ne;exact no (Ne.symm ne)),yes rfl]
          exact Int.le_refl _
        · rw [byTerms _ (g:=fun _ => 0) (by intro j mj;exact no (fun e => p (e.symm ▸ mj))),totalConst];omega
      have := totalLE D.all v
      rwa [totalConst,Int.mul_one] at this
    exact uniform _ (List.nodup_cons.mpr ⟨m,ndSpan N⟩) (by rw [Fibre.step,e,eq,Int.zero_add]) i (by simp) a

theorem inventoryB {Q : Int → Int} {N : Nat} (big : 1≤h) (u : A.Iso (deck big B D))
    (fin : limit Q N) (eq : A.n=expand h 1 Q)
    (cost : Cost A (turn u.toBij)=price A h (Dsum Q A.s N)) :
    B.n=rest Q A.s ∧ D.n=defect Q A.s ∧ B.s=min A.s (B.n 0) ∧ D.s=A.s-B.s := by
  obtain ⟨a,s⟩ := World.Iso.invariants _ _ u
  rw [deckFixed] at s
  have cs : Q=combine B.n D.n := by
    apply expandInjective (h:=h) (by decide : (0:Int)<1) ⟨N,fin⟩
    · obtain ⟨r,k⟩ := bounded B
      obtain ⟨t,w⟩ := bounded D
      refine ⟨r+t+1,fun i z => ?_⟩
      unfold combine
      rw [k _ (by omega),w _ (by omega),w _ (by omega),w _ (by omega)]
      decide
    · funext i;rw [←eq,a,deckHist,expanded]
  have cap : A.s≤B.n 0+D.n 0 := by have := B.capacity;have := D.capacity;omega
  have low := (fromCounts (B:=Q) (C:=B.n) (T:=D.n) (fun _ => numPos _ _) (fun _ => numPos _ _)
    D.evenN (fun i => by rw [cs];unfold combine;omega) cap).1
  rw [allocateCost big u] at cost
  unfold price Dsum at cost
  have hp : 3≤modulus h := by unfold modulus period;omega
  have z := Int.eq_of_mul_eq_mul_left (by omega : 2*(modulus h-1)≠0) cost
  have di : D.n=defect Q A.s := tightCount D (N:=N)
    (by intro i e;simp [defect,fin _ e,show i≠0 by omega]) low (by omega)
  have bi : B.n=rest Q A.s := by
    funext i
    have e := congrFun cs i
    rw [di] at e
    unfold combine at e
    unfold rest;omega
  refine ⟨bi,di,?_,by omega⟩
  have x := B.capacity
  have y := D.capacity
  have v : 0≤B.s := numPos _ _
  have w : 0≤D.s := numPos _ _
  have b := congrFun bi 0
  have d := congrFun di 0
  have p := parity ⟨N,fin⟩ eq
  unfold rest defect at b
  simp only [defect,ite_true] at d
  omega
#print axioms inventoryB
