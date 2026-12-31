import CoreBoundary
import Slots
namespace OPAC.Core.Charges
open List
namespace Five

def shuffle (x : Five) : Five := ⟨x.e,x.c,x.d,x.a,x.b⟩
def invRho (x : Five) : Five := ⟨x.b,x.c,x.d,x.e,x.a⟩
def unshuffle (x : Five) : Five := ⟨x.d,x.e,x.b,x.c,x.a⟩

theorem rhoBG (x j : Five) (g : x.sum=1) :
    bgTheta x.rho j.shuffle=bgTheta x j := by
  unfold sum at g
  have s0 : sign (x.e+x.d)=sign (-x.d-x.e) := by
    unfold sign;split <;> split <;> omega
  have s1 : -sign (-x.e+x.a+x.d)=sign (-x.b+x.c) := by
    unfold sign;split <;> split <;> omega
  have s2 : sign (-x.a+x.b)= -sign (-x.c+x.d-x.e) := by
    unfold sign;split <;> split <;> omega
  have s3 : -sign (-x.b+x.c-x.d)=sign (x.a+x.e) := by
    unfold sign;split <;> split <;> omega
  have s4 : sign (-x.c-x.d)= -sign (-x.a+x.b+x.e) := by
    unfold sign;split <;> split <;> omega
  simp only [bgTheta,beta,linear,charge,rho,shuffle,s0,
    show sign (-x.e+x.a+x.d)= -sign (-x.b+x.c) by omega,s2,
    show sign (-x.b+x.c-x.d)= -sign (x.a+x.e) by omega,s4,Int.neg_mul]
  omega

theorem shuffleEnergy (j : Five) : j.shuffle.energy=j.energy := by
  simp only [shuffle,energy,sq,sum];omega
end Five

def R (t : Term) : Term := ((t.1.1.rho,t.1.2.shuffle),t.2)
def undoR (t : Term) : Term := ((t.1.1.invRho,t.1.2.unshuffle),t.2)
theorem Rlegal {n : Nat} {t : Term} (h : t.1.1.sum=1) :
    legal n (R t) ↔ legal n t := by
  simp only [legal,R,(t.1.1.rotation h).1,(t.1.1.rotation h).2.1,Five.shuffleEnergy,h]

theorem rotPerm {n : Nat} (h : n%5=4) : ((series n).map R).Perm (series n) := by
  have d : (series n).Nodup := term_nd (by decide : 0<10) h
  have b (x : Term) : undoR (R x)=x := rfl
  have w := Fibre.ndmap d (f:=R) (fun x y e => (b x).symm.trans ((congrArg undoR e).trans (b y)))
  apply (List.perm_ext_iff_of_nodup w d).mpr
  intro x
  rw [List.mem_map,series_mem h]
  constructor
  · rintro ⟨t,m,rfl⟩
    have u := (series_mem h _).mp m
    exact (Rlegal u.1).mpr u
  · intro g
    have a : (undoR x).1.1.sum=1 := by
      have := g.1
      simp only [undoR,Five.invRho,Five.sum] at *
      omega
    exact ⟨undoR x,(series_mem h _).mpr ((Rlegal a).mp g),rfl⟩

def bar (i z : Int) : Int := if z≤i ∧ z%5=i%5 then 1 else 0
def leftMark (i z : Int) : Int := if z≤i then 1 else 0

set_option maxHeartbeats 1200000 in
theorem barSum (i z : Int) :
    bar i z + bar (i-1) z + bar (i-2) z + bar (i-3) z + bar (i-4) z=leftMark i z := by
  unfold bar leftMark
  split <;> split <;> split <;> split <;> split <;> split <;> omega

def delta (i : Int) (a : Five) := bar i a.Z - bar i (a.L+1)
def contrib (j i : Int) (t : Term) :=
  if (statistics t.1).1=j then delta i t.1.1 else 0
def quotient (n : Nat) (j i : Int) := Fibre.total (series n) (contrib j i)
def markTerm (j i : Int) (t : Term) :=
  if (statistics t.1).1=j then leftMark i (statistics t.1).2 else 0

theorem step_sum (j i : Int) (t : Term) (h : t.1.1.sum=1) :
    contrib j i t+contrib j (i-1) t+contrib j (i-2) t+
      contrib j (i-3) t+contrib j (i-4) t =
      markTerm j i (R t) - markTerm j (i-1) t := by
  simp only [contrib,markTerm,statistics,R,Five.rhoBG _ _ h]
  split
  · have v := barSum i t.1.1.Z
    have u := barSum i (t.1.1.L+1)
    have e : leftMark i (t.1.1.L+1)=leftMark (i-1) t.1.1.L := by
      unfold leftMark;split <;> split <;> omega
    rw [e] at u
    unfold delta Five.Z at *
    omega
  · omega

theorem marks (l : List Term) (j i : Int) :
    Fibre.total l (markTerm j i)-Fibre.total l (markTerm j (i-1)) =
    ((l.map fun t => statistics t.1).count (j,i):Int) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [Fibre.step,Fibre.step,List.map_cons,List.count_cons]
    simp only [markTerm,leftMark,beq_iff_eq,Prod.ext_iff]
    split <;> split <;> try split
    all_goals first | omega | split <;> omega

theorem multiplied {n : Nat} (h : n%5=4) (j i : Int) :
    (((series n).map fun t => statistics t.1).count (j,i):Int) =
      quotient n j i+quotient n j (i-1)+quotient n j (i-2)+
      quotient n j (i-3)+quotient n j (i-4) := by
  have a : Fibre.total ((series n).map R) (markTerm j i)=Fibre.total (series n) (markTerm j i) :=
    Fibre.permSum ((rotPerm h).map _)
  rw [←marks,←a,Fibre.totalMap,←Fibre.totalSub]
  unfold quotient
  rw [←Fibre.totalAdd,←Fibre.totalAdd,←Fibre.totalAdd,←Fibre.totalAdd]
  exact Fibre.byTerms _ (fun t m => (step_sum j i t ((series_mem h t).mp m).1).symm)

theorem sufficient (g : ∀ n : Nat, n%5=4 → ∀ j i : Int, 0≤quotient n j i) :
    LatticePositivity := by
  intro n h j
  refine ⟨fun i => (quotient n j i).toNat,?_⟩
  intro i
  have := multiplied h j i
  have := g n h j i
  have := g n h j (i-1)
  have := g n h j (i-2)
  have := g n h j (i-3)
  have := g n h j (i-4)
  dsimp only
  omega

#print axioms multiplied
end OPAC.Core.Charges
