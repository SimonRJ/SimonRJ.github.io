import CoreOrbitQuotient
namespace OPAC.Core.Charges
open List

def canonical (a : Five) := if 0≤a.e then a else a.T
def support (n : Nat) := distinct ((series n).map (fun t => canonical t.1.1))
def hit (j : Int) (a : Five) (t : Term) : Int :=
  if t.1.1=a ∧ (statistics t.1).1=j then 1 else 0
def theta (n : Nat) (j : Int) (a : Five) := Fibre.total (series n) (hit j a)
def kernel (n : Nat) (j : Int) (a : Five) := theta n j a-theta n j a.T
def value (n : Nat) (j i : Int) (a : Five) := delta i a * kernel n j a

theorem support_good {n : Nat} (h : n%5=4) {a : Five} (m : a∈support n) :
    a.sum=1 ∧ 0≤a.e := by
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp ((distinct_iff ..).mp m)
  have w := ((series_mem h _).mp b).1
  rw [canonical];split
  · exact ⟨w,by assumption⟩
  · exact ⟨(Five.pair _ w).1,by simp [Five.T];omega⟩

theorem anti (i : Int) (a : Five) (g : a.sum=1) : delta i a.T = -delta i a := by
  have b : a.T.L+1=a.Z := by
    simp only [Five.T,Five.L,Five.Z,Five.rho,Five.sum] at *
    omega
  have e : a.T.Z=a.L+1 := by
    rw [(a.pair g).2.2.2,(a.rotation g).2.2];omega
  rw [delta,delta,e,b];omega

theorem slot (i : Int) (a : Five) (g : a.sum=1) (u : 0≤a.e) :
    delta i a = if a.Z≤i ∧ i<a.Z+5*a.e ∧ (i-a.Z)%5=0 then 1 else 0 := by
  have := (a.rotation g).2.2
  unfold delta bar
  split <;> split <;> split <;> omega

theorem owner (i j : Int) (a : Five) (g : a.sum=1) (u : 0≤a.e) (t : Term) :
    delta i a * (hit j a t-hit j a.T t) =
      if canonical t.1.1=a then contrib j i t else 0 := by
  by_cases y : (statistics t.1).1=j
  · simp only [hit,contrib,y,and_true,ite_true]
    by_cases w : 0≤t.1.1.e
    · rw [canonical,ite_eq_left w]
      by_cases z : t.1.1=a.T
      · have s : a.e=0 := by rw [z] at w;simp only [Five.T] at w;omega
        have r : a.T=a := by cases a;simp only [Five.T] at *;simp [s]
        rw [z,r,slot i a g u]
        simp [s];omega
      · rw [ite_eq_right z]
        by_cases b : t.1.1=a
        · rw [b];simp
        · simp [b]
    · rw [canonical,ite_eq_right w,ite_eq_right (show t.1.1≠a by intro e;rw [e] at w;omega)]
      have b : t.1.1.T=a ↔ t.1.1=a.T := by
        constructor
        · intro e
          have b : t.1.1.sum=1 := by rw [←e] at g;simp only [Five.T,Five.sum] at *;omega
          rw [←e,(Five.pair _ b).2.1]
        · intro e;rw [e,(a.pair g).2.1]
      simp only [b]
      split
      · rename_i e
        rw [e,anti i a g];simp
      · simp
  · simp [hit,contrib,y]

theorem total_mul {X : Type} (l : List X) (c : Int) (f : X → Int) :
    c*Fibre.total l f = Fibre.total l (fun x => c*f x) := by
  induction l with
  | nil => simp
  | cons x l ih => rw [Fibre.step,Fibre.step,Int.mul_add,ih]

theorem paired {n : Nat} (h : n%5=4) (j i : Int) :
    quotient n j i=Fibre.total (support n) (value n j i) := by
  unfold value kernel theta
  simp only [←Fibre.totalSub,total_mul]
  rw [Fibre.totalSwap]
  apply Fibre.byTerms
  intro t m
  have b : canonical t.1.1∈support n := (distinct_iff ..).mpr
    (List.mem_map.mpr ⟨t,m,rfl⟩)
  have d : (support n).Nodup := distinct_unique _
  rw [Fibre.byTerms (support n) (g:=fun a => if canonical t.1.1=a then contrib j i t else 0)
    (fun a e => owner i j a (support_good h e).1 (support_good h e).2 t),
    Fibre.onePoint d b _ (fun _ _ ne => ite_eq_right (Ne.symm ne)),ite_eq_left rfl]

theorem off_support {n : Nat} {a : Five} (g : a.sum=1) (u : 0≤a.e) (j i : Int)
    (e : a∉support n) : value n j i a=0 := by
  unfold value kernel theta
  rw [←Fibre.totalSub,total_mul]
  apply Eq.trans (Fibre.byTerms _ (g:=fun _ => 0) _)
  · rw [Fibre.totalConst,Int.mul_zero]
  · intro t m
    have w : canonical t.1.1≠a := by
      intro z
      exact e ((distinct_iff ..).mpr (List.mem_map.mpr ⟨_,m,z⟩))
    rw [owner i j a g u t,ite_eq_right w]

#print axioms paired
#print axioms off_support
end OPAC.Core.Charges
