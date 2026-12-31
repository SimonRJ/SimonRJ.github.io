import VariationNormalize

/-! Positivity propagation in square size. The sole negative coefficient
at the centre is absorbed by the first coefficient of rank one. -/
namespace OPAC.Durfee

def lower (m : Nat) (n : Int) : Int :=
  if m=0 ∧ n=1 then -1 else if n=m then 1 else 0

def StrongT (d : Nat) :=
  (∀ m n, lower m n≤TZ d m n) ∧ 1≤TZ d 1 3 ∧
  1≤TZ d 1 (d+3:Int) ∧ 1≤TZ d 0 (2*d+3:Int)

theorem lowerPos (m : Nat) (n : Int) : 0≤lower (m+1) n := by
  unfold lower;split <;> try split
  all_goals omega

theorem stepC (d : Nat) (s : StrongT d) (m : Nat) (n : Int) :
    lower m n≤CZ (d+1) m n := by
  induction m generalizing n with
  | zero => rw [central];exact s.1 _ _
  | succ m ih =>
    rw [lateral]
    have u := ih (n-(d+1:Int))
    have a := s.1 (m+1) n
    have b := s.1 (m+1) (n-(d+1:Int))
    have w : 0≤lower m (n-(d+1:Int))+lower (m+1) (n-(d+1:Int)) := by
      unfold lower
      split <;> repeat' first | split | omega
    omega

theorem stepT (d : Nat) (s : StrongT d) (m : Nat) (n : Int) :
    CZ (d+1) m n≤TZ (d+1) m n := by
  suffices ∀ k : Nat, ∀ (j : Nat) (i : Int), i<k →
      CZ (d+1) j i≤TZ (d+1) j i from this (n.toNat+1) m n (by omega)
  intro k
  induction k with
  | zero =>
    intro j i u
    rw [lowC _ _ _ (by omega),lowT _ _ _ (by omega)];omega
  | succ k ih =>
    intro j i u
    let y := i-((d+1:Nat)+1:Int)
    have q := ih (j+1) y (by unfold y;omega)
    have z := recT (d+1) j i
    rw [show i-(2*↑(d+1:Nat)+1)=y-(d+1:Int) by unfold y;omega] at z
    have a := lateral d j y
    have b := Int.le_trans (lowerPos j y) (s.1 (j+1) y)
    have c := Int.le_trans (lowerPos j (y-(d+1:Int))) (s.1 (j+1) _)
    unfold y at *
    omega

theorem advanceT (d : Nat) (s : StrongT d) : StrongT (d+1) := by
  have ord (m : Nat) (n : Int) : lower m n≤TZ (d+1) m n :=
    Int.le_trans (stepC d s m n) (stepT d s m n)
  refine ⟨ord,?_,?_,?_⟩
  · apply Int.le_trans _ (stepT d s 1 3)
    rw [lateral d 0 3, Nat.zero_add]
    have u := stepC d s 0 (3-(d+1:Int))
    have a := s.2.1
    have b := s.1 1 (3-(d+1:Int))
    unfold lower at u b
    split at u <;> repeat' first | split at u | split at b | omega
  · apply Int.le_trans _ (stepT d s 1 _)
    rw [lateral d 0 _,show (↑(d+1:Nat):Int)+3-(d+1)=3 by omega,Nat.zero_add]
    have u := stepC d s 0 3
    have a := s.2.1
    have b := Int.le_trans (lowerPos 0 (↑(d+1:Nat)+3:Int)) (s.1 1 _)
    have : 0≤lower 0 3 := by decide
    omega
  · let i : Int := 2*↑(d+1:Nat)+3
    have z := recT (d+1) 0 i
    rw [show i-(↑(d+1:Nat)+1:Int)=d+3 by unfold i;omega,
      show i-(2*↑(d+1:Nat)+1:Int)=2 by unfold i;omega] at z
    rw [Nat.zero_add] at z
    have q := stepT d s 1 (d+3:Int)
    have a := lateral d 0 (d+3:Int)
    rw [show (d+3:Int)-(d+1:Int)=2 by omega,Nat.zero_add] at a
    have b := Int.le_trans (lowerPos 0 2) (s.1 1 _)
    have p := stepC d s 0 i
    have w : 0≤lower 0 i := by unfold lower i;split <;> repeat' first | split | omega
    have v := s.2.2.1
    unfold i at *
    omega

/- A structural recursion used only to certify the three small surpluses.
It avoids unfolding the well-founded recursion for the unnormalised series. -/
def testC (d : Nat) (u : GZ) : GZ
 | 0 => u 0
 | m+1 => fun n => if n<0 then 0 else
    testC d u m (n-(d+1:Int))+u (m+1) n+u (m+1) (n-(d+1:Int))

def testT (d : Nat) (u : GZ) : Nat → GZ
 | 0 => fun _ _ => 0
 | k+1 => fun m n => if n<0 then 0 else
     testC d u m n-testC d u m (n-(2*(d+1:Int)+1))+
     testT d u k (m+1) (n-(d+2:Int))

def test : Nat → GZ
 | 0 => fun m n => (if m=0 ∧ n=0 then 1 else 0) - (if m=0 ∧ n=1 then 1 else 0)
 | d+1 => fun m n => testT d (test d) (n.toNat+1) m n

theorem testCspec (d : Nat) : testC d (TZ d)=CZ (d+1) := by
  funext m
  induction m with
  | zero => exact funext fun n => (central d n).symm
  | succ m ih =>
    funext n
    simp only [testC]
    split
    · rw [lowC _ _ _ (by omega)]
    · rw [ih,lateral]

theorem testTspec (d k m : Nat) (n : Int) (h : n<k) :
    testT d (TZ d) k m n=TZ (d+1) m n := by
  induction k generalizing m n with
  | zero => rw [lowT _ _ _ (by omega)];rfl
  | succ k ih =>
    simp only [testT]
    split
    · rw [lowT _ _ _ (by omega)]
    · rw [testCspec,ih _ _ (by omega)]
      have a := recT (d+1) m n
      rw [show (n-(↑(d+1:Nat)+1):Int)=n-(d+2:Int) by omega,
        show n-(2*↑(d+1:Nat)+1)=n-(2*(d+1:Int)+1) by omega] at a
      omega

theorem testspec (d : Nat) : test d=TZ d := by
  induction d with
  | succ d ih => rw [test,ih];exact funext fun m => funext fun n => testTspec d _ _ _ (by omega)
  | zero =>
    suffices ∀ k : Nat, ∀ m n, n<(k:Int) → test 0 m n=TZ 0 m n by
      exact funext fun m => funext fun n => this (n.toNat+1) m n (by omega)
    intro k
    induction k with
    | zero =>
      intro m n h
      rw [lowT _ _ _ (by omega)]
      simp [test,show n≠0 by omega,show n≠1 by omega]
    | succ k ih =>
      intro m n h
      have a := recT 0 m n
      rw [←ih (m+1) _ (by omega)] at a
      simp [test,CZ,rho,factorsQ,DZ,show n-1=0 ↔ n=1 by omega] at a
      simp only [test]
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extras : 1≤TZ 5 1 3 ∧ 1≤TZ 5 1 8 ∧ 1≤TZ 5 0 13 := by
  rw [←testspec]
  decide +kernel

def controlled (m a : Nat) (f : QSeq) :=
  (∀ n, lower m n≤f n) ∧ (m=0 → 1≤f a)

theorem peel (m a : Nat) (pos : 2≤a) (g : QSeq)
    (l : ∀ i,i<0 → g i=0) (q : controlled m (a+1) (atomQ a g)) :
    controlled m a g := by
  have z (n : Int) : lower m n≤g n := by
    suffices ∀ k : Nat, ∀ i : Int, i<k → lower m i≤g i from
      this (n.toNat+1) n (by omega)
    intro k
    induction k with
    | zero =>
      intro i u
      rw [l _ (by omega)]
      unfold lower;split <;> repeat' first | split | omega
    | succ k ih =>
      intro i u
      have v := ih (i-a) (by omega)
      have w := q.1 i
      unfold atomQ at w
      by_cases b : m=0 ∧ i-a=1
      · have y := q.2 b.1
        unfold atomQ at y
        rw [show (↑(a+1:Nat):Int)=i by omega] at y
        unfold lower at v ⊢
        split at v <;> repeat' first | split at v | split | omega
      · have t : 0≤lower m (i-a) := by unfold lower;rw [ite_eq_right b];split <;> omega
        omega
  refine ⟨z,?_⟩
  intro e
  subst m
  have v := z 0
  have w := q.1 a
  unfold atomQ at w
  rw [Int.sub_self] at w
  unfold lower at v w
  simp only [Int.natCast_zero,show (↑a:Int)≠1 by omega,show (↑a:Int)≠0 by omega] at w
  simp at v w
  omega

theorem peelAll (d k m : Nat) (hd : 2≤d)
    (u : controlled m (d+k+1) (factorsQ d k (DZ d m))) :
    controlled m (d+1) (DZ d m) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    apply ih
    exact peel m (d+k+1) (by omega) _ (factorsLow _ _ _ (lowD d m)) u

def T5bound := ∀ m n : Nat,
  (if m=0 ∧ n=1 then (-1:Int) else if n=m then 1 else 0)≤T 5 m n

theorem allT (base : T5bound) (d : Nat) (hd : 5≤d) : StrongT d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction j with
  | zero =>
    refine ⟨?_,extras⟩
    intro m n
    by_cases u : n<0
    · rw [lowT _ _ _ u]
      unfold lower;split <;> repeat' first | split | omega
    · have w := base m n.toNat
      unfold T at w
      rw [Int.toNat_of_nonneg (by omega)] at w
      unfold lower
      split at w <;> repeat' first | split at w | split | omega
  | succ j ih => exact advanceT (5+j) ih

theorem largeDropZ (base : T5bound) (d : Nat) (hd : 6≤d) (m : Nat) (n : Int) :
    lower m n≤DZ d m n := by
  apply (peelAll d d m (by omega) _).1 n
  change controlled m (d+d+1) (CZ d m)
  cases d with
  | zero => omega
  | succ d =>
    have s := allT base d (by omega)
    refine ⟨stepC d s m,?_⟩
    intro e
    subst m
    rw [central,show (↑(d+1+(d+1)+1:Nat):Int)=2*d+3 by omega]
    exact s.2.2.2

theorem largeDrop (base : T5bound) (d : Nat) (hd : 6≤d) (m n : Nat) :
    (if m=0 ∧ n=1 then (-1:Int) else if n=m then 1 else 0)≤D d m n := by
  have z := largeDropZ base d hd m n
  unfold D
  unfold lower at z
  split at z <;> repeat' first | split at z | split | omega

#print axioms extras
#print axioms largeDrop
end OPAC.Durfee
