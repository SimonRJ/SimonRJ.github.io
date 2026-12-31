import TailWing
/-! Elementary bounds on the contributions of the small Durfee squares.
    F d = 2^(d-1) d! (d-1)! for positive d. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee.PF (delta unit)
set_option maxHeartbeats 900000

def F : Nat → Int
| 0 => 1
| 1 => 1
| d+2 => 2*((d:Int)+2)*(d+1)*F (d+1)

theorem powMono (x y : Int) (p : 0≤x) (q : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih p)
      (Int.mul_le_mul_of_nonneg_left q (Int.pow_nonneg (by omega)))

theorem firstTwo (x u : Int) (p : 0≤x) (q : 0≤u) (n : Nat) :
    x^(n+1)+u*((n:Int)+1)*x^n ≤ (x+u)^(n+1) := by
  induction n with
  | zero => simp [Int.pow_one,Int.pow_zero]
  | succ n ih =>
    calc
      _ = (x^(n+1)+u*((n:Int)+1)*x^n)*x + u*x^(n+1) := by
        rw [Int.natCast_succ,Int.pow_succ _ (n+1),Int.pow_succ _ n];grind
      _ ≤ (x+u)^(n+1)*x + u*(x+u)^(n+1) :=
        Int.add_le_add (Int.mul_le_mul_of_nonneg_right ih p)
          (Int.mul_le_mul_of_nonneg_left (powMono x (x+u) p (by omega) _) q)
      _ = _ := by rw [Int.pow_succ _ (n+1)];grind

def bump (d : Nat) : Int := (d:Int)*(d+1)-2

theorem bumpStep (d : Nat) : bump (d+1)=bump d+2*((d:Int)+1) := by
  unfold bump;rw [Int.natCast_succ];grind

theorem bumpPos (d : Nat) : 0≤bump (d+1) := by
  induction d with
  | zero => decide
  | succ d ih => rw [bumpStep (d+1)];omega

theorem bOne (t : Int) (l : 0≤t) : B 1 t ≤ 1 := by
  suffices aux : ∀ k : Nat, ∀ z : Int, z<k → B 1 z≤1 from aux (t.toNat+1) _ (by omega)
  intro k;induction k with
  | zero =>
    intro z h
    rw [bLow _ _ (by omega)]
    decide
  | succ k ih =>
    intro z h
    have c := congrFun (evenStep 0) z
    rw [delta,bZero,unit] at c
    change B 1 z-B 1 (z-2) = _ at c
    by_cases e : z=0
    · rw [bLow 1 (z-2) (by omega),ite_eq_left e] at c;omega
    rw [ite_eq_right e] at c
    have := ih (z-2) (by omega)
    omega

theorem bGeneral (d : Nat) (t : Int) (p : 0≤t) :
    F (d+1)*B (d+1) t ≤ (t+bump (d+1))^d := by
  induction d generalizing t with
  | zero =>
    rw [F,Int.one_mul,Int.pow_zero];exact bOne t p
  | succ d ih =>
    let u : Int := 2*((d:Int)+2)
    have pos : 0<u := by unfold u;omega
    have shift : bump (d+2)=bump (d+1)+u := by
      rw [bumpStep (d+1)];unfold u;omega
    suffices aux : ∀ k : Nat, ∀ z : Int, z<k → 0≤z →
        F (d+2)*B (d+2) z ≤ (z+bump (d+2))^(d+1) from aux (t.toNat+1) t (by omega) p
    intro k;induction k with
    | zero => intros;omega
    | succ k step =>
      intro z hz l
      let x := z+bump (d+1)
      have hx : 0≤x := by have := bumpPos d;unfold x;omega
      have a : F (d+2)*B (d+2) (z-u) ≤ x^(d+1) := by
        by_cases e : z-u<0
        · rw [bLow _ _ e,Int.mul_zero]
          exact Int.pow_nonneg hx
        rw [show x=z-u+bump (d+2) by unfold x;omega]
        exact step _ (by omega) (by omega)
      have b : F (d+2)*B (d+1) z ≤ u*((d:Int)+1)*x^d := by
        rw [F,Int.mul_assoc (2*((d:Int)+2)*(d+1))]
        exact Int.mul_le_mul_of_nonneg_left (ih z l)
          (Int.mul_nonneg (by omega) (by omega))
      have c := congrFun (evenStep (d+1)) z
      rw [delta,show (↑(2*(d+1+1):Nat):Int)=u by unfold u;omega] at c
      rw [show B (d+1+1) z=B (d+1+1) (z-u)+B (d+1) z by omega,Int.mul_add,
          show z+bump (d+1+1)=x+u by rw [shift];unfold x;omega]
      exact Int.le_trans (Int.add_le_add a b) (firstTwo x u hx (by omega) d)

theorem bTiny (N d : Nat) (hi : 111≤N) (p : 1≤d) (u : d≤6) :
    F d * B d ((N:Int)-↑(d*d:Nat)) ≤ ((N:Int)+4)^(d-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have sq : (d+1)*(d+1)≤6*6 := Nat.mul_le_mul u u
  have a := bGeneral d ((N:Int)-↑((d+1)*(d+1):Nat)) (by omega)
  have b := bumpPos d
  apply Int.le_trans a
  apply powMono
  · omega
  · rw [Int.natCast_mul,bump]
    grind

#print axioms bGeneral
#print axioms bTiny
end OPAC.Tail.Wing
