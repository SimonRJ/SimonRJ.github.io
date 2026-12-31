import TailVectors

/-! Reading all adjacent differences at once. The high bit of a digit
records the sign after biasing by half the radix. The coefficient bound
ensures the additions and subtraction act without inter-digit carries. -/
namespace OPAC.Tail.Packed

def half (K : Nat) := 2^(K+1)
def radix (K : Nat) := 2^(K+2)

theorem double (K : Nat) : radix K=2*half K := by
  unfold radix half;rw [Nat.pow_succ,Nat.mul_comm]

theorem positive (K : Nat) : 0<half K := Nat.pow_pos (by omega)
theorem basePos (K : Nat) : 1<radix K := by
  rw [double];have := positive K;omega

theorem geomSeries (B k : Nat) (g : 1<B) :
    geom B k=series B (fun _ => 1) k := by
  induction k with
  | zero => simp [series,geom]
  | succ k ih =>
    have e := geomLaw g k
    have f := geomLaw g (k+1)
    rw [Nat.pow_succ] at f
    have w : (B-1)*geom B (k+1)=(B-1)*(geom B k+B^k) := by
      have h := Nat.mul_le_mul_right (B^k) (show 1≤B by omega)
      rw [Nat.one_mul] at h
      have z := Nat.pow_pos (n:=k) (show 0<B by omega)
      rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul,Nat.sub_mul,Nat.one_mul,
        Nat.one_mul,Nat.one_mul]
      rw [Nat.mul_comm (B^k)] at f
      omega
    have q := Nat.mul_left_cancel (show 0<B-1 by omega) w
    rw [q,ih,series,Nat.mul_one]

theorem constSeries (B k r : Nat) (g : 1<B) :
    r*geom B k=series B (fun _ => r) k := by
  rw [geomSeries _ _ g,←scaleSeries]
  simp

theorem cutoff (B k d r : Nat) (g : 1<B) (h : d≤k) :
    r*(geom B k-geom B d)=series B (fun i => if d≤i then r else 0) k := by
  rw [Nat.mul_sub,constSeries _ _ _ g,constSeries _ _ _ g]
  induction k with
  | zero =>
    rw [show d=0 by omega];rfl
  | succ k ih =>
    by_cases u : d=k+1
    · subst d
      have y (n : Nat) (h : n≤k+1) :
          series B (fun i => if k+1≤i then r else 0) n=0 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [series,ite_eq_right (by omega),Nat.mul_zero,Nat.add_zero];exact ih (by omega)
      rw [Nat.sub_self,y _ (Nat.le_refl _)]
    · have z : d≤k := by omega
      have non : series B (fun _ => r) d≤series B (fun _ => r) k := by
        clear ih u h
        induction k with
        | zero => rw [show d=0 by omega];exact Nat.le_refl _
        | succ k ih =>
          by_cases a : d=k+1
          · rw [a];exact Nat.le_refl _
          · rw [show series B (fun _ => r) (k+1)=series B (fun _ => r) k+B^k*r by rfl]
            exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
      rw [series,show series B (fun i => if d≤i then r else 0) (k+1)=
        series B (fun i => if d≤i then r else 0) k+B^k*(if d≤k then r else 0) by rfl,
        ite_eq_left z,←ih z]
      omega

def bitPos (K n : Nat) := (K+2)*n+(K+1)

theorem bitLaw (K w n : Nat) :
    w.testBit (bitPos K n) = decide (digit (radix K) w n/half K=1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,bitPos,Nat.pow_add,Nat.pow_mul,
    ←Nat.div_div_eq_div_mul,←Nat.mod_mul_right_div_self]
  have u : half K*2=radix K := by rw [double,Nat.mul_comm]
  change decide (w / (radix K)^n % (half K*2) / half K = 1) = _
  rw [u];rfl

def marks (K d : Nat) := half K * (geom (radix K) K - geom (radix K) d)

theorem marked {K n d : Nat} (u : d≤n) (h : n<K) :
    (marks K d).testBit (bitPos K n)=true := by
  have b := basePos K
  have p := positive K
  rw [bitLaw,marks,cutoff _ _ _ _ b (by omega),readSeries (by omega) _ h,ite_eq_left u]
  · simp [Nat.div_self p]
  · intro i _
    rw [double]
    split <;> omega

def biased (K m n : Nat) := half K + cumulative m n + cumulative (m+2) n -
  2*cumulative (m+1) n

theorem smallDigit {K n : Nat} (h : n<K) (m : Nat) :
    2*cumulative m n < half K := by
  have w := Nat.lt_of_le_of_lt (Nat.le_trans (cumulativeBound m n) (pBound n))
    (Nat.pow_lt_pow_right (show 1<2 by omega) h)
  unfold half;rw [Nat.pow_succ];omega

theorem biasBound {K n : Nat} (h : n<K) (m : Nat) : biased K m n<radix K := by
  have a := smallDigit h m
  have b := smallDigit h (m+2)
  rw [biased,double];omega

theorem biasSeries (K m : Nat) :
    series (radix K) (biased K m) K =
      half K*geom (radix K) K + series (radix K) (cumulative m) K +
      series (radix K) (cumulative (m+2)) K - 2*series (radix K) (cumulative (m+1)) K := by
  rw [constSeries _ _ _ (basePos K)]
  suffices ∀ k, k≤K → series (radix K) (biased K m) k +
      2*series (radix K) (cumulative (m+1)) k =
      series (radix K) (fun _ => half K) k + series (radix K) (cumulative m) k +
      series (radix K) (cumulative (m+2)) k by
    have := this K (Nat.le_refl _)
    omega
  intro k
  induction k with
  | zero => simp [series]
  | succ k ih =>
    intro h
    have q := ih (by omega)
    have a : biased K m k+2*cumulative (m+1) k=
        half K + cumulative m k + cumulative (m+2) k := by
      have := smallDigit (K:=K) (n:=k) (by omega) (m+1)
      unfold biased;omega
    have b := congrArg (fun y => radix K ^k*y) a
    rw [Nat.mul_add,Nat.mul_add (radix K^k) (half K+cumulative m k),
      Nat.mul_add (radix K^k) (half K),Nat.mul_left_comm _ 2] at b
    rw [series,series,series,series,series,Nat.mul_add 2]
    omega

theorem testCorrect {K n m d : Nat} (h : n<K) (u : d≤n) (p : 0<n)
    (e : (marks K d &&& series (radix K) (biased K m) K)=marks K d) :
    ordinary n (m+1) ≤ ordinary n m := by
  have b := congrArg (fun w => w.testBit (bitPos K n)) e
  rw [Nat.testBit_and,marked u h,Bool.true_and,bitLaw,readSeries
      (Nat.lt_trans (by omega) (basePos K)) (fun _ r => biasBound r m) h] at b
  have v := of_decide_eq_true b
  have q : half K ≤ biased K m n := by
    by_cases g : biased K m n < half K
    · rw [Nat.div_eq_of_lt g] at v;omega
    · omega
  simp only [biased,cumulative,ite_eq_right (show n≠0 by omega)] at q
  have z := rankSplit n m
  have t := rankSplit n (m+1)
  rw [show m+1+1=m+2 by omega] at t
  have := positive K
  unfold ordinary;omega

#print axioms testCorrect
end OPAC.Tail.Packed
