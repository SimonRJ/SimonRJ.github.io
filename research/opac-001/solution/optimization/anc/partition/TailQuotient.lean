import TailDrops

/-! Coefficients of division by [p] read from the upper end.
The coefficient function is always well defined as a Laurent expansion
at infinity. The convolution identity identifies it uniquely with the
coefficients of any Laurent polynomial quotient. -/
namespace OPAC.Tail
open OPAC.Port

def A (N : Nat) (i : Int) : Int :=
  ((parts N).filter fun x => decide (Modified.M N x=i)).length

def upper (N p : Nat) (i : Int) : Int :=
  ((parts N).filter fun x =>
    decide (i ≤ Modified.M N x ∧ Modified.M N x % p = i % p)).length

def C (N p : Nat) (x : Int) := upper N p (x+p-1) - upper N p (x+p)

theorem filterSplit {X : Type} (l : List X) (f g h : X → Bool)
    (s : ∀ x, f x=true ↔ g x=true ∨ h x=true)
    (d : ∀ x, g x=true → h x≠true) :
    (l.filter f).length=(l.filter g).length+(l.filter h).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have a := s x
    have b := d x
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem progression (N p : Nat) (hp : p=5 ∨ p=7) (i : Int) :
    upper N p i = A N i + upper N p (i+p) := by
  unfold upper A
  rw [←Int.natCast_add]
  apply congrArg Int.ofNat
  apply filterSplit
  · intro x
    simp only [decide_eq_true_eq]
    rcases hp with rfl|rfl <;> omega
  · intro x
    simp only [decide_eq_true_eq]
    intro u w
    have v := (of_decide_eq_true w).1
    rcases hp with rfl|rfl <;> omega

def window (c : Int → Int) (x : Int) : Nat → Int
| 0 => 0
| l+1 => window c x l + c (x-l)

theorem telescope (N p : Nat) (x : Int) (l : Nat) :
    window (C N p) x l = upper N p (x+p-l) - upper N p (x+p) := by
  induction l with
  | zero => simp [window]
  | succ l ih =>
    rw [window,ih,C,show x-(l:Int)+p-1=x+p-((l+1:Nat):Int) by omega,
      show x-(l:Int)+p=x+p-l by omega]
    omega

theorem convolution (N p : Nat) (hp : p=5 ∨ p=7) (x : Int) :
    window (C N p) x p = A N x := by
  rw [telescope,show x+(p:Int)-p=x by omega,progression N p hp x]
  omega

theorem recurrence (N p : Nat) (hp : p=5 ∨ p=7) (x : Int) :
    C N p x=A N (x+p-1)-A N (x+p)+C N p (x+p) := by
  rw [C,C,progression N p hp (x+p-1),progression N p hp (x+p),
    show x+(p:Int)-1+p=x+p+p-1 by omega]
  omega

theorem atRank (N p m : Nat) (hp : p=5 ∨ p=7) :
    C N p ((m:Int)+1-p)=a N m - a N (m+1)+C N p (m+1) := by
  rw [recurrence N p hp,show (m:Int)+1-p+p-1=m by omega,show (m:Int)+1-p+p=m+1 by omega,
    show (m:Int)+1=((m+1:Nat):Int) by omega]
  rfl

theorem upperZero (N p : Nat) (h : 4≤N) (i : Int) (b : N-1≤i) :
    upper N p i=0 := by
  have e : ((parts N).filter fun x =>
      decide (i ≤ Modified.M N x ∧ Modified.M N x % p=i % p))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨v,g⟩ := List.mem_filter.mp hx
    have c := (of_decide_eq_true g).1
    let m := (Modified.M N x).toNat
    have q : x∈adjusted N m :=
      List.mem_filter.mpr ⟨v,decide_eq_true (by unfold m;omega)⟩
    have z := outside N m h (by unfold m;omega)
    unfold a at z
    have := List.length_pos_of_mem q
    omega
  unfold upper
  rw [e];rfl

theorem zeroRight (N p : Nat) (_hp : p=5 ∨ p=7) (h : 4≤N) (x : Int)
    (b : N≤x+p-1+1) : C N p x=0 := by
  rw [C,upperZero N p h _ (by omega),upperZero N p h _ (by omega)];omega

theorem decreasing (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N)
    (hyp : RankDecreasing N) (x : Int) (b : 1≤x+p) : C N p (x+p)≤C N p x := by
  let m := (x+p-1).toNat
  have h := modifiedDecreasing N hn hyp m
  have w := atRank N p m hp
  rw [show (m:Int)+1-p=x by unfold m;omega,
      show (m:Int)+1=x+p by unfold m;omega] at w
  omega

theorem follow (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N)
    (hyp : RankDecreasing N) (x : Int) (b : 1≤x+p) (k : Nat) :
    C N p (x+(k:Int)*p)≤C N p x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,←Int.add_assoc]
    exact Int.le_trans (decreasing N p hp hn hyp _ (by
      have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg p);omega)) ih

theorem positiveSide (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N)
    (hyp : RankDecreasing N) (x : Int) (b : 1≤x+p) : 0≤C N p x := by
  have v := follow N p hp hn hyp x b N
  rw [zeroRight N p hp (by omega) _ (by rcases hp with rfl|rfl <;> omega)] at v
  exact v

#print axioms convolution
#print axioms positiveSide
end OPAC.Tail
