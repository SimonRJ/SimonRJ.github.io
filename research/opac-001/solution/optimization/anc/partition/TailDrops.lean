import TailRank

/-! The selected term in the central coefficient and the two upper
terms used at the interior starts. Only the theorem on monotonicity
takes an external rank inequality as a hypothesis. -/
namespace OPAC.Tail

def index (N p : Nat) := (N/2+p-1-p/2)/p
def chosen (N p : Nat) := p/2 + index N p * p

theorem firstIndex (N p : Nat) (hp : p=5 ∨ p=7) (hi : 16000≤N) :
    N/2≤chosen N p ∧ chosen N p<N/2+p ∧ chosen N p%p=p/2 ∧
    ∀ m, N/2≤m → m%p=p/2 → chosen N p≤m := by
  unfold chosen index
  rcases hp with rfl|rfl <;> refine ⟨by omega,by omega,by omega,?_⟩ <;>
    intro m v w <;> omega

theorem chosenDrop (N p : Nat) (hp : p=5 ∨ p=7) (hi : 16000≤N) :
    let m := chosen N p
    let t := N-1-m
    N≤2*t+14 ∧ m+4≤N ∧ a N m - a N (m+1) = g t ∧ g t > s N := by
  obtain ⟨u,v,_⟩ := firstIndex N p hp hi
  have z : N≤2*(N-1-chosen N p)+14 := by omega
  exact ⟨z,by omega,highModified N _ u (by omega),tailBound N _ hi (by omega)⟩

theorem selectedSummand (N p : Nat) (hp : p=5 ∨ p=7) (hi : 16000≤N) :
    ∃ i : Nat, i<N ∧
      a N (p/2+i*p) - a N (p/2+i*p+1) > s N := by
  obtain ⟨_,_,e,g⟩ := chosenDrop N p hp hi
  refine ⟨index N p,?_,?_⟩
  · unfold index;rcases hp with rfl|rfl <;> omega
  · change a N (chosen N p) - a N (chosen N p+1) > s N
    rw [e];exact g

theorem atLastThree (N : Nat) (h : 4≤N) (q : N/2≤N-3) :
    a N (N-3)=1 := by
  unfold a
  rw [unchanged N _ (by omega)]
  change ordinary N (N-3)=1
  rw [highRank _ _ q (by omega),show N-1-(N-3)=2 by omega]
  decide +kernel

theorem gap (N : Nat) (h : 4≤N) : rankRows N (N-2)=[] := by
  have e := highRank N (N-2) (by omega) (by omega)
  rw [show N-1-(N-2)=1 by omega,show (bare 1).length=0 by decide +kernel] at e
  apply List.eq_nil_iff_length_eq_zero.mpr
  unfold ordinary at e
  omega

theorem lastTwo (N : Nat) (h : 4≤N) : a N (N-2)=1 := by
  have e : (adjusted N (N-2)).Perm [[N]] := by
    apply (List.perm_ext_iff_of_nodup (ndAdjusted _ _) (by simp)).mpr
    intro x
    rw [memAdjusted,List.mem_singleton]
    constructor
    · rintro ⟨v,t,b⟩
      by_cases r : x=[N]
      · exact r
      rw [Modified.M,ite_eq_right r] at b
      split at b
      · omega
      · have q := memRankRows.mpr ⟨v,t,b⟩
        rw [gap N h] at q
        contradiction
    · rintro rfl
      refine ⟨⟨by omega,Nat.le_refl _,trivial⟩,by simp,?_⟩
      rw [Modified.M,ite_eq_left rfl];omega
  unfold a
  rw [e.length_eq]
  rfl

theorem outside (N m : Nat) (h : 4≤N) (r : N-1≤m) : a N m=0 := by
  have e : adjusted N m=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨v,u,g⟩ := memAdjusted.mp hx
    rw [Modified.M] at g
    split at g
    · omega
    split at g
    · omega
    rename_i ne _
    cases x with
    | nil => simp at u;omega
    | cons k l =>
      rw [List.sum_cons] at u
      simp [rank] at g
      cases l with
      | nil =>
        have q : k=N := by simpa using u
        exact ne (by simp [q])
      | cons b y => rw [List.length_cons] at g;omega
  unfold a
  rw [e];rfl

theorem finalDrop (N : Nat) (h : 4≤N) :
    a N (N-2) - a N (N-1)=1 := by
  rw [lastTwo _ h,outside _ _ h (Nat.le_refl _)]
  omega

theorem nearDrop (N p : Nat) (hp : p=5 ∨ p=7) (hi : 39≤N) :
    a N (N-2-p) - a N (N-1-p) = g (p+1) ∧
    g (p+1) = if p=5 then 2 else 3 := by
  rw [show N-1-p=N-2-p+1 by omega,highModified N (N-2-p) (by omega) (by omega),
    show N-1-(N-2-p)=p+1 by omega]
  refine ⟨rfl,?_⟩
  rcases hp with rfl|rfl <;> decide +kernel

/-- The external inequality in Bringmann, Man and Rolen, Theorem 1.6. -/
def RankDecreasing (N : Nat) :=
  ∀ m : Nat, m≤N-3 → ordinary N (m+1)≤ordinary N m

theorem modifiedDecreasing (N : Nat) (hi : 39≤N) (hyp : RankDecreasing N)
    (m : Nat) : a N (m+1) ≤ a N m := by
  by_cases low : m+4≤N
  · unfold a
    rw [unchanged N m (by omega),unchanged N (m+1) (by omega)]
    exact hyp m (by omega)
  by_cases equality : m=N-3
  · subst m
    rw [show N-3+1=N-2 by omega,lastTwo _ (by omega),atLastThree _ (by omega) (by omega)]
    omega
  by_cases endpt : m=N-2
  · subst m
    rw [lastTwo _ (by omega),outside _ _ (by omega) (by omega)]
    omega
  rw [outside N m (by omega) (by omega),outside N (m+1) (by omega) (by omega)]
  omega

#print axioms selectedSummand
#print axioms nearDrop
#print axioms finalDrop
#print axioms modifiedDecreasing
end OPAC.Tail
