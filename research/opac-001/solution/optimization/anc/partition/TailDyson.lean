import TailActions

/-! A kernel-evaluable version of the exact rank count in Section 9.
The partition numbers use the elementary largest-part recurrence.
The recurrence for ranks comes from the two directions of Dyson's map. -/
namespace OPAC.Tail
open OPAC.Port

def pAux : Nat → Nat → Nat → Nat
| 0,_,_ => 0
| _+1,0,_ => 1
| _+1,_+1,0 => 0
| f+1,n+1,b+1 =>
  (if b≤n then pAux f (n-b) (b+1) else 0) + pAux f (n+1) b

theorem pAuxSpec (f n b : Nat) : pAux f n b=(enumP f n b).length := by
  induction f generalizing n b with
  | zero => rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [pAux,enumP,List.length_append]
        split <;> simp [ih]

def pNum (n : Nat) := pAux (2*n+1) n n
theorem pNumSpec (n : Nat) : pNum n=P n := pAuxSpec _ _ _

def above (n m : Nat) := (parts n).filter fun x => decide ((m:Int)≤rank x)
def below (n m : Nat) := (parts n).filter fun x => decide (rank x≤m)

theorem memAbove {x : Shape} {n m : Nat} :
    x∈above n m ↔ IsPart x ∧ x.sum=n ∧ (m:Int)≤rank x := by
  simp [above,partsEq,and_assoc]

theorem memBelow {x : Shape} {n m : Nat} :
    x∈below n m ↔ IsPart x ∧ x.sum=n ∧ rank x≤m := by
  simp [below,partsEq,and_assoc]

theorem dyIn {n m : Nat} {x : Shape} (h : m<n) (u : x∈below (n-1-m) (m+2)) :
    dy (m+2 : Int) x ∈ above n m ∧ undy (m+2 : Int) (dy (m+2 : Int) x)=x := by
  obtain ⟨v,w,e⟩ := memBelow.mp u
  obtain ⟨a,b,c,d,_⟩ := dySpec ((m:Int)+2) _ v (by omega) (.inr (by omega))
  exact ⟨memAbove.mpr ⟨a,by omega,by omega⟩,d⟩

theorem dyOut {n m : Nat} {x : Shape} (h : m<n) (u : x∈above n m) :
    undy ((m:Int)+2) x ∈ below (n-1-m) (m+2) ∧ dy ((m:Int)+2) (undy ((m:Int)+2) x)=x := by
  obtain ⟨v,w,e⟩ := memAbove.mp u
  have ne : x≠[] := by intro c;rw [c,List.sum_nil] at w;omega
  obtain ⟨a,b,c,d⟩ := undySpec ((m:Int)+2) _ v (by omega) (.inl ne)
  have z := (dySpec ((m:Int)+2) _ a b d).2.2.1
  rw [c] at z
  exact ⟨memBelow.mpr ⟨a,by omega,by omega⟩,c⟩

theorem dyCount (n m : Nat) (h : m<n) :
    (above n m).length=(below (n-1-m) (m+2)).length := by
  have a : ((below (n-1-m) (m+2)).map (dy ((m:Int)+2))).Nodup := by
    apply ndMap (List.Pairwise.filter _ (ndParts _))
    intro x vx y vy eq
    have b := (dyIn h vx).2
    rw [eq,(dyIn h vy).2] at b
    exact b.symm
  have t := (List.perm_ext_iff_of_nodup a
    (show (above n m).Nodup from List.Pairwise.filter _ (ndParts _))).mpr (by
      intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (dyIn h hy).1
      · intro v
        exact ⟨_,dyOut h v⟩)
  have z := t.length_eq
  rw [List.length_map] at z
  exact z.symm

theorem recAbove (n m : Nat) (h : m<n) :
    (above n m).length+(above (n-1-m) (m+3)).length=P (n-1-m) := by
  rw [dyCount n m h]
  symm
  unfold below above P
  have u : (parts (n-1-m)).filter (fun _ => true) = parts (n-1-m) := by simp
  conv => lhs; rw [←u]
  apply filterSplit
  · intro x
    simp;omega
  · intro x
    simp only [decide_eq_true_eq]
    intro e w
    have := of_decide_eq_true w;omega

theorem rankSplit (n m : Nat) :
    (above n m).length=(rankRows n m).length+(above n (m+1)).length := by
  apply filterSplit
  · intro x
    simp only [decide_eq_true_eq];omega
  · intro x
    simp only [decide_eq_true_eq]
    intro e w
    have := of_decide_eq_true w;omega

theorem noAbove (n m : Nat) (h : n≤m) (b : 0<m) : above n m=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x v
  obtain ⟨u,w,e⟩ := memAbove.mp v
  cases x with
  | nil => simp [rank] at e;omega
  | cons k l => simp [rank] at e;rw [List.sum_cons] at w;omega

def bNum : Nat → Nat → Nat → Nat
| 0,_,_ => 0
| f+1,n,m => if m<n then pNum (n-1-m)-bNum f (n-1-m) (m+3) else 0

theorem bNumSpec (f n m : Nat) (b : n<f) (t : 0<n ∨ 0<m) :
    bNum f n m=(above n m).length := by
  induction f generalizing n m with
  | zero => omega
  | succ f ih =>
    rw [bNum]
    split
    · rename_i h
      rw [pNumSpec,ih _ _ (by omega) (by omega)]
      have := recAbove n m h
      omega
    · rw [noAbove _ _ (by omega) (by omega)]
      rfl

def rNum (n m : Nat) : Int := (bNum (n+1) n m:Int) - bNum (n+1) n (m+1)
theorem rNumSpec (n m : Nat) (h : 0<n) : rNum n m=ordinary n m := by
  rw [rNum,bNumSpec _ _ _ (by omega) (.inl h),bNumSpec _ _ _ (by omega) (.inl h)]
  have := rankSplit n m
  unfold ordinary;omega

def aNum (n m : Nat) : Int :=
  if m+1≥n then 0 else if m+2=n then 1 else rNum n m

theorem aNumSpec (n m : Nat) (h : 4≤n) : aNum n m=a n m := by
  rw [aNum]
  split
  · exact (outside n m h (by omega)).symm
  split
  · rw [show m=n-2 by omega,lastTwo _ h]
  · rw [rNumSpec _ _ (by omega),a,unchanged _ _ (by omega)]
    rfl

#print axioms recAbove
#print axioms aNumSpec
end OPAC.Tail
