import Certificates
namespace OPAC
def width (xs : Shape) := xs.headD 0
def IsPart (xs : Shape) := Valid (width xs) xs

theorem mono {xs : Shape} {b d : Nat} (h : Valid b xs) (g : b ≤ d) : Valid d xs := by
  cases xs with
  | nil => trivial
  | cons x l => exact ⟨h.1,Nat.le_trans h.2.1 g,h.2.2⟩

theorem cap {xs : Shape} {b : Nat} (h : Valid b xs) : IsPart xs ∧ width xs ≤ b := by
  cases xs with
  | nil => simp [IsPart,Valid,width]
  | cons x l => exact ⟨⟨h.1,Nat.le_refl _,h.2.2⟩,h.2.1⟩

def cut : Shape → Shape
| [] => []
| x::xs => if x≤1 then cut xs else (x-1)::cut xs

def pad (n : Nat) (ys : Shape) :=
  ys.map Nat.succ ++ List.replicate (n-ys.length) 1

theorem cutSpec {xs : Shape} {b : Nat} (h : Valid b xs) :
    Valid (b-1) (cut xs) ∧ (cut xs).length ≤ xs.length ∧
    (cut xs).sum + xs.length = xs.sum ∧ pad xs.length (cut xs) = xs := by
  induction xs generalizing b with
  | nil => simp [cut, pad, Valid]
  | cons x xs ih =>
    obtain ⟨hx,hb,hv⟩ := h
    obtain ⟨v,l,s,t⟩ := ih hv
    by_cases he : x≤1
    · have xe : x=1 := by omega
      subst x
      have z : cut xs = [] := by
        cases ex : cut xs with
        | nil => rfl
        | cons a as => rw [ex] at v; simp [Valid] at v; omega
      rw [z] at t
      simp [pad] at t
      simp [cut,z,pad,Valid,List.replicate_succ,t]
      simp [z] at s
      omega
    · rw [cut,ite_eq_right he]
      simp only [List.length_cons, List.sum_cons]
      refine ⟨⟨by omega,by omega,v⟩,by omega, by omega,?_⟩
      simp only [pad,List.map_cons,List.cons_append,List.length_cons,Nat.succ_sub_succ_eq_sub]
      rw [show (x-1).succ = x by omega]
      exact congrArg (List.cons x) t

theorem padSpec {ys : Shape} {b n : Nat} (h : Valid b ys) (l : ys.length ≤ n) :
    Valid (b+1) (pad n ys) ∧ (pad n ys).length = n ∧ cut (pad n ys) = ys := by
  induction ys generalizing b n with
  | nil =>
    simp only [pad,List.map_nil,List.nil_append,List.length_nil,Nat.sub_zero,List.length_replicate]
    suffices g : ∀ k d : Nat, Valid (d+1) (List.replicate k 1) ∧ cut (List.replicate k 1) = [] from
      ⟨(g n b).1,True.intro,(g n b).2⟩
    intro k
    induction k with
    | zero => simp [Valid,cut]
    | succ k ih =>
      intro d
      rw [List.replicate_succ,cut,ite_eq_left (by omega)]
      exact ⟨⟨by omega,by omega,(ih 0).1⟩,(ih 0).2⟩
  | cons y ys ih =>
    obtain ⟨hy,hb,hv⟩ := h
    cases n with
    | zero => simp at l
    | succ n =>
      obtain ⟨v,j,t⟩ := ih hv (show ys.length ≤ n by simpa using l)
      have e : pad (n+1) (y::ys) = (y+1)::pad n ys := by simp [pad]
      rw [e,List.length_cons,cut,ite_eq_right (by omega),t,j]
      exact ⟨⟨by omega,by omega,v⟩,rfl,rfl⟩

def dy (c : Int) (xs : Shape) : Shape :=
  let L := ((xs.length:Int)+c-1).toNat
  if L=0 then cut xs else L::cut xs

def undy (c : Int) (ys : Shape) : Shape :=
  pad (((width ys:Int)-c+1).toNat) ys.tail

theorem dySpec (c : Int) (x : Shape) (v : IsPart x) (h : rank x ≤ c)
    (exc : x ≠ [] ∨ c ≠ 0) :
    IsPart (dy c x) ∧ c-2 ≤ rank (dy c x) ∧
    ((dy c x).sum:Int) = x.sum+c-1 ∧ undy c (dy c x) = x ∧
    (dy c x ≠ [] ∨ c ≠ 2) := by
  have w : (width x:Int) - x.length ≤ c := h
  have lo : 0 ≤ (x.length:Int)+c-1 := by
    cases x with
    | nil => simp [width] at w exc ⊢; omega
    | cons a l => simp [IsPart,Valid,width] at v w ⊢; omega
  let L := ((x.length:Int)+c-1).toNat
  have eq : (L:Int) = x.length+c-1 := Int.toNat_of_nonneg lo
  obtain ⟨t,l,s,r⟩ := cutSpec (mono (xs:=x) v (show width x ≤ L+1 by omega))
  rw [Nat.add_sub_cancel] at t
  have en : ((L:Int)-c+1).toNat = x.length := by omega
  change IsPart (if L=0 then cut x else L::cut x) ∧ _
  by_cases z : L=0
  · have nil : cut x = [] := by
      cases e : cut x with
      | nil => rfl
      | cons a b => rw [e,z] at t; simp [Valid] at t; omega
    rw [nil] at s r
    simp only [dy,show ((x.length:Int)+c-1).toNat = L from rfl,ite_eq_left z,nil]
    simp only [undy,width,List.headD_nil,List.tail_nil,rank,List.length_nil,List.sum_nil,
      Int.ofNat_eq_natCast,Int.natCast_zero,IsPart,Valid] at s ⊢
    rw [show ((0:Int)-c+1).toNat = x.length by omega,r]
    simp; omega
  · simp only [dy,show ((x.length:Int)+c-1).toNat = L from rfl,ite_eq_right z]
    refine ⟨⟨by omega,Nat.le_refl _,t⟩,?_,?_,?_,.inl (by simp)⟩
    · simp [rank];omega
    · simp;omega
    · change pad (((L:Int)-c+1).toNat) (cut x) = x
      rw [en,r]

theorem undySpec (c : Int) (y : Shape) (v : IsPart y) (h : c-2 ≤ rank y)
    (exc : y ≠ [] ∨ c ≠ 2) :
    IsPart (undy c y) ∧ rank (undy c y) ≤ c ∧
    dy c (undy c y) = y ∧ (undy c y ≠ [] ∨ c ≠ 0) := by
  let n := ((width y:Int)-c+1).toNat
  have lengthBound : (y.tail.length:Int) ≤ (width y:Int)-c+1 := by
    cases y with
    | nil => simp [rank,width] at h exc ⊢; omega
    | cons a l => simp [rank,width] at h ⊢; omega
  have eq : (n:Int) = (width y:Int)-c+1 := Int.toNat_of_nonneg (by omega)
  have vy : Valid (width y) y.tail := by
    cases y with
    | nil => trivial
    | cons a l => exact v.2.2
  obtain ⟨g,l,t⟩ := padSpec vy (n:=n) (by omega)
  have el : (undy c y).length = n := l
  have et : cut (undy c y) = y.tail := t
  have eb : width (undy c y) ≤ width y + 1 := (cap g).2
  refine ⟨(cap g).1,?_,?_,?_⟩
  · change (width (undy c y):Int) - (undy c y).length ≤ c
    omega
  · have ll : (((undy c y).length:Int)+c-1).toNat = width y := by omega
    rw [dy,ll,et]
    cases y with
    | nil => rfl
    | cons a l =>
      have ha : a ≠ 0 := Nat.ne_of_gt v.1
      simp [width,ha]
  · by_cases hc : c=0
    · left; intro a; rw [a,List.length_nil] at el; omega
    · exact .inr hc

#print axioms dySpec
#print axioms undySpec
end OPAC
