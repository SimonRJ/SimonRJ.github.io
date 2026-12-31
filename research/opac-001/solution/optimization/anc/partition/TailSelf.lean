import TailDyson

/-! Computing the self-conjugate count by the largest diagonal hook.
Peeling a shape of width b+1 removes an odd hook of weight 2b+1. -/
namespace OPAC.Tail

def band (n b : Nat) := (self n).filter fun x => decide (width x≤b)

theorem memBand {x : Shape} {n b : Nat} :
    x∈band n b ↔ IsPart x ∧ x.sum=n ∧ conjugate x=x ∧ width x≤b := by
  simp [band,memSelf,and_assoc]

theorem ndBand (n b : Nat) : (band n b).Nodup := List.Pairwise.filter _ (ndSelf n)

def hook (b : Nat) (y : Shape) : Shape := (b+1)::pad b y

theorem hookLegal {b n : Nat} {y : Shape} (v : y∈band n b) :
    hook b y ∈ band (n+(2*b+1)) (b+1) ∧ cut (hook b y).tail=y := by
  obtain ⟨u,e,t,w⟩ := memBand.mp v
  have len : y.length≤b := by
    have q := (conjAux _ _ u rfl).2.1
    rw [t] at q;omega
  obtain ⟨a,l,r⟩ := padSpec (mono u w) len
  have vx : IsPart (hook b y) := ⟨by omega,Nat.le_refl _,a⟩
  have f : cut (hook b y)=conjugate (pad b y) := by
    by_cases z : pad b y=[]
    · rw [z,List.length_nil] at l
      rw [hook,z,← l]
      rfl
    · have pos := List.length_pos_iff.mpr z
      rw [hook,cut,ite_eq_right (by omega),Nat.succ_sub_one,conjStep (cap a).1 z,l,r,t]
  have j : conjugate (hook b y)=hook b y := by
    rw [conjStep vx (by simp [hook]),f,(conjugation _ (cap a).1).2.2.2,hook,List.length_cons,l]
  have q := (cutSpec a).2.2.1
  rw [r,l,e] at q
  exact ⟨memBand.mpr ⟨vx,by rw [hook,List.sum_cons];omega,j,Nat.le_refl _⟩,r⟩

theorem undoHook {b n : Nat} {x : Shape} (v : x∈band n (b+1)) (z : width x=b+1) :
    2*b+1≤n ∧ cut x.tail∈band (n-(2*b+1)) b ∧ hook b (cut x.tail)=x := by
  obtain ⟨u,e,t,w⟩ := memBand.mp v
  cases x with
  | nil => simp [width] at z
  | cons k l =>
    change k=b+1 at z
    subst k
    obtain ⟨a,d,c,l',_,s,q⟩ := peel u t
    rw [List.sum_cons] at e
    have f : l.length=b := by omega
    rw [f] at q
    exact ⟨by omega,memBand.mpr ⟨a,by rw [List.tail_cons];omega,d,Nat.le_of_lt_succ c⟩,
      by rw [hook,List.tail_cons,q]⟩

theorem bandStep (n b : Nat) :
    (band n (b+1)).length = (band n b).length +
      (if 2*b+1≤n then (band (n-(2*b+1)) b).length else 0) := by
  split
  · rename_i high
    apply splitCount (hook b) (ndBand _ _) (ndBand _ _) (ndBand _ _)
    · intro x u y v e
      have q := (hookLegal u).2
      rw [e,(hookLegal v).2] at q
      exact q.symm
    · intro x _ v
      have t : b+1≤b := (memBand.mp v).2.2.2
      omega
    · intro x
      constructor
      · intro v
        by_cases h : width x=b+1
        · exact .inr ⟨_,(undoHook v h).2⟩
        · obtain ⟨a,e,r,w⟩ := memBand.mp v
          exact .inl (memBand.mpr ⟨a,e,r,by omega⟩)
      · rintro (v|⟨y,u,rfl⟩)
        · obtain ⟨a,e,r,w⟩ := memBand.mp v
          exact memBand.mpr ⟨a,e,r,by omega⟩
        · have q := (hookLegal u).1
          rw [Nat.sub_add_cancel high] at q
          exact q
  · rename_i low
    rw [Nat.add_zero]
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (ndBand _ _) (ndBand _ _)).mpr
    intro x
    constructor
    · intro v
      have r : width x ≠ b+1 := fun e => low (undoHook v e).1
      obtain ⟨a,e,t,w⟩ := memBand.mp v
      exact memBand.mpr ⟨a,e,t,by omega⟩
    · intro v
      obtain ⟨a,e,t,w⟩ := memBand.mp v
      exact memBand.mpr ⟨a,e,t,by omega⟩

def sAux : Nat → Nat → Nat
| _,0 => 1
| 0,_+1 => 0
| b+1,n+1 => sAux b (n+1) +
    if 2*b≤n then sAux b (n-2*b) else 0

theorem sAuxSpec (b n : Nat) : sAux b n=(band n b).length := by
  induction b generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have e : band (n+1) 0=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x v
        obtain ⟨a,u,_,w⟩ := memBand.mp v
        cases x with
        | nil => simp at u
        | cons k l =>
          have h : 0<k := a.1
          change k≤0 at w
          omega
      rw [e];rfl
  | succ b ih =>
    rw [bandStep,← ih]
    cases n with
    | zero => rw [sAux,sAux,ite_eq_right (by omega),Nat.add_zero]
    | succ n =>
      rw [sAux,show n+1-(2*b+1)=n-2*b by omega,← ih]
      simp

def sNum (n : Nat) := sAux ((n+1)/2) n

theorem sNumSpec (n : Nat) : sNum n=s n := by
  rw [sNum,sAuxSpec,s]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (ndBand _ _) (ndSelf _)).mpr
  intro x
  rw [memBand,memSelf]
  constructor
  · rintro ⟨a,e,t,w⟩
    exact ⟨a,e,t⟩
  · rintro ⟨a,e,t⟩
    refine ⟨a,e,t,?_⟩
    cases x with
    | nil => exact Nat.zero_le _
    | cons k l =>
      obtain ⟨_,_,_,f,_,q,_⟩ := peel a t
      rw [List.sum_cons] at e
      change k≤_
      omega

#print axioms sNumSpec
end OPAC.Tail
