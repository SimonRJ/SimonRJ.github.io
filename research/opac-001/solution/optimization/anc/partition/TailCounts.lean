import TailInjection

/-! Exact cardinalities of the two auxiliary partition sets. -/
namespace OPAC.Tail
open OPAC.Port

def P (n : Nat) := (parts n).length
def self (n : Nat) := (parts n).filter fun x => decide (conjugate x=x)
def s (n : Nat) := (self n).length

def bare (t : Nat) := (parts t).filter fun x => decide (1∉x)

def repeated : Shape → Bool
| a::b::_ => a==b
| _ => false

def targets (t : Nat) := (bare t).filter repeated

theorem memSelf {x : Shape} {n : Nat} :
    x∈self n ↔ IsPart x ∧ x.sum=n ∧ conjugate x=x := by
  simp [self,partsEq,and_assoc]

theorem memBare {x : Shape} {t : Nat} :
    x∈bare t ↔ IsPart x ∧ x.sum=t ∧ 1∉x := by
  simp [bare,partsEq,and_assoc]

theorem repeatedIff (x : Shape) : repeated x=true ↔ ∃ a xs, x=a::a::xs := by
  match x with
  | [] => simp [repeated]
  | [_] => simp [repeated]
  | a::b::xs =>
    simp [repeated]
    grind

theorem memTargets {x : Shape} {t : Nat} : x∈targets t ↔ Target t x := by
  rw [targets,List.mem_filter,memBare,repeatedIff]
  unfold Target;grind

theorem ndParts (n : Nat) : (parts n).Nodup := unique _ _ _ (by omega)

theorem ndBare (n : Nat) : (bare n).Nodup := List.Pairwise.filter _ (ndParts n)

theorem ndTargets (n : Nat) : (targets n).Nodup := List.Pairwise.filter _ (ndBare n)

theorem ndSelf (n : Nat) : (self n).Nodup := List.Pairwise.filter _ (ndParts n)

theorem ndMap {l : List Shape} {f : Shape → Shape} (h : l.Nodup)
    (g : ∀ a ∈ l, ∀ b ∈ l, f a=f b → a=b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun ha hb ne e => ne (g _ ha _ hb e)) h

theorem splitCount {l r z : List Shape} (f : Shape → Shape)
    (u : l.Nodup) (v : r.Nodup) (w : z.Nodup)
    (inj : ∀ a ∈ r, ∀ b ∈ r, f a=f b → a=b)
    (disj : ∀ a ∈ r, f a∉l)
    (mem : ∀ x, x∈z ↔ x∈l ∨ ∃ y ∈ r, f y=x) :
    z.length = l.length+r.length := by
  have h : (l++r.map f).Nodup := by
    refine List.nodup_append.mpr ⟨u,ndMap v inj,?_⟩
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    intro eq
    exact disj x hx (eq ▸ ha)
  have a : z ⊆ l++r.map f := by
    intro x hx
    rw [List.mem_append,List.mem_map]
    exact (mem x).mp hx
  have b : l++r.map f ⊆ z := by
    intro x hx
    rw [List.mem_append,List.mem_map] at hx
    exact (mem x).mpr hx
  have c := w.length_le_of_subset a
  have d := h.length_le_of_subset b
  rw [List.length_append,List.length_map] at c d
  omega

def addOne (x : Shape) := x++[1]

theorem addOneValid {x : Shape} {b : Nat} (v : Valid b x) (p : 0<b) :
    Valid b (addOne x) := by
  induction x generalizing b with
  | nil => exact ⟨by omega,p,trivial⟩
  | cons a l ih => exact ⟨v.1,v.2.1,ih v.2.2 v.1⟩

theorem addOnePart {x : Shape} (v : IsPart x) : IsPart (addOne x) := by
  cases x with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,trivial⟩
  | cons a xs => exact addOneValid v v.1

theorem dropOne {x : Shape} {b : Nat} (v : Valid b x) (h : 1∈x) :
    ∃ y, Valid b y ∧ addOne y=x := by
  induction x generalizing b with
  | nil => simp at h
  | cons a l ih =>
    by_cases q : 1∈l
    · obtain ⟨y,e,w⟩ := ih v.2.2 q
      exact ⟨a::y,⟨v.1,v.2.1,e⟩,congrArg (List.cons a) w⟩
    · have r : 1=a := (List.mem_cons.mp h).resolve_right q
      cases l with
      | nil => exact ⟨[],trivial,by simp [addOne,r]⟩
      | cons t ts =>
        have m : 0<t := v.2.2.1
        have n : t≤a := v.2.2.2.1
        exact (q (List.mem_cons.mpr (.inl (by omega)))).elim

theorem bareCount (n : Nat) : P (n+1) = (bare (n+1)).length + P n := by
  apply splitCount addOne (ndBare _) (ndParts _) (ndParts _)
  · intro a _ b _ e
    exact List.append_cancel_right e
  · intro a _ e
    exact (memBare.mp e).2.2 (by simp [addOne])
  · intro x
    rw [partsEq,memBare]
    constructor
    · rintro ⟨v,e⟩
      by_cases h : 1∈x
      · obtain ⟨y,u,rfl⟩ := dropOne v h
        refine .inr ⟨y,(partsEq _ _).mpr ⟨(cap u).1,?_⟩,rfl⟩
        simpa [addOne] using e
      · exact .inl ⟨v,e,h⟩
    · rintro (⟨v,e,_⟩|⟨y,w,rfl⟩)
      · exact ⟨v,e⟩
      · obtain ⟨v,e⟩ := (partsEq _ _).mp w
        exact ⟨addOnePart v,by simp [addOne,e]⟩

def bump : Shape → Shape
| [] => []
| a::xs => (a+1)::xs

theorem bumpInj (x y : Shape) (e : bump x=bump y) : x=y := by
  cases x <;> cases y <;> simp [bump] at * <;> grind

theorem bumped {x : Shape} {n : Nat} (u : x∈bare n) (h : 0<n) :
    bump x∈bare (n+1) ∧ repeated (bump x)=false := by
  obtain ⟨v,e,w⟩ := memBare.mp u
  cases x with
  | nil => simp at e;omega
  | cons a l =>
    have y : Valid (a+1) l := mono v.2.2 (by omega)
    have q : 0<a := v.1
    have r : 1∉l := fun k => w (List.mem_cons.mpr (.inr k))
    refine ⟨memBare.mpr ⟨⟨by omega,Nat.le_refl _,y⟩,?_,?_⟩,?_⟩
    · simp [bump] at e ⊢;omega
    · simp [bump,r];omega
    · cases l with
      | nil => rfl
      | cons b z =>
        have f : b≤a := v.2.2.2.1
        simp [bump,repeated];omega

theorem unbump {n : Nat} (h : 2≤n) {x : Shape} (v : x∈bare (n+1))
    (f : repeated x≠true) : ∃ y∈bare n, bump y=x := by
  obtain ⟨u,e,w⟩ := memBare.mp v
  cases x with
  | nil => simp at e
  | cons a l =>
    have q : 0<a := u.1
    have r : 1∉l := fun k => w (List.mem_cons.mpr (.inr k))
    have m : 1≠a := fun k => w (List.mem_cons.mpr (.inl k))
    have z : 3≤a ∧ Valid (a-1) l := by
      cases l with
      | nil => simp at e;exact ⟨by omega,trivial⟩
      | cons b l =>
        have i : 0<b := u.2.2.1
        have j : b≤a := u.2.2.2.1
        have k : 1≠b := fun k => r (List.mem_cons.mpr (.inl k))
        simp [repeated] at f
        exact ⟨by omega, ⟨i,by omega,u.2.2.2.2⟩⟩
    refine ⟨(a-1)::l,memBare.mpr ⟨⟨by omega,Nat.le_refl _,z.2⟩,?_,?_⟩,?_⟩
    · simp at e ⊢;omega
    · simp [r];omega
    · rw [bump,show a-1+1=a by omega]

theorem targetCount (n : Nat) (h : 2≤n) :
    (bare (n+1)).length = (targets (n+1)).length + (bare n).length := by
  apply splitCount bump (ndTargets _) (ndBare _) (ndBare _)
  · exact fun a _ b _ => bumpInj a b
  · intro a ha e
    have t := (bumped ha (by omega)).2
    have j := (List.mem_filter.mp e).2
    rw [t] at j;contradiction
  · intro x
    rw [targets,List.mem_filter]
    constructor
    · intro v
      by_cases f : repeated x=true
      · exact .inl ⟨v,f⟩
      · exact .inr (unbump h v f)
    · rintro (⟨v,_⟩|⟨y,w,rfl⟩)
      · exact v
      · exact (bumped w (by omega)).1

theorem secondDifference (t : Nat) (h : 3≤t) :
    (targets t).length + 2*P (t-1) = P t + P (t-2) := by
  have a := bareCount (t-1)
  have b := bareCount (t-2)
  have c := targetCount (t-1) (by omega)
  rw [show t-1+1=t by omega] at a c
  rw [show t-2+1=t-1 by omega] at b
  omega

#print axioms secondDifference
end OPAC.Tail
