import Mixed

/-! Details of the mixed-base argument. Here `height` and the progress
sequence record twice the q-energy. The final lemma cancels 1-z on
signed coefficient sets with a common lower bound on the powers. -/
namespace OPAC.Mixed
open Lattice (T)

theorem exactMinimum {k : Int} (ok : OK k) (b : Int) (hb : 0≤b) :
    height k (left k b) b false=k*b*(b+1) ∧
    height k (right k b) b false=k*b*(b+1) ∧
    ∀ i t, left k b≤i → i≤right k b → k*b*(b+1)≤height k i b t := by
  refine ⟨?_,?_,?_⟩
  · rcases ok with rfl|rfl <;> simp [left,height,T] <;> grind
  · rcases ok with rfl|rfl <;> simp [right,height,T] <;> grind
  intro i t h g
  have w := Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.sub_nonneg.mpr g)
  rcases ok with rfl|rfl <;> cases t <;> simp [left,right,height,T] at w ⊢ <;> grind

def progress (k i n : Int) : Nat → Int
| 0 => n
| t+1 => progress k i n t + step k (i-t)

theorem progressFormula (k i n : Int) (t : Nat) :
    progress k i n t=n+t*step k i-d k*T t := by
  induction t with
  | zero => simp [progress,T]
  | succ t ih =>
    rw [progress,ih,Int.natCast_add,Int.natCast_one]
    unfold step T
    grind

theorem eventuallyNegative {k : Int} (ok : OK k) (i n : Int) :
    ∃ t : Nat, ∀ u, t≤u → progress k i n u<0 := by
  let s := i.toNat
  have e : ∀ u : Nat, s≤u → progress k i n u≤progress k i n s+s-u := by
    intro u
    induction u with
    | zero => intro h;rw [show s=0 by omega];omega
    | succ u ih =>
      intro h
      by_cases z : u+1=s
      · rw [z];omega
      have a := ih (by omega)
      have b := falling (i:=i-u) ok (by unfold s at *;omega)
      rw [progress]
      omega
  refine ⟨s+(progress k i n s).toNat+1,?_⟩
  intro u h
  have := e u (by omega)
  omega

variable {X : Type}

def difference (A : Int → X → Prop) (i : Int) (x : Bool × X) : Prop :=
  A (power x.1 i) x.2

def differenceSign (c : Int → X → Int) (i : Int) (x : Bool × X) : Int :=
  c (power x.1 i) x.2 + if x.1 then 1 else 0

instance (A : Int → X → Prop) [∀ i, DecidablePred (A i)] (i : Int) :
    DecidablePred (difference A i) := fun _ => by unfold difference;infer_instance

theorem differenceFinite (A : Int → X → Prop) (fin : ∀ i, Small (A i)) (i : Int) :
    Small (difference A i) := by
  obtain ⟨l,h⟩ := fin i
  obtain ⟨r,v⟩ := fin (i-1)
  refine ⟨l.map (Prod.mk false) ++ r.map (Prod.mk true),?_⟩
  rintro ⟨s,x⟩ a
  cases s
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,h _ a,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,v _ a,rfl⟩))

def cancelPower [DecidableEq X] (A : Int → X → Prop) [∀ i, DecidablePred (A i)]
    (c : Int → X → Int) (fin : ∀ i, Small (A i))
    (b : Int) (lo : ∀ i, i<b → ∀ x, ¬A i x)
    (h : ∀ i, Match (difference A i) (differenceSign c i))
    (i : Int) : Match (A i) (c i) := by
  suffices g : ∀ t : Nat, ∀ j : Int, j<b+t → Match (A j) (c j) from
    g ((i-b).toNat+1) i (by omega)
  intro t
  induction t with
  | zero =>
    intro j p
    exact ⟨id,fun x v => False.elim (lo j (by omega) x v)⟩
  | succ t ih =>
    intro j p
    let prev := ih (j-1) (by omega)
    have rest : Match (fun y => difference A j y ∧ ¬(difference A j y ∧ y.1=false))
        (differenceSign c j) := by
      refine ⟨fun y => (true,prev.run y.2),?_⟩
      rintro ⟨s,x⟩ ⟨v,g⟩
      cases s
      · exact False.elim (g ⟨v,rfl⟩)
      · obtain ⟨w,r,z⟩ := prev.spec x v
        exact ⟨⟨w,by simp⟩,by simp [r],by simp [differenceSign,power];omega⟩
    have keep := removeMatched _ (fun y => difference A j y ∧ y.1=false) _
      (fun _ u => u.1) (differenceFinite _ fin j) (h j) rest
    apply transport _ _ _ _ (fun x => (false,x)) Prod.snd _ _ keep
    · exact fun x v => ⟨⟨v,rfl⟩,rfl,by simp [differenceSign,power]⟩
    · rintro ⟨s,x⟩ ⟨v,rfl⟩
      exact ⟨v,rfl⟩

#print axioms exactMinimum
#print axioms progressFormula
#print axioms eventuallyNegative
#print axioms cancelPower
end OPAC.Mixed
