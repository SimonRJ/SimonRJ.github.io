import Std
namespace OPAC

-- A port is an element of the finite type I. A and B are vertex types.
structure Lift (A B I : Type) where
  nodes : List (A × I)
  full : ∀ x, x ∈ nodes
  f : A × I → B × I
  g : B × I → A × I
  left : ∀ x, g (f x) = x
  right : ∀ y, f (g y) = y

variable {A B I : Type}
namespace Lift
def edge (L : Lift A B I) (a : A) (b : B) := ∃ i, (L.f (a,i)).1 = b

theorem invariant (L K : Lift A B I)
    (rename : A → I → I) (onto : ∀ x j, ∃ i, rename x i = j)
    (h : ∀ x i, (K.f (x,i)).1 = (L.f (x,rename x i)).1) : K.edge = L.edge := by
  funext x y
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rename x i,(h x i).symm⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := onto x j
    exact ⟨i,h x i⟩

-- M maps matched right vertices to their left partners.
inductive Reach (E : A → B → Prop) (M : B → Option A) (root : A) : A → Prop
  | start : Reach E M root root
  | follow {a b a'} : Reach E M root a → E a b → M b = some a' → Reach E M root a'

theorem escape (L : Lift A B I) (M : B → Option A)
    (inj : ∀ y z a, M y = some a → M z = some a → y=z)
    (root : A) (free : ∀ y, M y ≠ some root) (port : I) :
    ∃ a b, Reach L.edge M root a ∧ L.edge a b ∧ M b = none := by
  let next : A × I → A × I := fun x =>
    ((M (L.f x).1).getD root,(L.f x).2)
  suffices go : ∀ k : Nat, ∀ (seen : List (A × I)) z, seen.Nodup → z ∉ seen →
      (∀ t ∈ seen, t.1 = root ∨ ∃ v ∈ seen, next v = t ∧ M (L.f v).1 = some t.1) →
      (z.1 = root ∨ ∃ v ∈ seen, next v = z ∧ M (L.f v).1 = some z.1) →
      Reach L.edge M root z.1 → L.nodes.length ≤ k + seen.length →
      ∃ a b, Reach L.edge M root a ∧ L.edge a b ∧ M b = none by
    exact go L.nodes.length [] (root,port) (by simp) (by simp) (by simp)
      (.inl rfl) .start (by simp)
  intro k
  induction k with
  | zero =>
    intro seen z nod fresh _ _ _ bound
    have h := (List.nodup_cons.mpr ⟨fresh,nod⟩).length_le_of_subset
      (l₂:=L.nodes) (fun {w} _ => L.full w)
    simp only [List.length_cons] at h
    omega
  | succ k ih =>
    intro seen z nod fresh closed prev reach bound
    have e : L.edge z.1 (L.f z).1 := ⟨z.2,rfl⟩
    cases h : M (L.f z).1 with
    | none => exact ⟨_,_,reach,e,h⟩
    | some a =>
      have nz : M (L.f z).1 = some (next z).1 := by simp [next,h]
      have cl : ∀ t ∈ z::seen, t.1 = root ∨ ∃ v ∈ seen, next v = t ∧ M (L.f v).1 = some t.1 := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact prev
        · exact closed _ ht
      have fresh' : next z ∉ z::seen := by
        intro hv
        rcases cl _ hv with bad|⟨v,mem,eq,mt⟩
        · exact free _ (nz.trans (congrArg some bad))
        · have ef : L.f v = L.f z := Prod.ext (inj _ _ _ mt nz) (show (next v).2 = (next z).2 from congrArg Prod.snd eq)
          have ev := congrArg L.g ef
          rw [L.left,L.left] at ev
          exact fresh (ev ▸ mem)
      apply ih (z::seen) (next z) (List.nodup_cons.mpr ⟨fresh,nod⟩) fresh'
      · intro t ht
        rcases cl _ ht with g|⟨v,mem,eq,mt⟩
        · exact .inl g
        · exact .inr ⟨v,List.mem_cons_of_mem _ mem,eq,mt⟩
      · exact .inr ⟨z,by simp,rfl,nz⟩
      · exact .follow reach e nz
      · simp only [List.length_cons]; omega
#print axioms invariant
#print axioms escape
end Lift
end OPAC
