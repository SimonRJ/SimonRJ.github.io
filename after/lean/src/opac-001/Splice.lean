import Std
namespace OPAC
variable {α : Type}

structure Splice (α : Type) where
  nodes : List α
  full : ∀ x, x ∈ nodes
  a : α → α
  b : α → α
  aa : ∀ x, a (a x) = x
  bb : ∀ x, b (b x) = x
  sign : α → Bool
  flip : ∀ x, sign (a x) = !sign x
  inner : ∀ x, b x ≠ x → sign (b x) = !sign x

namespace Splice
variable (s : Splice α)

inductive Path : α → α → Prop where
 | last (x) (h : s.b (s.a x) = s.a x) : Path x (s.a x)
 | step (x y) (h : s.b (s.a x) ≠ s.a x) (tail : Path (s.b (s.a x)) y) : Path x y

theorem existsPath (x : α) (first : s.b x = x) : ∃ y, s.Path x y := by
  suffices go : ∀ k : Nat, ∀ (seen : List α) z, seen.Nodup → z ∉ seen →
      (∀ t ∈ seen, s.b t = t ∨ ∃ v ∈ seen, s.b (s.a v) = t) →
      (s.b z = z ∨ ∃ v ∈ seen, s.b (s.a v) = z) →
      s.nodes.length ≤ k + seen.length → ∃ y, s.Path z y by
    exact go s.nodes.length [] x (by simp) (by simp) (by simp) (.inl first) (by simp)
  intro k
  induction k with
  | zero =>
    intro seen z nod fresh _ _ bound
    have h := (List.nodup_cons.mpr ⟨fresh,nod⟩).length_le_of_subset
      (l₂:=s.nodes) (fun {w} _ => s.full w)
    simp only [List.length_cons] at h
    omega
  | succ k ih =>
    intro seen z nod fresh closed prev bound
    by_cases e : s.b (s.a z) = s.a z
    · exact ⟨_,.last z e⟩
    have closed' : ∀ t ∈ z::seen, s.b t = t ∨ ∃ v ∈ seen, s.b (s.a v) = t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact prev
      · exact closed _ ht
    have fresh' : s.b (s.a z) ∉ z::seen := by
      intro h
      rcases closed' _ h with h'|⟨v,hv,h'⟩
      · rw [s.bb] at h'
        exact e h'.symm
      · have g := congrArg (fun t => s.a (s.b t)) h'
        simp only [s.bb,s.aa] at g
        exact fresh (g ▸ hv)
    obtain ⟨y,hy⟩ := ih (z::seen) (s.b (s.a z)) (List.nodup_cons.mpr ⟨fresh,nod⟩) fresh'
      (by
        intro t ht
        rcases closed' t ht with h|⟨v,hv,h⟩
        · exact .inl h
        · exact .inr ⟨v,List.mem_cons_of_mem _ hv,h⟩)
      (.inr ⟨z,by simp,rfl⟩) (by simp only [List.length_cons]; omega)
    exact ⟨y,.step z y e hy⟩

theorem only {x y} (h : s.Path x y) : ∀ z, s.Path x z → y=z := by
  induction h with
  | last x e =>
    intro z g
    cases g with
    | last => rfl
    | step _ _ f _ => contradiction
  | step x y e _ ih =>
    intro z g
    cases g with
    | last => contradiction
    | step _ _ _ t => exact ih _ t

theorem opposite {x y} (h : s.Path x y) : s.sign y = !s.sign x := by
  induction h with
  | last x _ => exact s.flip x
  | step x y e _ ih => rw [ih,s.inner _ e,s.flip]; simp

inductive Chain : α → α → Prop where
 | one (x) : Chain x (s.a x)
 | more (x y) (h : s.b (s.a x) ≠ s.a x) (t : Chain (s.b (s.a x)) y) : Chain x y

theorem snoc {x y} (h : s.Chain x y) (e : s.b y ≠ y) :
    s.Chain x (s.a (s.b y)) := by
  induction h with
  | one x => exact .more x _ e (.one _)
  | more x y g _ ih => exact .more x _ g (ih e)

theorem reverse {x y} (h : s.Path x y) : s.Chain y x ∧ s.b y = y := by
  induction h with
  | last x e =>
    have a : s.Chain (s.a x) (s.a (s.a x)) := .one _
    rw [s.aa] at a
    exact ⟨a,e⟩
  | step x y e _ ih =>
    have a := s.snoc ih.1 (by rw [s.bb]; exact Ne.symm e)
    rw [s.bb,s.aa] at a
    exact ⟨a,ih.2⟩

theorem finishPath {x y} (h : s.Chain x y) (e : s.b y = y) : s.Path x y := by
  induction h with
  | one x => exact .last _ e
  | more x y g _ ih => exact .step _ _ g (ih e)

theorem splice {x} (first : s.b x = x) :
    ∃ y, s.Path x y ∧ s.Path y x ∧ s.b y = y ∧ s.sign y = !s.sign x ∧
      (∀ z, s.Path x z → y=z) := by
  obtain ⟨y,h⟩ := s.existsPath x first
  exact ⟨y,h,s.finishPath (s.reverse h).1 first,(s.reverse h).2,s.opposite h,s.only h⟩
#print axioms splice
end Splice
end OPAC
