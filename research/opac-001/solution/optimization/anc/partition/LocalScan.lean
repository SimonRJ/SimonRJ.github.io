import LocalChoice
/-!
Enumerate a component by expanding the labelled neighbours of its edges.
The full graph occurs only in the proof that this recursive scan stops.
-/
namespace OPAC.Local
open Pick
variable {X A B I : Type} [DecidableEq X]

def grow (next : X → List X) (l : List X) := unique (l ++ l.flatMap next)
@[simp] theorem grows (next : X → List X) (l : List X) (x : X) :
    x∈grow next l ↔ x∈l ∨ ∃ y∈l, x∈next y := by
  simp [grow,List.mem_flatMap]

theorem growth (next : X → List X) (l : List X) (nd : l.Nodup)
    (d : ¬grow next l ⊆ l) : l.length < (grow next l).length := by
  have t : ∃ x, x∈grow next l ∧ x∉l := by
    apply Classical.byContradiction;intro h
    exact d (fun x u => Classical.byContradiction (fun w => h ⟨x,u,w⟩))
  obtain ⟨x,g,u⟩ := t
  exact (List.nodup_cons.mpr ⟨u,nd⟩).length_le_of_subset (l₂:=grow next l)
    (fun {y} m => by
      rcases List.mem_cons.mp m with rfl|e
      · exact g
      · exact (grows _ _ _).mpr (.inl e))

structure Finished (next : X → List X) (P : X → Prop) (l z : List X) : Prop where
  start : l ⊆ z
  sound : ∀ x ∈ z, P x
  closed : ∀ x∈z, ∀ y ∈ next x, y∈z

def scan (next : X → List X) (P : X → Prop)
    (step : ∀ x y, P x → y∈next x → P y)
    (finite : ∃ r : List X, ∀ x, P x → x∈r)
    (l : List X) (_nd : l.Nodup) (v : ∀ x∈l, P x) :
    {z : List X // Finished next P l z} := by
  let m := grow next l
  by_cases done : m ⊆ l
  · exact ⟨l,fun _ w => w,v,fun x a y b => done ((grows _ _ _).mpr (.inr ⟨x,a,b⟩))⟩
  · have t : m.Nodup := noRepeat _
    have w : ∀ x∈m, P x := by
      intro x e
      rcases (grows _ _ _).mp e with e|⟨y,h,g⟩
      · exact v x e
      · exact step y x (v y h) g
    let z := scan next P step finite m t w
    exact ⟨z.val,fun _ e => z.property.start ((grows _ _ _).mpr (.inl e)),
      z.property.sound,z.property.closed⟩
termination_by (Classical.choose finite).length-l.length
decreasing_by
  have u : m.length ≤ (Classical.choose finite).length :=
    t.length_le_of_subset (fun {x} e => Classical.choose_spec finite x (w x e))
  have d : l.length < m.length := growth _ _ _nd done
  unfold m at u d
  omega

def incident (x y : A × B) := x.1=y.1 ∨ x.2=y.2

inductive Reach (L : Lift A B I) (root : A × B) : A × B → Prop where
| first : Reach L root root
| step {x y} : Reach L root x → L.edge y.1 y.2 → incident x y → Reach L root y

variable [DecidableEq A] [DecidableEq B]
structure Query (A B I : Type) where
  f : A × I → B × I
  g : B × I → A × I
  labels : List I

structure Correct (q : Query A B I) (L : Lift A B I) : Prop where
  f : q.f=L.f
  g : q.g=L.g
  all : ∀ i, i∈q.labels

def neighbours (q : Query A B I) (x : A × B) : Edges A B :=
  (q.labels.map fun i => (x.1,(q.f (x.1,i)).1)) ++
  (q.labels.map fun i => ((q.g (x.2,i)).1,x.2))

variable {q : Query A B I} {L : Lift A B I}

omit [DecidableEq A] [DecidableEq B] in
theorem neighboursSpec (v : Correct q L) (x y : A × B) :
    y∈neighbours q x ↔ L.edge y.1 y.2 ∧ incident x y := by
  rcases x with ⟨x,w⟩
  rcases y with ⟨a,b⟩
  simp only [neighbours,v.f,v.g,List.mem_append,List.mem_map,Prod.mk.injEq,incident]
  constructor
  · rintro (⟨i,_,rfl,e⟩|⟨i,_,e,rfl⟩)
    · exact ⟨⟨i,e⟩,.inl rfl⟩
    · subst a
      exact ⟨⟨(L.g (w,i)).2,congrArg Prod.fst (L.right (w,i))⟩,.inr rfl⟩
  · rintro ⟨⟨i,e⟩,rfl|rfl⟩
    · exact .inl ⟨i,v.all _,rfl,e⟩
    · refine .inr ⟨(L.f (a,i)).2,v.all _,?_,rfl⟩
      rw [←e];exact congrArg Prod.fst (L.left (a,i))

def component (q : Query A B I) {L : Lift A B I} (v : Correct q L)
    (z : A × B) (g : L.edge z.1 z.2) :
    {l : Edges A B // ∀ x, x∈l ↔ Reach L z x} := by
  have step : ∀ x y, Reach L z x → y∈neighbours q x → Reach L z y := by
    intro x y h m
    obtain ⟨a,b⟩ := (neighboursSpec v x y).mp m
    exact .step h a b
  have finite : ∃ l : Edges A B, ∀ x, Reach L z x → x∈l := by
    refine ⟨graph L (fun _ => []),?_⟩
    intro x h
    apply (memGraph L _ x.1 x.2).mpr
    cases h with
    | first => exact g
    | step _ e _ => exact e
  let r := scan (neighbours q) (Reach L z) step finite [z] (by simp)
    (by intro x m;simp at m;subst x;exact .first)
  refine ⟨r.val,fun x => ⟨r.property.sound x,?_⟩⟩
  intro h
  induction h with
  | first => exact r.property.start (by simp)
  | @step x y _ e d ih => exact r.property.closed x ih y ((neighboursSpec v x y).mpr ⟨e,d⟩)

#print axioms component
end OPAC.Local
