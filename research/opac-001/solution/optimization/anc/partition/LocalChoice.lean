import Pick
/-!
A formal lexicographic specification of the executable selector and
its restriction to any union of connected components.
-/
namespace OPAC.Local
open Pick
variable {X A B I : Type}

-- Inclusion has higher priority than omission at the first difference.
def Wins (p q : X → Bool) : List X → Prop
| [] => True
| a::l => (q a=true → p a=true) ∧ (p a=q a → Wins p q l)

theorem congrWins {l : List X} {p q p' q' : X → Bool}
    (e : ∀ x ∈ l, p x=p' x ∧ q x=q' x) (h : Wins p q l) : Wins p' q' l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨f,g⟩ := e a (by simp)
    rw [Wins,←f,←g]
    exact ⟨h.1,fun z => ih (fun x v => e x (by simp [v])) (h.2 z)⟩

theorem tied {l : List X} {p q : X → Bool} (h : Wins p q l) (k : Wins q p l) :
    ∀ x ∈ l, p x=q x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : p a=q a := Bool.eq_iff_iff.mpr ⟨k.1,h.1⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|g
    · exact e
    · exact ih (h.2 e) (k.2 e.symm) x g

def replaceOn (c p q : X → Bool) (x : X) := if c x then q x else p x

theorem project {l : List X} {c p q : X → Bool} (h : Wins p (replaceOn c p q) l) :
    Wins p q (l.filter c) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases d : c a
    · rw [List.filter_cons,ite_eq_right (by simp [d])]
      exact ih (h.2 (by simp [replaceOn,d]))
    · rw [List.filter_cons,ite_eq_left d,Wins]
      exact ⟨fun z => h.1 (by simp [replaceOn,d,z]),fun e => ih (h.2 (by simp [replaceOn,d,e]))⟩

variable [DecidableEq X]
def has (l : List X) (x : X) := decide (x∈l)
@[simp] theorem hasEq (l : List X) (x : X) : has l x=true ↔ x∈l := by simp [has]

theorem maximal (rel : X → X → Bool) (ok : List X → Bool) (eligible : X → Bool)
    (l u : List X) (p : X → Bool) (w : seek rel ok eligible l=some u)
    (v : ok (l.filter p)=true) (g : ∀ x, p x=true → eligible x=true)
    (k : ∀ x y, p x=true → p y=true → rel x y=true) (d : l.Nodup) :
    Wins (has u) p l := by
  induction l generalizing ok eligible u with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp d
    by_cases pa : p a=true
    · let ok' := fun s => ok (a::s)
      let allowed := fun x => eligible x && rel a x
      have ge : ∀ x, p x=true → allowed x=true := by
        intro x m; simp [allowed,g x m,k a x pa m]
      have va : ok' (l.filter p)=true := by simpa [ok',pa] using v
      obtain ⟨s,e⟩ := success rel ok' allowed l p va ge k
      rw [seek,ite_eq_left (g a pa)] at w
      change (match seek rel ok' allowed l with
        | some z => some (a::z) | none => seek rel ok eligible l)=some u at w
      rw [e] at w
      cases w
      refine ⟨fun _ => by simp,fun _ => congrWins ?_ (ih _ _ _ e va ge nd)⟩
      intro x m
      have ne : x≠a := by intro q;subst x;contradiction
      simp [has,ne]
    · have va : ok (l.filter p)=true := by simpa [pa] using v
      have skip (m : seek rel ok eligible l=some u) : Wins (has u) p (a::l) :=
        ⟨fun z => (pa z).elim,fun _ => ih _ _ _ m va g nd⟩
      rw [seek] at w
      split at w
      · split at w
        · cases w
          exact ⟨fun _ => by simp,by simp [Bool.eq_false_iff.mpr pa,has]⟩
        · exact skip w
      · exact skip w

variable [DecidableEq A] [DecidableEq B]
structure Feasible (l : Edges A B) (p : A × B → Bool) : Prop where
  sub : ∀ x, p x=true → x∈l
  left : ∀ x∈l, ∃ y, p y=true ∧ x.1=y.1
  right : ∀ x∈l, ∃ y, p y=true ∧ x.2=y.2
  consistent : ∀ x y, p x=true → p y=true → agrees x y=true

theorem feasibleOfTest (l u : Edges A B) (sub : u ⊆ l) (t : test l u=true) :
    Feasible l (has u) := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at t
  refine ⟨fun _ h => sub ((hasEq _ _).mp h),?_,?_,?_⟩
  · simp only [hasEq];exact t.1.1
  · simp only [hasEq];exact t.1.2
  · intro x y v w;exact t.2 x ((hasEq _ _).mp v) y ((hasEq _ _).mp w)

theorem Feasible.accept {l : Edges A B} {p : A × B → Bool} (f : Feasible l p) :
    test l (l.filter p)=true := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,List.mem_filter]
  refine ⟨⟨?_,?_⟩,fun x hx y hy => f.consistent x y hx.2 hy.2⟩
  · intro x h
    obtain ⟨y,m,e⟩ := f.left x h
    exact ⟨y,⟨f.sub y m,m⟩,e⟩
  · intro x h
    obtain ⟨y,m,e⟩ := f.right x h
    exact ⟨y,⟨f.sub y m,m⟩,e⟩

theorem Feasible.runs {l : Edges A B} {p : A × B → Bool} (f : Feasible l p) :
    seek agrees (test l) (fun _ => true) l=some (selected l) := by
  obtain ⟨u,w⟩ := success agrees (test l) (fun _ => true) l p f.accept
    (fun _ _ => rfl) f.consistent
  unfold selected;rw [w];rfl

theorem Feasible.optimal {l : Edges A B} {p : A × B → Bool} (f : Feasible l p)
    (nd : l.Nodup) : Wins (has (selected l)) p l :=
  maximal _ _ _ _ _ _ f.runs f.accept (fun _ _ => rfl) f.consistent nd

theorem Feasible.chosen {l : Edges A B} {p : A × B → Bool} (f : Feasible l p) :
    Feasible l (has (selected l)) := by
  obtain ⟨s,t⟩ := sound _ _ _ _ _ f.runs
  exact feasibleOfTest _ _ s t

/-- A union of components has no incidence shared with its complement. -/
def Closed (l : Edges A B) (c : A × B → Bool) :=
  ∀ x∈l, ∀ y∈l, (x.1=y.1 ∨ x.2=y.2) → c x=c y

variable {l : Edges A B} {c p q : A × B → Bool}
theorem restrict (f : Feasible l p) (h : Closed l c) :
    Feasible (l.filter c) (fun x => c x && p x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨d,v⟩ := Bool.and_eq_true_iff.mp m
    exact List.mem_filter.mpr ⟨f.sub _ v,d⟩
  · intro x g
    obtain ⟨e,d⟩ := List.mem_filter.mp g
    obtain ⟨y,v,t⟩ := f.left x e
    have z := h _ e _ (f.sub y v) (.inl t)
    exact ⟨y,by simp [←z,d,v],t⟩
  · intro x g
    obtain ⟨e,d⟩ := List.mem_filter.mp g
    obtain ⟨y,v,t⟩ := f.right x e
    have z := h _ e _ (f.sub y v) (.inr t)
    exact ⟨y,by simp [←z,d,v],t⟩
  · simp only [Bool.and_eq_true]
    exact fun x y u v => f.consistent x y u.2 v.2

theorem patch (f : Feasible l p) (g : Feasible (l.filter c) q) (h : Closed l c) :
    Feasible l (replaceOn c p q) := by
  have sub (x : A × B) (w : replaceOn c p q x=true) : x∈l := by
    unfold replaceOn at w
    split at w
    · exact (List.mem_filter.mp (g.sub x w)).1
    · exact f.sub x w
  refine ⟨sub,?_,?_,?_⟩
  · intro x m
    by_cases d : c x=true
    · obtain ⟨y,v,t⟩ := g.left x (List.mem_filter.mpr ⟨m,d⟩)
      exact ⟨y,by simp [replaceOn,(List.mem_filter.mp (g.sub y v)).2,v],t⟩
    · obtain ⟨y,v,t⟩ := f.left x m
      have z := h _ m _ (f.sub y v) (.inl t)
      exact ⟨y,by simp [replaceOn,←z,d,v],t⟩
  · intro x m
    by_cases d : c x=true
    · obtain ⟨y,v,t⟩ := g.right x (List.mem_filter.mpr ⟨m,d⟩)
      exact ⟨y,by simp [replaceOn,(List.mem_filter.mp (g.sub y v)).2,v],t⟩
    · obtain ⟨y,v,t⟩ := f.right x m
      have z := h _ m _ (f.sub y v) (.inr t)
      exact ⟨y,by simp [replaceOn,←z,d,v],t⟩
  · intro x y v w
    by_cases d : c x=c y
    · unfold replaceOn at v w
      rw [d] at v
      split at v <;> rename_i z <;> simp only [z,↓reduceIte] at w
      · exact g.consistent x y v w
      · exact f.consistent x y v w
    · have z : ¬(x.1=y.1 ∨ x.2=y.2) := fun e => d (h _ (sub _ v) _ (sub _ w) e)
      simp [agrees,show x.1≠y.1 from fun e => z (.inl e),show x.2≠y.2 from fun e => z (.inr e)]

theorem locality (f : Feasible l p) (h : Closed l c) (nd : l.Nodup) :
    ∀ x∈l.filter c, x∈selected (l.filter c) ↔ x∈selected l := by
  have w := restrict f.chosen h
  have t := project ((patch f.chosen w.chosen h).optimal nd)
  have u : Wins (has (selected (l.filter c))) (has (selected l)) (l.filter c) := by
    apply congrWins _ (w.optimal (List.Pairwise.filter _ nd))
    intro x m
    simp [(List.mem_filter.mp m).2]
  intro x m
  have e := tied u t x m
  rw [←hasEq,←hasEq,e]

#print axioms Feasible.optimal
#print axioms locality
end OPAC.Local
