import LocalChoice
/-! Extension test on the residual graph. Left and right vertices are
    retained separately so that even an isolated residual vertex must
    be covered. -/
namespace OPAC.Local.Residual
open Pick
variable {A B : Type} [DecidableEq A] [DecidableEq B]
abbrev PredE (A B : Type) := A × B → Bool

structure Legal (l : Edges A B) (p q : PredE A B) : Prop where
  sub : ∀ x, p x=true → x∈l
  permitted : ∀ x, p x=true → q x=false
  agreesOn : ∀ x y, p x=true → p y=true → agrees x y=true

variable (l : Edges A B) (p q : PredE A B)

def extendsTo (r : PredE A B) :=
  Feasible l r ∧ (∀ x, p x=true → r x=true) ∧ (∀ x, r x=true → q x=false)

def left (a : A) := (∃ b, (a,b)∈l) ∧ ∀ b, p (a,b)=false
def right (b : B) := (∃ a, (a,b)∈l) ∧ ∀ a, p (a,b)=false
def allowed (a : A) (b : B) :=
  (a,b)∈l ∧ q (a,b)=false ∧ left l p a ∧ right l p b

structure Partial (M : B → Option A) : Prop where
  single : ∀ y z a, M y=some a → M z=some a → y=z
  sound : ∀ b a, M b=some a → allowed l p q a b

def complete (M : B → Option A) :=
  (∀ a, left l p a → Lift.occupied M a) ∧
  (∀ b, right l p b → ∃ a, M b=some a)

def possible := ∃ r, extendsTo l p q r

theorem consistent {x y : A × B} (h : agrees x y=true) : x.1=y.1 ↔ x.2=y.2 := by
  simpa [agrees] using h

theorem remove {r : PredE A B} (h : extendsTo l p q r) :
    ∃ M, Partial l p q M ∧ complete l p M := by
  classical
  obtain ⟨v,i,j⟩ := h
  let U (a : A) (b : B) := r (a,b)=true ∧ p (a,b)=false
  let M (b : B) := if w : ∃ a, U a b then some w.choose else none
  have eq (a : A) (b : B) : M b=some a ↔ U a b := by
    unfold M;split
    · rename_i e
      have w := e.choose_spec
      exact ⟨fun t => Option.some.inj t ▸ w,fun z =>
        congrArg some ((consistent (v.consistent _ _ w.1 z.1)).mpr rfl)⟩
    · rename_i e
      exact ⟨by simp,fun z => False.elim (e ⟨a,z⟩)⟩
  refine ⟨M,⟨?_,?_⟩,?_,?_⟩
  · intro b c a x y
    exact (consistent (v.consistent _ _ ((eq _ _).mp x).1 ((eq _ _).mp y).1)).mp rfl
  · intro b a e
    obtain ⟨t,u⟩ := (eq _ _).mp e
    have m := v.sub _ t
    refine ⟨m,j _ t,⟨⟨b,m⟩,?_⟩,⟨⟨a,m⟩,?_⟩⟩
    · intro c
      cases z : p (a,c) with
      | false => rfl
      | true =>
        have w : b=c := (consistent (v.consistent _ _ t (i _ z))).mp rfl
        subst c;exact z.symm.trans u
    · intro c
      cases z : p (c,b) with
      | false => rfl
      | true =>
        have w : a=c := (consistent (v.consistent _ _ t (i _ z))).mpr rfl
        subst c;exact z.symm.trans u
  · rintro a ⟨⟨b,m⟩,g⟩
    obtain ⟨⟨x,y⟩,u,e⟩ := v.left (a,b) m
    change a=x at e;subst x
    exact ⟨y,(eq _ _).mpr ⟨u,g _⟩⟩
  · rintro b ⟨⟨a,m⟩,g⟩
    obtain ⟨⟨x,y⟩,u,e⟩ := v.right (a,b) m
    change b=y at e;subst y
    exact ⟨x,(eq _ _).mpr ⟨u,g _⟩⟩

theorem join (u : Legal l p q) {M : B → Option A}
    (g : Partial l p q M) (c : complete l p M) :
    extendsTo l p q (fun x => p x || decide (M x.2=some x.1)) := by
  simp only [extendsTo,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rintro ⟨a,b⟩ e
    simp only [Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e|e
    · exact u.sub _ e
    · exact (g.sound _ _ e).1
  · rintro ⟨a,b⟩ e
    by_cases s : ∃ y,p (a,y)=true
    · obtain ⟨y,t⟩ := s;exact ⟨(a,y),by simp [t],rfl⟩
    obtain ⟨y,t⟩ := c.1 a ⟨⟨b,e⟩,by simpa using s⟩
    exact ⟨(a,y),by simp [t],rfl⟩
  · rintro ⟨a,b⟩ e
    by_cases s : ∃ x,p (x,b)=true
    · obtain ⟨x,t⟩ := s;exact ⟨(x,b),by simp [t],rfl⟩
    obtain ⟨x,t⟩ := c.2 b ⟨⟨a,e⟩,by simpa using s⟩
    exact ⟨(x,b),by simp [t],rfl⟩
  · rintro ⟨a,b⟩ ⟨x,y⟩ e f
    simp only [Bool.or_eq_true,decide_eq_true_eq] at e f
    rcases e with e|e <;> rcases f with f|f
    · exact u.agreesOn _ _ e f
    · have t := g.sound _ _ f
      simp only [agrees,decide_eq_true_eq]
      constructor
      · intro h;subst x;have := t.2.2.1.2 b;grind
      · intro h;subst y;have := t.2.2.2.2 a;grind
    · have t := g.sound _ _ e
      simp only [agrees,decide_eq_true_eq]
      constructor
      · intro h;subst x;have := t.2.2.1.2 y;grind
      · intro h;subst y;have := t.2.2.2.2 x;grind
    · simp only [agrees,decide_eq_true_eq]
      constructor
      · rintro rfl;exact g.single _ _ _ e f
      · rintro rfl;exact Option.some.inj (e.symm.trans f)
  · intro x e;exact .inl e
  · rintro x (e|e)
    · exact u.permitted x e
    · exact (g.sound _ _ e).2.1

theorem criterion (u : Legal l p q) :
    possible l p q ↔ ∃ M, Partial l p q M ∧ complete l p M :=
  ⟨fun ⟨_,e⟩ => remove l p q e,fun ⟨_,g,c⟩ => ⟨_,join l p q u g c⟩⟩

#print axioms criterion
end OPAC.Local.Residual
