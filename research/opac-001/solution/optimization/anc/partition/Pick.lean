import Select
namespace OPAC.Pick
variable {A B I : Type} [DecidableEq A] [DecidableEq B]
abbrev Edges (A B : Type) := List (A × B)
def graph (L : Lift A B I) (key : A × B → List Int) :=
  sortBy key (L.nodes.map fun x => (x.1,(L.f x).1))
theorem memGraph (L : Lift A B I) (key : A × B → List Int) (a : A) (b : B) :
    (a,b)∈graph L key ↔ L.edge a b := by
  unfold graph sortBy
  rw [(List.mergeSort_perm _ _).mem_iff,memUnique,List.mem_map]
  constructor
  · rintro ⟨⟨x,i⟩,_,e⟩;cases e;exact ⟨i,rfl⟩
  · rintro ⟨i,e⟩;exact ⟨(a,i),L.full _,Prod.ext rfl e⟩

def agrees (x y : A × B) := decide (x.1=y.1 ↔ x.2=y.2)
def test (l u : Edges A B) := (l.all fun x => u.any fun y => x.1==y.1) &&
  (l.all fun x => u.any fun y => x.2==y.2) && (u.all fun x => u.all (agrees x))
def selected (l : Edges A B) := (seek agrees (test l) (fun _ => true) l).getD []

theorem passes (L : Lift A B I) (i : I) (key : A × B → List Int) :
    let l := graph L key
    selected l ⊆ l ∧ test l (selected l)=true := by
  intro l
  obtain ⟨f,e,j,o⟩ := L.perfect i
  let p : A × B → Bool := fun x => decide (f x.1=x.2)
  have good (a : A) : (a,f a)∈l.filter p :=
    List.mem_filter.mpr ⟨(memGraph L key _ _).mpr (e a),by simp [p]⟩
  have w : test l (l.filter p)=true := by
    simp only [test,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq]
    refine ⟨⟨fun x _ => ⟨_,good x.1,rfl⟩,?_⟩,?_⟩
    · intro x _
      obtain ⟨a,h⟩ := o x.2
      exact ⟨_,good a,h.symm⟩
    · rintro ⟨a,b⟩ u ⟨c,d⟩ v
      simp [p,agrees] at *
      exact ⟨fun h => by rw [←u.2,←v.2,h],fun h => j a c (by rw [u.2,v.2,h])⟩
  obtain ⟨u,z⟩ := success agrees _ (fun _ => true) _ p w (fun _ _ => rfl) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ u v
    simp [agrees,p] at *
    exact ⟨fun h => by rw [←u,←v,h],fun h => j a c (by rw [u,v,h])⟩)
  unfold selected;rw [z];exact sound _ _ _ _ _ z

structure Pairing (A B : Type) where
  go : A → B
  undo : B → A
  left : ∀ a, undo (go a)=a
  right : ∀ b, go (undo b)=b

def retrieve {X Y : Type} [DecidableEq X] (l : Edges A B) (src : A × B → X)
    (dst : A × B → Y) (x : X) (h : ∃ y ∈ l, x=src y) :
    {y : Y // ∃ u ∈ l, x=src u ∧ y=dst u} := by
  have g : (l.find? (fun u => x==src u)).isSome=true := List.find?_isSome.mpr (by simpa using h)
  let u := (l.find? (fun u => x==src u)).get g
  have e : l.find? (fun u => x==src u)=some u := (Option.some_get g).symm
  exact ⟨dst u,u,List.mem_of_find?_eq_some e,by have w := List.find?_some e;exact eq_of_beq w,rfl⟩

def partner (l : Edges A B) (h : ∀ a, ∃ b, (a,b)∈l) (g : ∀ b, ∃ a, (a,b)∈l)
    (k : ∀ x ∈ l, ∀ y ∈ l, x.1=y.1 ↔ x.2=y.2) :
    {f : Pairing A B // ∀ a, (a,f.go a)∈l} := by
  let f (a : A) := retrieve l Prod.fst Prod.snd a (by obtain ⟨b,e⟩ := h a;exact ⟨_,e,rfl⟩)
  let r (b : B) := retrieve l Prod.snd Prod.fst b (by obtain ⟨a,e⟩ := g b;exact ⟨_,e,rfl⟩)
  have u (a : A) : (a,(f a).val)∈l := by
    obtain ⟨⟨i,j⟩,v,e,w⟩ := (f a).property;rw [w,e];exact v
  have v (b : B) : ((r b).val,b)∈l := by
    obtain ⟨⟨i,j⟩,v,e,w⟩ := (r b).property;rw [w,e];exact v
  exact ⟨⟨fun a => (f a).val,fun b => (r b).val,
    fun a => (k _ (v (f a).val) _ (u a)).mpr rfl,fun b => (k _ (u (r b).val) _ (v b)).mp rfl⟩,u⟩

def total (L : Lift A B I) (i : I) (key : A × B → List Int) :
    {f : Pairing A B // ∀ a, (a,f.go a)∈selected (graph L key)} := by
  apply partner
  · intro a
    have w := (passes L i key).2
    simp only [test,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at w
    obtain ⟨⟨x,b⟩,m,e⟩ := w.1.1 (a,(L.f (a,i)).1) ((memGraph _ _ _ _).mpr ⟨i,rfl⟩)
    change a=x at e;subst x;exact ⟨b,m⟩
  · intro b
    have w := (passes L i key).2
    simp only [test,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at w
    have h : L.edge (L.g (b,i)).1 b := ⟨(L.g (b,i)).2,congrArg Prod.fst (L.right (b,i))⟩
    obtain ⟨⟨a,y⟩,m,e⟩ := w.1.2 (_,b) ((memGraph _ _ _ _).mpr h)
    change b=y at e;subst y;exact ⟨a,m⟩
  · have w := (passes L i key).2
    simp only [test,Bool.and_eq_true,List.all_eq_true,agrees,decide_eq_true_eq] at w
    exact w.2

theorem supported (L : Lift A B I) (i : I) (key : A × B → List Int) (a : A) :
    L.edge a ((total L i key).val.go a) :=
  (memGraph _ _ _ _).mp ((passes L i key).1 ((total L i key).property a))

theorem invariant (L K : Lift A B I) (i j : I) (key : A × B → List Int)
    (inj : ∀ x y, key x=key y → x=y) (e : L.edge=K.edge) (a : A) :
    (total L i key).val.go a=(total K j key).val.go a := by
  have g : graph L key=graph K key := by
    apply sortedEq _ inj
    rintro ⟨x,y⟩
    simp only [List.mem_map]
    have z : ∀ M : Lift A B I, (∃ u ∈ M.nodes, (u.1,(M.f u).1)=(x,y)) ↔ M.edge x y := by
      intro M
      constructor
      · rintro ⟨⟨v,k⟩,_,w⟩;cases w;exact ⟨k,rfl⟩
      · rintro ⟨k,w⟩;exact ⟨(x,k),M.full _,Prod.ext rfl w⟩
    rw [z,z,e]
  have w := (passes L i key).2
  simp only [test,Bool.and_eq_true,List.all_eq_true,agrees,decide_eq_true_eq] at w
  have u := (total K j key).property a
  have t (x : A × B) : x∈selected (graph K key) → x∈selected (graph L key) := by rw [g];exact id
  exact (w.2 _ ((total L i key).property a) _ (t _ u)).mp rfl
end OPAC.Pick
