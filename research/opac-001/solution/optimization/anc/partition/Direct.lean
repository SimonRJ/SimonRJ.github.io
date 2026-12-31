import Descent
namespace OPAC.Strip
variable {X : Type} {d : Nat} {P : X → Prop} {c : X → Int}
def box (P : X → Prop) (d : Nat) (x : X × Nat) := P x.1 ∧ x.2 < d
instance [DecidablePred P] : DecidablePred (box P d) := fun x => by unfold box;infer_instance
abbrev Net (P : X → Prop) (c : X → Int) (d : Nat) := Match (box P d) (fun x => c x.1)
variable (a : Net P c d)
def port (x : X) :=
  if c x % 2 = 0 then 0 else
  ((List.range d).find? fun i => (a.run (x,i)).2 == 0).getD 0
def out (x : X) := (a.run (x,port a x)).1
def hit (x : X) := (a.run (x,port a x)).2 = port a (out a x)
instance : DecidablePred (hit a) := fun x => by unfold hit;infer_instance
theorem legal (h : 0 < d) (x : X) : port a x < d := by
  unfold port
  split
  · exact h
  generalize e : List.find? _ _ = v
  cases v with
  | none => exact h
  | some i => exact List.mem_range.mp (List.mem_of_find?_eq_some e)
theorem pair (h : 0 < d) (x : X) (v : P x) (u : hit a x) :
    P (out a x) ∧ hit a (out a x) ∧ out a (out a x)=x ∧
    c (out a x)%2 ≠ c x%2 := by
  obtain ⟨s,e,t⟩ := a.spec (x,port a x) ⟨v,legal a h x⟩
  have w : a.run (out a x,port a (out a x))=(x,port a x) := by
    rw [← show (a.run (x,port a x)).2 = port a (out a x) from u]
    exact e
  have b : out a (out a x)=x := congrArg Prod.fst w
  exact ⟨s.1,by unfold hit;rw [b,w],b,t⟩
theorem progress (h : 0 < d) (ne : ∃ x,P x) : ∃ x,P x ∧ hit a x := by
  obtain ⟨x,v⟩ := ne
  have ex : ∃ y, P y ∧ c y%2≠0 ∧ ∃ i, i<d ∧ (a.run (y,i)).2=0 := by
    obtain ⟨s,e,t⟩ := a.spec (x,0) ⟨v,h⟩
    by_cases z : c x%2=0
    · exact ⟨_,s.1,by simpa [z] using t,_,s.2,congrArg Prod.snd e⟩
    obtain ⟨b,f,g⟩ := a.spec ((a.run (x,0)).1,0) ⟨s.1,h⟩
    dsimp at g t
    exact ⟨_,b.1,by dsimp;omega,_,b.2,congrArg Prod.snd f⟩
  obtain ⟨y,w,z,i,l,r⟩ := ex
  have t := (a.spec (y,port a y) ⟨w,legal a h y⟩).2.2
  change c (out a y)%2 ≠ c y%2 at t
  have eq : port a (out a y)=0 := ite_eq_left (by omega : c (out a y)%2=0)
  refine ⟨y,w,?_⟩
  unfold hit
  rw [eq]
  unfold port
  rw [ite_eq_right z]
  generalize e : List.find? _ _ = v'
  cases v' with
  | none =>
    have := List.find?_eq_none.mp e i (List.mem_range.mpr l)
    simp [r] at this
  | some j => have u := List.find?_some e; exact eq_of_beq u

def rest (x : X) := P x ∧ ¬ hit a x
variable [DecidablePred P]
instance : DecidablePred (rest a) := fun x => by unfold rest;infer_instance
variable [DecidableEq X]
def shrink (h : 0<d) (fin : Small P) : Net (rest a) c d := by
  refine removeMatched (box P d) (box (rest a) d) _ (fun _ u => ⟨u.1.1,u.2⟩)
    (fin.prod (show Small (fun i => i<d) from ⟨List.range d,fun _ i => List.mem_range.mpr i⟩))
    a ⟨fun z => (out a z.1,z.2),?_⟩
  rintro ⟨x,i⟩ ⟨⟨v,l⟩,w⟩
  obtain ⟨b,t,e,u⟩ := pair a h x v (Classical.byContradiction fun q => w ⟨⟨v,q⟩,l⟩)
  exact ⟨⟨⟨b,l⟩,fun k => k.1.2 t⟩,Prod.ext e rfl,u⟩

def combine (h : 0<d) (next : (∃ x,P x) → Match (rest a) c) : Match P c := by
  refine ⟨fun x => if hit a x then out a x else
    if v : P x then (next ⟨x,v⟩).run x else x,?_⟩
  intro x v
  by_cases q : hit a x
  · obtain ⟨b,t,e,u⟩ := pair a h x v q
    simp only [ite_eq_left q,ite_eq_left t]
    exact ⟨b,e,u⟩
  · obtain ⟨⟨b,t⟩,e,u⟩ := (next ⟨x,v⟩).spec x ⟨v,q⟩
    simp only [ite_eq_right q,dite_eq_left v,ite_eq_right t,dite_eq_left b]
    exact ⟨b,e,u⟩

noncomputable def size {Q : X → Prop} (f : Small Q) (P : X → Prop) [DecidablePred P] :=
  (f.choose.filter fun x => decide (P x)).length
omit [DecidableEq X] in
theorem less {Q : X → Prop} (f : Small Q) (sub : ∀ x,P x → Q x)
    (h : 0<d) (ne : ∃ x,P x) : size f (rest a) < size f P := by
  obtain ⟨x,v,t⟩ := progress a h ne
  have m := f.choose_spec x (sub x v)
  unfold size
  generalize f.choose = l at *
  induction l with
  | nil => simp at m
  | cons y l ih =>
    have le : (l.filter fun z => decide (rest a z)).length ≤
        (l.filter fun z => decide (P z)).length := by
      clear ih m
      induction l with
      | nil => simp
      | cons z l ih =>
        simp only [List.filter_cons]
        split <;> split <;> simp_all only [decide_eq_true_eq,List.length_cons,rest] <;> grind
    rcases List.mem_cons.mp m with rfl|k
    · simp [rest,v,t] at *;omega
    · specialize ih k
      simp only [List.filter_cons]
      split <;> split <;> simp_all only [decide_eq_true_eq,List.length_cons,rest] <;> grind

def solve {Q : X → Prop} {P : X → Prop} [DecidablePred P] (a : Net P c d) (f : Small Q) (sub : ∀ x,P x → Q x) (h : 0<d) : Match P c :=
  combine a h fun _ne => solve (P:=rest a) (shrink a h (f.sub sub)) f (fun x v => sub x v.1) h
termination_by size f P
decreasing_by exact less a f sub h _ne
end OPAC.Strip
