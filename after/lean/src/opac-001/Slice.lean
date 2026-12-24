import Cells
namespace OPAC
variable {X : Type}

def congrMatch {P Q : X → Prop} {c d : X → Int} (eq : ∀ x, P x ↔ Q x)
    (g : ∀ x y, P x → P y → c x%2≠c y%2 → d x%2≠d y%2)
    (m : Match P c) : Match Q d := by
  obtain ⟨f,h⟩ := m
  refine ⟨f,?_⟩
  intro x hx
  have u := (eq x).mpr hx
  obtain ⟨v,r,w⟩ := h x u
  exact ⟨(eq _).mp v,r,g _ _ v u w⟩

def removeMatched [DecidableEq X] (S P : X → Prop) [DecidablePred S] [DecidablePred P] (c : X → Int) (sub : ∀ x, P x → S x)
    (fin : Small S) (all : Match S c) (rest : Match (fun x => S x ∧ ¬P x) c) :
    Match P c := by
  obtain ⟨a,ha⟩ := all
  obtain ⟨f,hf⟩ := rest
  let b := fun x => if P x then x else f x
  have eq : ∀ x, S x → (b x=x ↔ P x) := by
    intro x s
    by_cases q : P x
    · simp [b,q]
    · have h := (hf x ⟨s,q⟩).2.2
      have ne : f x≠x := by intro g;rw [g] at h;contradiction
      simp [b,q,ne]
  have e : (fun x => S x ∧ b x=x)=P := by
    funext x
    exact propext ⟨fun z => (eq x z.1).mp z.2,fun t => ⟨sub x t,(eq x (sub x t)).mpr t⟩⟩
  refine congrMatch (P:=fun x => S x ∧ b x=x) (c:=c) (fun x => Iff.of_eq (congrFun e x)) (fun _ _ _ _ v => v) ?_
  apply matchSplice _ _ _ _ fin ha
  intro x hx
  by_cases g : P x
  · simp [b,g,hx]
  obtain ⟨⟨s,p⟩,r,w⟩ := hf x ⟨hx,g⟩
  simp [b,g,p,r,s,w]

namespace Cell
def Solved (k i n : Int) := Match (slice k i n) color

theorem smallObs (k i n : Int) : Small (obs k i n) := by
  obtain ⟨l,h⟩ := Network.small k i n
  exact ⟨l.map (ret k i),fun z g => List.mem_map.mpr ⟨send k z,
    h _ (encode k i n z g).1.1,(encode k i n z g).2.1⟩⟩

def branch (k i n : Int) (s : Bool) (g : Match (fun y => obs k i n y ∧ y.1=s) (signed k)) :
    Match (fun x => obs k i n (s,x)) color := by
  obtain ⟨f,h⟩ := g
  refine ⟨fun x => (f (s,x)).2,?_⟩
  intro x v
  obtain ⟨⟨w,t⟩,r,z⟩ := h (s,x) ⟨v,rfl⟩
  have eq : (s,(f (s,x)).2)=f (s,x) := Prod.ext t.symm rfl
  simp only [signed,t] at z
  exact ⟨by rw [eq];exact w,by rw [eq,r],by omega⟩

def spread (k i n : Int) (s : Bool) (g : Match (fun x => obs k i n (s,x)) color) :
    Match (fun y => obs k i n y ∧ y.1=s) (signed k) := by
  obtain ⟨f,h⟩ := g
  refine ⟨fun z => (s,f z.2),?_⟩
  rintro ⟨t,x⟩ ⟨v,rfl⟩
  obtain ⟨w,r,q⟩ := h x v
  exact ⟨⟨w,rfl⟩,by simp [r],by simp only [signed];omega⟩

def both (k i n : Int) : Solved k i n ⇄ Solved k (nxt k i) (n+Lattice.shift k i) := by
  have move (s : Bool) (g : Match (fun x => obs k i n (!s,x)) color) :
      Match (fun x => obs k i n (s,x)) color := by
    apply branch
    apply removeMatched _ _ _ (fun _ h => h.1) (smallObs k i n) (functional k i n)
    refine congrMatch (P:=fun y => obs k i n y ∧ y.1=(!s)) ?_ (fun _ _ _ _ h => h) (spread k i n (!s) g)
    intro y
    cases s <;> cases e : y.1 <;> simp
  exact ⟨move true,move false⟩

theorem nonneg {k : Int} {x : Cell} (v : valid k x) : 0≤ energy x := by
  cases x with
  | f i m d x =>
    rw [energy]; have := triangleBounds m;omega
  | h t a b d =>
    rw [energy,Tiles.height]
    have g := latticeBounds a b
    split
    · omega
    · rename_i e; have := g.2 (v.1.2.resolve_left e);omega

def negative (k i n : Int) (h : n<0) : Solved k i n := by
  refine ⟨id,?_⟩
  rintro x ⟨v,_,g⟩
  have := nonneg v;omega

def first (i n : Int) : Solved 1 i n := by
  suffices g : ∀ l : Nat, ∀ i n : Int, n<l → Solved 1 i n by exact g (n.toNat+1) i n (by omega)
  intro l
  induction l with
  | zero => intro i n h;exact negative _ _ _ (by omega)
  | succ l ih =>
    intro i n h
    by_cases q : i≤0
    · apply (both 1 i n).mpr
      apply ih;unfold Lattice.shift Lattice.T;omega
    · have e := (both 1 (i+2) (n-2*i-2)).mp (ih _ _ (by omega))
      rw [show nxt 1 (i+2)=i by unfold nxt;omega,
        show n-2*i-2 + Lattice.shift 1 (i+2)=n by unfold Lattice.shift Lattice.T;omega] at e
      exact e

#print axioms first
end Cell
end OPAC
