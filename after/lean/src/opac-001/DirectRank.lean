import Direct
import Assembly
namespace OPAC.Port.Direct
def fiber (s : Bool) (n : Nat) (r : Int) (x : Shape) :=
  IsPart x ∧ x.sum=n ∧ rank x%p s=r%p s
abbrev Fiber (s : Bool) (n : Nat) (r : Int) := {x // fiber s n r x}
def onSide (s : Bool) (n : Nat) (r : Int) (x : Label) := fiber s n r x.1 ∧ x.2<deg s
theorem classEq (s : Bool) (n : Nat) (r : Int) (x : Label) :
    (pureP s n (r+inc s) x ↔ onSide s n r x ∨ onSide s n (r+1) x) ∧
    (onSide s n r x → pureC s (r+inc s) x=0) ∧
    (onSide s n (r+1) x → pureC s (r+inc s) x=1) := by
  cases s <;> simp [pureP,target,inc,p,onSide,fiber,pureC,hue] <;> grind
instance (s : Bool) (n : Nat) (r : Int) (x : Shape) : Decidable (fiber s n r x) := by unfold fiber;infer_instance
open Strip
structure Pairing (A B : Type) where
  go : A → B
  undo : B → A
  left : ∀ a, undo (go a)=a
  right : ∀ b, go (undo b)=b
def both (s : Bool) (n : Nat) (r : Int) (x : Shape) :=
  fiber s n r x ∨ fiber s n (r+1) x
instance {s n r} : DecidablePred (both s n r) := fun x => by unfold both;infer_instance
def tone (s : Bool) (r : Int) (x : Shape) := pureC s (r+inc s) (x,0)
def raw (s : Bool) (n : Nat) (h : good s n) (r : Int) :
    Match (both s n r) (tone s r) := by
  have eq : pureP s n (r+inc s) = Strip.box (both s n r) (deg s) := by
    funext x
    apply propext
    rw [(classEq s n r x).1]
    unfold Strip.box both onSide
    exact or_and_right.symm
  have a : Net (both s n r) (tone s r) (deg s) := by
    unfold Net
    rw [← eq]
    exact labelledMatch s n (r+inc s) h
  have f : Small (both s n r) := by
    refine ⟨shapes n,?_⟩
    rintro x (v|v) <;> exact shapesSpec v.1 (Nat.le_of_eq v.2.1)
  exact solve a f (fun _ v => v) (by cases s <;> decide)

def adj (s : Bool) (n : Nat) (h : good s n) (r : Int) :
    Pairing (Fiber s n r) (Fiber s n (r+1)) := by
  let a := raw s n h r
  have lo (x : Shape) (u : fiber s n r x) : tone s r x=0 :=
    (classEq s n r (x,0)).2.1 ⟨u,by change 0 < deg s; cases s <;> decide⟩
  have hi (x : Shape) (u : fiber s n (r+1) x) : tone s r x=1 :=
    (classEq s n r (x,0)).2.2 ⟨u,by change 0 < deg s; cases s <;> decide⟩
  have l (x : Fiber s n r) : fiber s n (r+1) (a.run x.val) := by
    obtain ⟨v,_,e⟩ := a.spec x.val (.inl x.property)
    exact Or.resolve_left v fun t => e (by rw [lo _ t,lo _ x.property])
  have u (y : Fiber s n (r+1)) : fiber s n r (a.run y.val) := by
    obtain ⟨v,_,e⟩ := a.spec y.val (.inr y.property)
    exact Or.resolve_right v fun t => e (by rw [hi _ t,hi _ y.property])
  exact ⟨fun x => ⟨a.run x.val,l x⟩,fun y => ⟨a.run y.val,u y⟩,
    fun x => Subtype.ext (a.spec x.val (.inl x.property)).2.1,
    fun y => Subtype.ext (a.spec y.val (.inr y.property)).2.1⟩
#print axioms adj
variable {s : Bool} {n : Nat}
def modN (s : Bool) := if s then 7 else 5
theorem modCast (s : Bool) : (modN s:Int)=p s := by cases s <;> rfl
theorem positive (s : Bool) : 0<modN s := by cases s <;> decide
def chain {A B C : Type} (u : Pairing A B) (v : Pairing B C) : Pairing A C :=
  ⟨v.go ∘ u.go,u.undo ∘ v.undo,by intro x;simp [v.left,u.left],by intro x;simp [u.right,v.right]⟩
abbrev Seed (s : Bool) (n : Nat) := Fiber s n 0
def ladder (s : Bool) (n : Nat) (h : good s n) : (r : Nat) → Pairing (Seed s n) (Fiber s n r)
| 0 => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
| r+1 => chain (ladder s n h r) (adj s n h r)
def mirrorF (i j : Int) (q : (i+j)%p s=0) (x : Fiber s n i) : Fiber s n j :=
  ⟨conjugate x.val,by
    obtain ⟨v,e,t⟩ := x.property
    obtain ⟨a,b,c,_⟩ := conjugation x.val v
    exact ⟨a,c.trans e,by rw [b];cases s <;> simp [p] at * <;> omega⟩⟩
def reflected (i j : Int) (q : (i+j)%p s=0) : Pairing (Fiber s n i) (Fiber s n j) :=
  ⟨mirrorF i j q,mirrorF j i (by rw [Int.add_comm];exact q),
    fun x => Subtype.ext (conjugation _ x.property.1).2.2.2,
    fun y => Subtype.ext (conjugation _ y.property.1).2.2.2⟩
def J (s : Bool) (n : Nat) : Pairing (Seed s n) (Seed s n) := reflected 0 0 (by simp)
def route (s : Bool) (n : Nat) (h : good s n) (r : Nat) : Pairing (Seed s n) (Fiber s n r) :=
  if e : r<modN s ∧ modN s<2*r then
    chain (J s n) (chain (ladder s n h (modN s-r)) (reflected _ _ (by
      have u := e.1
      rw [←modCast,show ((modN s-r:Nat):Int)+r=modN s by omega,Int.emod_self])))
  else ladder s n h r
abbrev Part (n : Nat) := {x : Shape // IsPart x ∧ x.sum=n}
def res (s : Bool) (x : Part n) := rankMod (modN s) x.val
theorem bound (s : Bool) (x : Part n) :
    res s x<modN s ∧ (res s x:Int)=rank x.val%p s := by
  cases s <;> simp [res,rankMod,modN,p] <;> omega
def classify (s : Bool) (x : Part n) : Fiber s n (res s x) :=
  ⟨x.val,x.property.1,x.property.2,by rw [(bound s x).2,Int.emod_emod]⟩
def forget {r : Int} (x : Fiber s n r) : Part n := ⟨x.val,x.property.1,x.property.2.1⟩
theorem indexLaw (r : Nat) (b : r<modN s) (x : Fiber s n r) : res s (forget x)=r := by
  have e := (bound s (forget x)).2.trans x.property.2.2
  cases s <;> simp [p,modN] at * <;> omega

def system (s : Bool) (n : Nat) (h : good s n) : Frame (Part n) (Seed s n) (modN s) where
  pos := positive s
  residue := res s
  bound := fun x => (bound s x).1
  atR := fun r x => forget ((route s n h r).go x)
  back := fun x => (route s n h (res s x)).undo (classify s x)
  index := fun r b x => indexLaw _ b _
  retract := by
    intro r b x
    let z := (route s n h r).go x
    have aux (i : Nat) (w : Fiber s n i) (e : i=r) (g : w.val=z.val) :
        (route s n h i).undo w=x := by
      subst i;rw [show w=z from Subtype.ext g];exact (route s n h r).left x
    exact aux _ (classify s (forget z)) (indexLaw _ b _) rfl
  sectionLaw := by
    intro x
    rw [(route s n h (res s x)).right]
    rfl
def transpose (x : Part n) : Part n :=
  ⟨conjugate x.val,(conjugation _ x.property.1).1,(conjugation _ x.property.1).2.2.1.trans x.property.2⟩

theorem reflectLaw (h : good s n) (r : Nat) (b : r<modN s) (x : Seed s n) :
    transpose ((system s n h).atR r x)=
    (system s n h).atR ((modN s-r)%modN s) ((J s n).go x) := by
  apply Subtype.ext
  change conjugate ((route s n h r).go x).val=((route s n h ((modN s-r)%modN s)).go ((J s n).go x)).val
  by_cases z : r=0
  · subst r
    let out (i : Nat) := ((route s n h i).go ((J s n).go x)).val
    change _=out ((modN s-0)%modN s)
    rw [Nat.sub_zero,Nat.mod_self];cases s <;> rfl
  rw [Nat.mod_eq_of_lt (show modN s-r<modN s by omega)]
  have odd : 2*r≠modN s := by cases s <;> simp [modN] <;> omega
  by_cases d : 2*r<modN s
  · rw [route,dite_eq_right (by omega),route,dite_eq_left (by omega)]
    simp only [chain,Function.comp_apply,reflected,mirrorF]
    have jj : (J s n).go ((J s n).go x)=x := Subtype.ext (conjugation _ x.property.1).2.2.2
    rw [jj,Nat.sub_sub_self (Nat.le_of_lt b)]
  · rw [route,dite_eq_left (by omega),route,dite_eq_right (by omega)]
    exact (conjugation _ ((ladder s n h (modN s-r)).go ((J s n).go x)).property.1).2.2.2

def task (m : Nat) (F : Frame (Part n) (Seed s n) m) :=
  ∀ x : Part n, (F.run x m=x ∧ ∀ k, 0<k → k<m → F.run x k≠x) ∧
   (∀ k, rankMod m (F.run x k).val=(rankMod m x.val+k)%m) ∧
   (F.turn (F.run x (m-1))=x ∧ F.run (F.turn x) (m-1)=x) ∧
   F.turn (transpose (F.turn x))=transpose x

theorem allCycles (s : Bool) (n : Nat) (h : good s n) : task (modN s) (system s n h) := by
  let F := system s n h
  intro x
  exact ⟨F.exactPeriod x,F.rankLaw x,F.inverseLaw x,F.reversed transpose (J s n).go (reflectLaw h) x⟩

def fiveCycle (k : Nat) := system false (5*k+4) (by simp [good])
def sevenCycle (k : Nat) := system true (7*k+5) (by simp [good])
theorem fiveLaw (k : Nat) : task 5 (fiveCycle k) := allCycles false _ _
theorem sevenLaw (k : Nat) : task 7 (sevenCycle k) := allCycles true _ _
#print axioms fiveLaw
#print axioms sevenLaw
end OPAC.Port.Direct
