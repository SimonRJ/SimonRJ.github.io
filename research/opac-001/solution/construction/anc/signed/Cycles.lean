import Unlabel
import Assembly
namespace OPAC.Port
open Pick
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
end OPAC.Port
