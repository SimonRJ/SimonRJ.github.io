import DirectRank
import Residual
namespace OPAC.Port.Extend
open OPAC.Port.Direct Classical
noncomputable section
abbrev Sub (U : Shape → Prop) (s : Bool) (n : Nat) (j : Int) := { x : Shape // fiber s n j x ∧ ¬U x }
def Closed (U : Shape → Prop) := ∀ x, IsPart x → ¬U x → ¬U (conjugate x)
structure Wiring (U : Shape → Prop) (s : Bool) (n : Nat) where
  S : (j : Int) → Fiber s n j → Fiber s n (j+1)
  R : (j : Int) → Fiber s n (j+1) → Fiber s n j
  sv : ∀ j x, U x.val → U (S j x).val
  ru : ∀ j x, U x.val → U (R j x).val
  rs : ∀ j x, U x.val → R j (S j x)=x
  sr : ∀ j x, U x.val → S j (R j x)=x
variable {s : Bool} {n : Nat} {U : Shape → Prop}
def enumF (s : Bool) (n : Nat) (j : Int) :=
  ((shapes n).filter (fun x => decide (fiber s n j x))).attachWith (fiber s n j)
    (fun _ v => of_decide_eq_true (List.mem_filter.mp v).2)
theorem fullF (j : Int) (x : Fiber s n j) : x ∈ enumF s n j :=
  (List.mem_attachWith _ _).mpr (List.mem_filter.mpr
    ⟨shapesSpec x.property.1 (Nat.le_of_eq x.property.2.1),decide_eq_true x.property⟩)
def restricted (w : Wiring U s n) (h : good s n) (j : Int) :
    Pairing (Sub U s n j) (Sub U s n (j+1)) := by
  let g := adj s n h j
  let e : _root_.Strip.Edge (Fiber s n j) (Fiber s n (j+1)) :=
    ⟨enumF s n j,enumF s n (j+1),fullF _,fullF _,g.go,g.undo,g.left,g.right,
     (fun x => U x.val),(fun y => U y.val),w.S j,w.R j,w.sv j,w.ru j,w.rs j,w.sr j⟩
  let flat (i : Int) : Pairing (Sub U s n i) {x : Fiber s n i // ¬ U x.val} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,fun x => ⟨x.val.val,x.val.property,x.property⟩,
     fun _ => rfl,fun _ => rfl⟩
  exact chain (flat j) (chain ⟨e.F,e.G,e.inverse.1,e.inverse.2⟩
    ⟨(flat (j+1)).undo,(flat (j+1)).go,(flat (j+1)).right,(flat (j+1)).left⟩)
abbrev Seed (U : Shape → Prop) (s : Bool) (n : Nat) := Sub U s n 0
def ladder (wire : Wiring U s n) (h : good s n) : (r : Nat) → Pairing (Seed U s n) (Sub U s n r)
| 0 => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
| r+1 => chain (ladder wire h r) (restricted wire h r)
def mirrorF (stable : Closed U) (i j : Int) (q : (i+j)%p s=0) (x : Sub U s n i) : Sub U s n j :=
  ⟨conjugate x.val,by
    obtain ⟨⟨v,e,t⟩,inactive⟩ := x.property
    obtain ⟨a,b,c,_⟩ := conjugation x.val v
    exact ⟨⟨a,c.trans e,by rw [b];cases s <;> simp [p] at * <;> omega⟩,stable _ v inactive⟩⟩
def reflected (stable : Closed U) (i j : Int) (q : (i+j)%p s=0) : Pairing (Sub U s n i) (Sub U s n j) :=
  ⟨mirrorF stable i j q,mirrorF stable j i (by rw [Int.add_comm];exact q),
    fun x => Subtype.ext (conjugation _ x.property.1.1).2.2.2,
    fun y => Subtype.ext (conjugation _ y.property.1.1).2.2.2⟩
def J (stable : Closed U) (s : Bool) (n : Nat) : Pairing (Seed U s n) (Seed U s n) := reflected stable 0 0 (by simp)
def route (wire : Wiring U s n) (stable : Closed U) (h : good s n) (r : Nat) : Pairing (Seed U s n) (Sub U s n r) :=
  if e : r<modN s ∧ modN s<2*r then
    chain (J stable s n) (chain (ladder wire h (modN s-r)) (reflected stable _ _ (by
      have u := e.1
      rw [←modCast,show ((modN s-r:Nat):Int)+r=modN s by omega,Int.emod_self])))
  else ladder wire h r
abbrev Part (U : Shape → Prop) (n : Nat) := {x : Shape // (IsPart x ∧ x.sum=n) ∧ ¬U x}
def res (s : Bool) (x : Part U n) := rankMod (modN s) x.val
theorem bound (s : Bool) (x : Part U n) :
    res s x<modN s ∧ (res s x:Int)=rank x.val%p s := by
  cases s <;> simp [res,rankMod,modN,p] <;> omega
def classify (s : Bool) (x : Part U n) : Sub U s n (res s x) :=
  ⟨x.val,⟨x.property.1.1,x.property.1.2,by rw [(bound s x).2,Int.emod_emod]⟩,x.property.2⟩
def forget {r : Int} (x : Sub U s n r) : Part U n := ⟨x.val,⟨x.property.1.1,x.property.1.2.1⟩,x.property.2⟩
theorem indexLaw (r : Nat) (b : r<modN s) (x : Sub U s n r) : res s (forget x)=r := by
  have e := (bound s (forget x)).2.trans x.property.1.2.2
  cases s <;> simp [p,modN] at * <;> omega

def system (wire : Wiring U s n) (stable : Closed U) (h : good s n) : Frame (Part U n) (Seed U s n) (modN s) where
  pos := positive s
  residue := res s
  bound := fun x => (bound s x).1
  atR := fun r x => forget ((route wire stable h r).go x)
  back := fun x => (route wire stable h (res s x)).undo (classify s x)
  index := fun r b x => indexLaw _ b _
  retract := by
    intro r b x
    let z := (route wire stable h r).go x
    have aux (i : Nat) (w : Sub U s n i) (e : i=r) (g : w.val=z.val) :
        (route wire stable h i).undo w=x := by
      subst i;rw [show w=z from Subtype.ext g];exact (route wire stable h r).left x
    exact aux _ (classify s (forget z)) (indexLaw _ b _) rfl
  sectionLaw := by
    intro x
    rw [(route wire stable h (res s x)).right]
    rfl
def transpose (stable : Closed U) (x : Part U n) : Part U n :=
  ⟨conjugate x.val,⟨(conjugation _ x.property.1.1).1,(conjugation _ x.property.1.1).2.2.1.trans x.property.1.2⟩,stable _ x.property.1.1 x.property.2⟩

theorem reflectLaw (wire : Wiring U s n) (stable : Closed U) (h : good s n) (r : Nat) (b : r<modN s) (x : Seed U s n) :
    transpose stable ((system wire stable h).atR r x)=
    (system wire stable h).atR ((modN s-r)%modN s) ((J stable s n).go x) := by
  apply Subtype.ext
  change conjugate ((route wire stable h r).go x).val=((route wire stable h ((modN s-r)%modN s)).go ((J stable s n).go x)).val
  by_cases z : r=0
  · subst r
    let out (i : Nat) := ((route wire stable h i).go ((J stable s n).go x)).val
    change _=out ((modN s-0)%modN s)
    rw [Nat.sub_zero,Nat.mod_self];cases s <;> rfl
  rw [Nat.mod_eq_of_lt (show modN s-r<modN s by omega)]
  have odd : 2*r≠modN s := by cases s <;> simp [modN] <;> omega
  by_cases d : 2*r<modN s
  · rw [route,dite_eq_right (by omega),route,dite_eq_left (by omega)]
    simp only [chain,Function.comp_apply,reflected,mirrorF]
    have jj : (J stable s n).go ((J stable s n).go x)=x := Subtype.ext (conjugation _ x.property.1.1).2.2.2
    rw [jj,Nat.sub_sub_self (Nat.le_of_lt b)]
  · rw [route,dite_eq_left (by omega),route,dite_eq_right (by omega)]
    exact (conjugation _ ((ladder wire h (modN s-r)).go ((J stable s n).go x)).property.1.1).2.2.2

def task (stable : Closed U) (m : Nat) (F : Frame (Part U n) (Seed U s n) m) :=
  ∀ x : Part U n, (F.run x m=x ∧ ∀ k, 0<k → k<m → F.run x k≠x) ∧
   (∀ k, rankMod m (F.run x k).val=(rankMod m x.val+k)%m) ∧
   (F.turn (F.run x (m-1))=x ∧ F.run (F.turn x) (m-1)=x) ∧
   F.turn (transpose stable (F.turn x))=transpose stable x

theorem allCycles (wire : Wiring U s n) (stable : Closed U) (h : good s n) : task stable (modN s) (system wire stable h) := by
  let F := system wire stable h
  intro x
  exact ⟨F.exactPeriod x,F.rankLaw x,F.inverseLaw x,F.reversed (transpose stable) (J stable s n).go (reflectLaw wire stable h) x⟩


#print axioms allCycles
