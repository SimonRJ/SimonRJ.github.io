import Universal
import Pick
import Words
namespace OPAC.Port
open Pick
variable {s : Bool} {n : Nat} {r : Int}
def changes (n : Nat) (x y : Shape) :=
  (List.range n).map fun i => Words.cellRow y i-Words.cellRow x i
def priority (z : Fiber s n r × Fiber s n (r+1)) : List Int :=
  let x := z.1.val
  let y := z.2.val
  let v := changes n x y
  ((v.map Int.natAbs).sum:Int)::(v ++ (x.length:Int)::(x.map Int.ofNat ++ y.map Int.ofNat))
theorem priorityInj (a b : Fiber s n r × Fiber s n (r+1)) (e : priority a=priority b) : a=b := by
  simp only [priority,List.cons.injEq] at e
  have u := (List.append_inj e.2 (by simp [changes])).2
  simp only [List.cons.injEq,Int.ofNat_inj] at u
  obtain ⟨l,v⟩ := List.append_inj u.2 (by simp [u.1])
  exact Prod.ext (Subtype.ext ((List.map_inj_right (fun _ _ => Int.ofNat_inj.mp)).mp l))
    (Subtype.ext ((List.map_inj_right (fun _ _ => Int.ofNat_inj.mp)).mp v))

def zero (s : Bool) : Ports s := ⟨0,by cases s <;> decide⟩
abbrev RL (s : Bool) (n : Nat) (r : Int) := Lift (Fiber s n r) (Fiber s n (r+1)) (Ports s)
def divide (L : RL s n r) := (total L (zero s) priority).val
theorem relabel (L K : RL s n r) (rename : Fiber s n r → Ports s → Ports s)
    (onto : ∀ x j, ∃ i, rename x i=j)
    (e : ∀ x i, (K.f (x,i)).1=(L.f (x,rename x i)).1) (a : Fiber s n r) :
    (divide K).go a=(divide L).go a :=
  Pick.invariant K L _ _ _ priorityInj (Lift.invariant L K rename onto e) a

def adj (s : Bool) (n : Nat) (h : good s n) (r : Int) := divide (universal s n r h)
theorem adjLaws (h : good s n) (a : Fiber s n r) (b : Fiber s n (r+1)) :
    let f := adj s n h r
    (universal s n r h).edge a (f.go a) ∧ f.undo (f.go a)=a ∧ f.go (f.undo b)=b :=
  ⟨supported _ _ _ a,(adj s n h r).left a,(adj s n h r).right b⟩
#print axioms adjLaws
#print axioms relabel
end OPAC.Port
