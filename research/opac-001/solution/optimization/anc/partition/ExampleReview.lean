import ExampleSelected
namespace OPAC.Port.Audit
open OPAC.Pick
set_option maxHeartbeats 700000
attribute [local irreducible] adj
def base : Seed false 9 := ⟨[7,2],by decide⟩

def frame := system false 9 (by simp [good])
def word5 : List Shape := [[7,2],[8,1],[6,1,1,1],[9],[7,1,1]]
theorem abstractList (f : Seed false 9 → Fiber false 9 1)
    (g : Fiber false 9 1 → Fiber false 9 2) (a : ∀ x, (f x).val=choiceAt bold x.val)
    (b : ∀ x, (g x).val=choiceAt nextLayer x.val) (x : Seed false 9) :
    let y := (J false 9).go x
    [x.val,(f x).val,(g (f x)).val,conjugate (g (f y)).val,conjugate (f y).val] =
    [x.val,choiceAt bold x.val,choiceAt nextLayer (choiceAt bold x.val),
     conjugate (choiceAt nextLayer (choiceAt bold y.val)), conjugate (choiceAt bold y.val)] := by
  intro y
  simp only [b,a]
abbrev Flights (s : Bool) (n : Nat) :=
  ∀ r : Nat, Pick.Pairing (Fiber s n r) (Fiber s n (r+1:Int))
def canonical (s : Bool) (n : Nat) (h : good s n) : Flights s n := fun r => adj s n h r
def climb {s : Bool} {n : Nat} (D : Flights s n) : (r : Nat) → Pairing (Seed s n) (Fiber s n r)
| 0 => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
| r+1 => chain (climb D r) (D r)
def itinerary {s : Bool} {n : Nat} (D : Flights s n) (r : Nat) : Pairing (Seed s n) (Fiber s n r) :=
  if e : r<modN s ∧ modN s<2*r then
    chain (J s n) (chain (climb D (modN s-r)) (reflected _ _ (by
      have u := e.1
      rw [←modCast,show ((modN s-r:Nat):Int)+r=modN s by omega,Int.emod_self])))
  else climb D r

theorem climbEq (s : Bool) (n : Nat) (h : good s n) (r : Nat) :
    ladder s n h r=climb (canonical s n h) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [ladder,climb,ih];rfl
theorem travelEq (s : Bool) (n : Nat) (h : good s n) (r : Nat) (x : Seed s n) :
    ((system s n h).atR r x).val = ((itinerary (canonical s n h) r).go x).val := by
  change ((route s n h r).go x).val=_
  simp only [route,itinerary,climbEq]
def read5 (D : Flights false 9) (x : Seed false 9) :=
   (List.range 5).map (fun r => ((itinerary D r).go x).val)
theorem ready (D : Flights false 9)
    (a : ∀ x, ((D 0).go x).val=choiceAt bold x.val)
    (b : ∀ x, ((D 1).go x).val=choiceAt nextLayer x.val) :
    read5 D base=word5 := by
  have t := abstractList (D 0).go (D 1).go a b base
  have eq : [base.val,choiceAt bold base.val,choiceAt nextLayer (choiceAt bold base.val),
     conjugate (choiceAt nextLayer (choiceAt bold ((J false 9).go base).val)),
     conjugate (choiceAt bold ((J false 9).go base).val)] = word5 := by decide +kernel
  exact t.trans eq
theorem frame5 : (List.range 5).map (fun i => (frame.atR i base).val) = word5 := by
  have t := ready (canonical false 9 (by simp [good])) firstStep secondStep
  exact (List.map_congr_left (fun i _ => travelEq false 9 (by simp [good]) i base)).trans t
theorem frameTurn (i : Nat) (l : i<5) : turn5 1 (frame.atR i base).val=
    (frame.atR ((i+1)%5) base).val := by
  have v := (frame.atR i base).property
  change action false 9 (by simp [good]) (frame.atR i base).val=_
  unfold action
  rw [dite_eq_left v]
  change (frame.turn (frame.atR i base)).val=_
  rw [Frame.turn,frame.index i l,frame.retract i l];rfl
theorem five : word5.map (turn5 1) = [[8,1],[6,1,1,1],[9],[7,1,1],[7,2]] := by
  let w := fun i => (frame.atR i base).val
  have a : [w 0,w 1,w 2,w 3,w 4]=word5 := frame5
  rw [←a]
  simp only [List.map_cons,List.map_nil]
  have t (i : Nat) (l : i<5) : turn5 1 (w i)=w ((i+1)%5) := frameTurn i l
  rw [t 0 (by decide),t 1 (by decide),t 2 (by decide),t 3 (by decide),t 4 (by decide)]
  exact congrArg (fun l : List Shape => l.tail ++ [l.headD []]) a
#print axioms matrixEquation
#print axioms five

end OPAC.Port.Audit
