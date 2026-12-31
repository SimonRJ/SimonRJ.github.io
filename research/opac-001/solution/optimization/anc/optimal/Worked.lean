import Closure
namespace OPAC.Worked
open OPAC.Variation.Perm OPAC.Fibre

abbrev X := Bool × Fin 5
def w (x : X) : Int := ([0,1,-3,3,-1] : List Int)[x.2.val]?.getD 0
def F (x : X) : X := (x.1,⟨(x.2.val+1)%5,by omega⟩)
def I (x : X) : X := (!x.1,⟨(5-x.2.val)%5,by omega⟩)
def jump (x : X) := (w (F x)-w x).natAbs

theorem action : ∀ x : X,
    F (F (F (F (F x))))=x ∧ F x≠x ∧ F (F x)≠x ∧ F (F (F x))≠x ∧ F (F (F (F x)))≠x ∧
    I x≠x ∧ I (I x)=x ∧ I (F (I (F x)))=x ∧ w (I x)= -w x ∧
    (w (F x)-w x)%5=1 ∧ jump x≤6 ∧ -3≤w x ∧ w x≤3 := by
  rintro ⟨b,i⟩;revert i b;decide +kernel

theorem values : (∀ b : Bool,
    w (b,2)= -3 ∧ w (b,3)=3 ∧ jump (b,2)=6 ∧
    ((List.finRange 5).map fun i => jump (b,i)).sum=16) ∧
    ([false,true].map fun b => ((List.finRange 5).map fun i => jump (b,i)).sum).sum=32 := by
  decide +kernel

def B (i : Int) : Int := if i=0 then -2 else if i=1 ∨ i= -1 then 2 else 0
def B' (i : Int) : Int := if i=0 then 2 else if i=1 ∨ i= -1 then -1 else
  if i=2 ∨ i= -2 then 1 else 0
theorem central : defect B 0 0=2 ∧ (0-B 0)/2=1 ∧ Test B 0 := by
  refine ⟨by decide,by decide,?_,by decide⟩
  intro i
  unfold rest defect B
  split <;> split <;> omega

theorem fails : defect B' 2 0=0 ∧ defect B' 2 1=1 ∧ defect B' 2 (-1)=1 ∧
    (∀ i,rest B' 2 i=0) ∧ ¬Test B' 2 := by
  refine ⟨by decide,by decide,by decide,?_,fun e => ?_⟩
  · intro i
    by_cases h : -3≤i ∧ i≤3
    · have l : i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have z : ∀ j, j=i ∨ j=i-1 ∨ j=i+1 → B' j=0 := by
      intro j t;unfold B';split <;> omega
    unfold rest defect
    simp [show i≠0 by omega,show i-1≠0 by omega,show i+1≠0 by omega,z _ (Or.inl rfl),
      z (i-1) (by omega),z (i+1) (by omega)]
  · exact (by decide : ¬(2≤rest B' 2 0+defect B' 2 0)) e.2
#print axioms action
#print axioms values
#print axioms central
#print axioms fails

def hist (i : Int) : Int :=
  if i= -3 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=3 then 1 else 0

theorem coefficients (i : Int) :
    expand 2 1 B i=2*hist i ∧ expand 2 1 B' i=hist (i-1)+hist (i+1) := by
  by_cases t : -4≤i ∧ i≤4
  · have e : i= -4 ∨ i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have z (j : Int) (v : i-2≤j ∧ j≤i+2) : B j=0 ∧ B' j=0 := by
    unfold B B';constructor <;> split <;> omega
  have y (j : Int) (v : i-1≤j ∧ j≤i+1) : hist j=0 := by unfold hist;split <;> omega
  have e (G : Int → Int) (g : ∀ j,i-2≤j ∧ j≤i+2 → G j=0) : expand 2 1 G i=0 := by
    unfold expand total
    have l : ∀ a∈List.range (2*2+1),G (i-shift 2 1 a)=0 := by
      intro a h;rw [List.mem_range] at h
      apply g;unfold shift;omega
    have h : ∀ xs : List Nat, (∀ a∈xs,G (i-shift 2 1 a)=0) →
        (xs.map (fun a => G (i-shift 2 1 a))).sum=0 := by
      intro xs;induction xs with
      | nil => simp
      | cons a l ih => intro u;rw [List.map_cons,List.sum_cons,u a (by simp),ih (by grind),Int.zero_add]
    exact h _ l
  rw [e B (fun j v => (z j v).1),e B' (fun j v => (z j v).2),y i (by omega),
    y (i-1) (by omega),y (i+1) (by omega)];decide
#print axioms coefficients
end OPAC.Worked
