import CrankSmall
namespace OPAC.Crank.Tail

def verify (p b n : Nat) :=
  let d := c p b n 0-(self n:Int)
  decide (if deficit n then d= -2 ∧ c p b n b=1
          else if tied p b n then d=0 else 0<d)

set_option maxHeartbeats 40000000
set_option maxRecDepth 250000

theorem centralBatch :
    (∀ i : Fin 26, verify 5 1 (5*i.val+4)=true) ∧
    (∀ i : Fin 18, verify 7 1 (7*i.val+5)=true) ∧
    (∀ i : Fin 12, verify 11 1 (11*i.val+6)=true) ∧
    (∀ i : Fin 26, verify 5 2 (5*i.val+4)=true) := by decide +kernel

theorem lowBatch :
    (∀ i : Fin 8, check 5 1 (5*i.val+4)=true) ∧
    (∀ i : Fin 6, check 7 1 (7*i.val+5)=true) ∧
    (∀ i : Fin 4, check 11 1 (11*i.val+6)=true) ∧
    (∀ i : Fin 8, check 5 2 (5*i.val+4)=true) := by decide +kernel

variable {n p b : Nat}
theorem testOK (r : row p b n) (l : n<130) : verify p b n=true := by
  obtain ⟨a,c,d,e⟩ := centralBatch
  rcases r with ⟨rfl,rfl|rfl,q⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩
  · have t := a ⟨n/5,by omega⟩;dsimp at t;rw [show 5*(n/5)+4=n by omega] at t;exact t
  · have t := e ⟨n/5,by omega⟩;dsimp at t;rw [show 5*(n/5)+4=n by omega] at t;exact t
  · have t := c ⟨n/7,by omega⟩;dsimp at t;rw [show 7*(n/7)+5=n by omega] at t;exact t
  · have t := d ⟨n/11,by omega⟩;dsimp at t;rw [show 11*(n/11)+6=n by omega] at t;exact t

theorem lowOK (r : row p b n) (l : n<44) : check p b n=true := by
  obtain ⟨a,c,d,e⟩ := lowBatch
  rcases r with ⟨rfl,rfl|rfl,q⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩
  · have t := a ⟨n/5,by omega⟩;dsimp at t;rw [show 5*(n/5)+4=n by omega] at t;exact t
  · have t := e ⟨n/5,by omega⟩;dsimp at t;rw [show 5*(n/5)+4=n by omega] at t;exact t
  · have t := c ⟨n/7,by omega⟩;dsimp at t;rw [show 7*(n/7)+5=n by omega] at t;exact t
  · have t := d ⟨n/11,by omega⟩;dsimp at t;rw [show 11*(n/11)+6=n by omega] at t;exact t

theorem centralSmall (v : 2≤n) (r : row p b n) (l : n<130) :
    let d := quotient v p b 0-(OPAC.Tail.s n:Int)
    if deficit n then d= -2 ∧ quotient v p b b=1 else if tied p b n then d=0 else 0<d := by
  have t := testOK r l
  unfold verify at t
  dsimp only at t
  rw [cSpec v r l,selfSpec l,cSpec v r l,Int.natCast_zero] at t
  exact of_decide_eq_true t

theorem positiveLow (v : 2≤n) (r : row p b n) (l : n<44) (j : Nat) :
    0≤quotient v p b j := by
  by_cases e : j≤n
  · have t := lowOK r l
    unfold check at t
    have a := (Bool.and_eq_true _ _).mp t
    have w := of_decide_eq_true (List.all_eq_true.mp a.2 j (List.mem_range.mpr (by omega)))
    rw [cSpec v r (by omega)] at w
    exact w
  · rw [quotientOff v r _ (by omega)];omega

#print axioms centralSmall
#print axioms positiveLow
end OPAC.Crank.Tail
