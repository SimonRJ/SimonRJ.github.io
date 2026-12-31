import TailFast
/-! Exact comparisons for the four chosen tail indices. All values are
read from the proven digit encodings of P and s in TailPacked. -/
namespace OPAC.Crank.Tail
open OPAC.Tail.Packed

def row (p b n : Nat) :=
    (p=5 ∧ (b=1 ∨ b=2) ∧ n%5=4) ∨ (p=7 ∧ b=1 ∧ n%7=5) ∨ (p=11 ∧ b=1 ∧ n%11=6)

def start (p b : Nat) := b*(p/2)
def index (p b n : Nat) := ((n+1)/2 + b*p-1-start p b)/(b*p)
def chosen (p b n : Nat) := start p b + index p b n * (b*p)

theorem bounds {p b n : Nat} (r : row p b n) (h : 130≤n) :
    n≤2*chosen p b n ∧ 2*chosen p b n<n+22 ∧ chosen p b n+b<n-p := by
  rcases r with ⟨rfl,rfl|rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold chosen index start <;> omega

def test (p b n : Nat) := check n (n-chosen p b n)

set_option maxHeartbeats 15000000
set_option maxRecDepth 1000000
theorem batch :
    (∀ i : Fin 154, test 5 1 (5*i.val+134)=true) ∧
    (∀ i : Fin 111, test 7 1 (7*i.val+131)=true) ∧
    (∀ i : Fin 70, test 11 1 (11*i.val+138)=true) ∧
    (∀ i : Fin 154, test 5 2 (5*i.val+134)=true) := by decide +kernel

theorem range {p b n : Nat} (r : row p b n) (h : 130≤n) (u : n<902) :
    OPAC.Tail.g (n-chosen p b n)>OPAC.Tail.s n := by
  have l := bounds r h
  apply checked u (by omega)
  change test p b n=true
  obtain ⟨a,c,d,e⟩ := batch
  rcases r with ⟨rfl,rfl|rfl,q⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩
  · have t := a ⟨(n-134)/5,by omega⟩;dsimp at t;rw [show 5*((n-134)/5)+134=n by omega] at t;exact t
  · have t := e ⟨(n-134)/5,by omega⟩;dsimp at t;rw [show 5*((n-134)/5)+134=n by omega] at t;exact t
  · have t := c ⟨(n-131)/7,by omega⟩;dsimp at t;rw [show 7*((n-131)/7)+131=n by omega] at t;exact t
  · have t := d ⟨(n-138)/11,by omega⟩;dsimp at t;rw [show 11*((n-138)/11)+138=n by omega] at t;exact t

#print axioms batch
#print axioms range
end OPAC.Crank.Tail
