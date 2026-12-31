import Decor
namespace OPAC.Port
open Tiles (Tag family definite degree)
open Network (bits everyBit tags everyTag)
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev HP := L × Bool × Tag × Bool
def fits (q : Bool) (z : HP) : Prop :=
  definite z.2.2.1=(!q) ∧ family z.2.2.1=z.1.1 ∧ (z.2.2.2=false ∨ z.2.2.1=.c)
instance (q : Bool) (z : HP) : Decidable (fits q z) := by unfold fits; infer_instance
def hs (s q : Bool) : List HP := ((lanes s).flatMap fun l => bits.flatMap fun e =>
  tags.flatMap fun t => bits.map fun d => (l,e,t,d)).filter fun z => decide (fits q z)
theorem hMem (s q : Bool) (z : HP) : z∈hs s q ↔ z.1∈lanes s ∧ fits q z := by
  rcases z with ⟨l,e,t,d⟩
  simp [hs,everyBit,everyTag]

def pool (s q : Bool) := none :: (hs s q).map some
abbrev Two := Bool × Option HP
def twins (s q : Bool) := bits.flatMap fun w => (pool s q).map fun y => (w,y)
local instance : DecidableEq Two := instDecidableEqOfLawfulBEq
theorem twinsND : ∀ s q, (twins s q).Nodup := by intro s q;cases s <;> cases q <;> decide +kernel
theorem twinsMem (s q w : Bool) (x : Option HP) : (w,x)∈twins s q ↔ x∈pool s q := by
  simp [twins,everyBit]

def allow (s : Bool) (v : Int) := s=true ∧ (v=0 ∨ v=3)
instance (s : Bool) (v : Int) : Decidable (allow s v) := by unfold allow;infer_instance
def testH (s : Bool) (a b v : Int) : Option HP → Bool
| none => decide (allow s v)
| some (l,e,t,_) => decide ((degree t a b+l.2.1+bit e)%p s=v)

def tone (s q : Bool) (v : Int) : Option HP → Int
| none => flip q + if v=0 then 1 else 0
| some (l,e,_,_) => minus s l+bit e

def ht (s diag : Bool) (a b v : Int) (x : Two) :=
  if x.1 then !diag && testH s b a v x.2 else testH s a b v x.2
def balancedH (s q diag : Bool) (a b v : Int) :=
  Balanced (twins s q) (ht s diag a b v) (fun x => tone s q v x.2)
instance (s q diag : Bool) (a b v : Int) : Decidable (balancedH s q diag a b v) := by
  unfold balancedH Balanced;infer_instance
open Lattice (D Q)
theorem H5 : ∀ a b : Fin 5, Q a.val b.val %5=0 → ∀ v : Fin 5,
    balancedH false true false a.val b.val v.val ∧
     (a=b → balancedH false true true a.val b.val v.val) := by decide +kernel
theorem H7 : ∀ q : Bool, ∀ a b : Fin 7, (if q then Q else D) a.val b.val %7=2 →
    a≠b ∧ ∀ v : Fin 7, balancedH true q false a.val b.val v.val := by decide +kernel
end OPAC.Port
