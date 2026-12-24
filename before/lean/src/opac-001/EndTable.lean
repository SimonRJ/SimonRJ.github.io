import Decor
namespace OPAC.Port
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Network (bits everyBit copies)
abbrev EP := Decor × Bool
def es (s : Bool) : List EP := ((decs s).flatMap fun z => bits.map fun d => (z,d)).filter
  fun x => decide (x.2=false ∨ x.1.2.1.1=3)
theorem eMem (s : Bool) (z : Decor) (d : Bool) :
    (z,d)∈es s ↔ z∈decs s ∧ copies z.2.1.1 d := by
  simp [es,everyBit,copies]
  have : z∈decs s → z.2.1.1=1 ∨ z.2.1.1=2 ∨ z.2.1.1=3 :=
    fun g => kinds ((memD s z.1 z.2.1 z.2.2).mp g)
  grind

def special (s : Bool) (u : Int) := if s then u=3 ∨ u=5 else u=2 ∨ u=4
instance (s : Bool) (u : Int) : Decidable (special s u) := by unfold special;infer_instance
def target (s : Bool) (v : Int) := v=inc s ∨ v=inc s-1
instance (s : Bool) (v : Int) : Decidable (target s v) := by unfold target;infer_instance
def offset (s : Bool) (u : Int) := if u=(if s then 3 else 2) then (0:Int) else 1
def hue (s : Bool) (v : Int) : Int := if v=inc s then 0 else 1
def testE (s : Bool) (u v : Int) (z : EP) :=
  decide ((edgeI z.1.2.1.1 u 0 z.1.2.2 + add s z.1)%p s=v)
abbrev Mix := Nat ⊕ EP
def mix (s : Bool) : List Mix := (List.range (deg s)).map Sum.inl ++ (es s).map Sum.inr
def takeE (s : Bool) (u v : Int) : Mix → Bool :=
  Sum.elim (fun _ => decide (special s u ∧ target s v)) (testE s u v)
def tint (s : Bool) (u v : Int) : Mix → Int :=
  Sum.elim (fun _ => offset s u+hue s v) (fun x => shade s x.1)
local instance : DecidableEq Mix := instDecidableEqOfLawfulBEq
theorem mixND : ∀ s, (mix s).Nodup := by intro s;cases s <;> decide +kernel
def balancedE (s : Bool) (u v : Int) := Balanced (mix s) (takeE s u v) (tint s u v)
instance (s : Bool) (u v : Int) : Decidable (balancedE s u v) := by
  unfold balancedE Balanced;infer_instance
theorem E5 : ∀ u v : Fin 5, balancedE false u.val v.val := by decide +kernel
theorem E7 : ∀ u v : Fin 7, balancedE true u.val v.val := by decide +kernel
end OPAC.Port
