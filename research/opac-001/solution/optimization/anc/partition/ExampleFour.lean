import Nine
namespace OPAC.Port.Audit
set_option synthInstance.maxSize 10000
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
def ent (m : Int) (x : Shape) (k : Int) : EndPt :=
  ((m,x),(1,(k,0,false),false),false)
def local4 := (jointEnds false 10 1).run
def outer4 := (endMatch false 4 1 (by simp [good])).run
theorem traceFour :
    local4 (.inl ((-1,[2,2]),0)) = .inr (ent (-1) [2,2] 1) ∧
    outer4 (ent (-1) [2,2] 1) = ent 0 [2,2,1] 1 ∧
    local4 (.inr (ent 0 [2,2,1] 1)) = .inr (ent 0 [2,2,1] 2) ∧
    outer4 (ent 0 [2,2,1] 2) = ent (-1) [3,1] 2 ∧
    local4 (.inr (ent (-1) [3,1] 2)) = .inl ((-1,[3,1]),3) ∧
    point false 4 0 (by simp [good]) ([2,2],0) = ([3,1],3) := by decide +kernel
#print axioms traceFour

def at9 (r : Int) := point false 9 r (by simp [good])
end OPAC.Port.Audit
