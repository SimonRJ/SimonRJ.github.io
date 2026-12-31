import Nine
namespace OPAC.Port.Audit
open OPAC
-- No search is needed here. The rank classes are singletons.
def word7 : List Shape := [[3,1,1],[3,2],[4,1],[1,1,1,1,1],[5],[2,1,1,1],[2,2,1]]
theorem seven :
    word7.map (turn7 0) = [[3,2],[4,1],[1,1,1,1,1],[5],[2,1,1,1],[2,2,1],[3,1,1]] := by
  have go (x y : Shape) (hx : x ∈ parts 5) (hy : y ∈ parts 5) (e : rankMod 7 y = (rankMod 7 x+1)%7) :
      turn7 0 x=y := by
    obtain ⟨m,r,_⟩ := OPAC7 0 x hx
    have uniq : ∀ a ∈ parts 5, ∀ b ∈ parts 5, rankMod 7 a=rankMod 7 b → a=b := by decide +kernel
    exact uniq _ m _ hy ((r 1).trans e.symm)
  simp only [word7,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  repeat' first | constructor | apply go <;> decide +kernel
#print axioms seven
end OPAC.Port.Audit
