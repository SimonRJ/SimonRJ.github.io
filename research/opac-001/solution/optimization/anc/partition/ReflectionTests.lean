import Reflections
open OPAC.Port OPAC.Port.Dihedral

example : (List.range 5).map (axis false) = [0,3,1,4,2] := by decide +kernel
example : (List.range 7).map (axis true) = [0,4,1,5,2,6,3] := by decide +kernel

def x4 : SelfConj 4 := ⟨⟨[2,2],by decide⟩,Subtype.ext (by decide)⟩
def x5 : SelfConj 5 := ⟨⟨[3,1,1],by decide⟩,Subtype.ext (by decide)⟩
#eval ((fixedBijection (s:=false) (n:=4) (by simp [good]) 2).go x4).val.val
#eval ((fixedBijection (s:=true) (n:=5) (by simp [good]) 2).go x5).val.val
