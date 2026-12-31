import CoreIntervals
namespace OPAC.Core
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

def starts4 : List Key := [(0,0)]
theorem tiles4 : (keys 4).Perm (intervals starts4) := by
  rw [full]
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles4
def starts9 : List Key := [(-1,0),(-1,0),(1,-2),(1,0),(1,0),(1,2)]
theorem tiles9 : (keys 9).Perm (intervals starts9) := by
  rw [full]
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles9
def starts14 : List Key := [(-2,0),(0,-3),(0,-2),(0,-2),(0,-2),(0,-1),(0,0),(0,0),(0,1),(0,2),(0,2),(0,2),(0,3),(2,-2),(2,0),(2,0),(2,2)]
theorem tiles14 : (keys 14).Perm (intervals starts14) := by
  rw [full]
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles14
def starts19 : List Key := [(-1,-4),(-1,-3),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-1),(-1,-1),(-1,0),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,4),(1,-3),(1,-3),(1,-3),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,2),(1,2),(1,3),(1,3),(1,3),(3,0)]
theorem tiles19 : (keys 19).Perm (intervals starts19) := by
  rw [full]
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles19
end OPAC.Core
