import CoreIntervals
namespace OPAC.Core
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

def starts24 : List Key := [(-2,-3),(-2,-2),(-2,-2),(-2,-2),(-2,-1),(-2,0),(-2,0),(-2,1),(-2,2),(-2,2),(-2,2),(-2,3),(0,-5),(0,-4),(0,-4),(0,-4),(0,-4),(0,-4),(0,-3),(0,-3),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,5),(2,-3),(2,-3),(2,-3),(2,-2),(2,-2),(2,-1),(2,-1),(2,-1),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,2),(2,2),(2,3),(2,3),(2,3)]
private def chunk24_6 : List Key := [(-2,-2),(-2,-1),(-2,-1),(-2,0),(-2,0),(-2,1),(-2,1),(-2,1),(-2,2),(-2,2),(-2,2),(-2,2),(-2,2),(-2,2),(-2,3),(-2,3),(-2,4),(-2,4),(-2,5),(-2,5),(-2,6),(0,-4),(0,-3),(0,-3),(0,-3),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-2),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,5),(0,5),(0,6),(0,6),(0,6),(0,6),(0,7),(0,8),(0,9),(2,-3),(2,-2),(2,-2),(2,-1),(2,-1),(2,-1),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,4),(2,4),(2,5),(2,5)]
private theorem check24_6 : (upto 24 6).Perm chunk24_6 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_7 : List Key := [(0,-1),(0,0),(0,0),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,5),(0,5),(0,5),(0,5),(0,5),(0,6),(0,6),(0,6),(0,7),(0,7),(0,7),(2,-2),(2,-1),(2,0),(2,0),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,4),(2,4),(2,4),(2,5),(2,6),(2,6),(2,7),(2,7),(2,7)]
private theorem check24_7 : (block 24 7).Perm chunk24_7 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_8 : List Key := [(-2,0),(-2,0),(-2,1),(-2,2),(-2,2),(-2,3),(-2,3),(-2,3),(-2,4),(-2,4),(-2,4),(-2,5),(-2,5),(-2,5),(-2,6),(-2,6),(-2,6),(0,-2),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,4),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,5),(0,6),(0,6),(0,6),(0,6),(0,7),(0,8),(0,8),(0,8),(0,8),(2,2),(2,4)]
private theorem check24_8 : (block 24 8).Perm chunk24_8 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_9 : List Key := [(0,-3),(0,-1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,2),(0,3),(0,3),(0,3),(0,3),(0,4),(0,5),(0,5),(0,5),(0,6),(2,-3),(2,-3),(2,-1),(2,-1),(2,-1),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,3),(2,3),(2,3),(2,3),(2,4),(2,5),(2,5),(2,5),(2,6)]
private theorem check24_9 : (block 24 9).Perm chunk24_9 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_10 : List Key := [(-2,-3),(-2,-2),(-2,-2),(-2,-2),(-2,-1),(-2,-1),(-2,-1),(-2,0),(-2,0),(-2,0),(-2,1),(-2,1),(-2,2),(-2,2),(0,-5),(0,-4),(0,-4),(0,-4),(0,-4),(0,-3),(0,-3),(0,-3),(0,-3),(0,-2),(0,-2),(0,-2),(0,-2),(0,-1),(0,-1),(0,-1),(0,-1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,2),(0,2)]
private theorem check24_10 : (block 24 10).Perm chunk24_10 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_11 : List Key := [(0,-1),(0,0),(0,0),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,2),(0,2),(0,3),(0,3),(0,4),(0,4),(0,5),(2,-2),(2,0),(2,0),(2,0),(2,1),(2,1),(2,3),(2,3),(2,4),(2,4),(2,4),(2,6)]
private theorem check24_11 : (block 24 11).Perm chunk24_11 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_12 : List Key := [(-2,1),(-2,1),(-2,3),(-2,4),(-2,4),(-2,7),(0,1),(0,1),(0,2),(0,3),(0,3),(0,3),(0,3),(0,4),(0,4),(0,4),(0,5),(0,5),(0,6),(0,7),(0,7),(0,7)]
private theorem check24_12 : (block 24 12).Perm chunk24_12 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_13 : List Key := [(0,2),(0,4),(0,4),(0,8),(2,2),(2,2),(2,2),(2,4),(2,4),(2,5),(2,5),(2,6)]
private theorem check24_13 : (block 24 13).Perm chunk24_13 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_14 : List Key := [(-2,3),(-2,3),(0,0),(0,1),(0,3),(0,3)]
private theorem check24_14 : (block 24 14).Perm chunk24_14 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_15 : List Key := [(0,-4),(2,-2),(2,-1)]
private theorem check24_15 : (block 24 15).Perm chunk24_15 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_16 : List Key := [(0,2)]
private theorem check24_16 : (block 24 16).Perm chunk24_16 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_17 : List Key := []
private theorem check24_17 : (block 24 17).Perm chunk24_17 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_18 : List Key := []
private theorem check24_18 : (block 24 18).Perm chunk24_18 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_19 : List Key := []
private theorem check24_19 : (block 24 19).Perm chunk24_19 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_20 : List Key := []
private theorem check24_20 : (block 24 20).Perm chunk24_20 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_21 : List Key := []
private theorem check24_21 : (block 24 21).Perm chunk24_21 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_22 : List Key := []
private theorem check24_22 : (block 24 22).Perm chunk24_22 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_23 : List Key := []
private theorem check24_23 : (block 24 23).Perm chunk24_23 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk24_24 : List Key := []
private theorem check24_24 : (block 24 24).Perm chunk24_24 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def gathered24 := chunk24_24 ++ (chunk24_23 ++ (chunk24_22 ++ (chunk24_21 ++ (chunk24_20 ++ (chunk24_19 ++ (chunk24_18 ++ (chunk24_17 ++ (chunk24_16 ++ (chunk24_15 ++ (chunk24_14 ++ (chunk24_13 ++ (chunk24_12 ++ (chunk24_11 ++ (chunk24_10 ++ (chunk24_9 ++ (chunk24_8 ++ (chunk24_7 ++ (chunk24_6))))))))))))))))))
private theorem gatheredProof24 : (keys 24).Perm gathered24 := by
  rw [full]
  refine extension (by decide) check24_24 ?_
  refine extension (by decide) check24_23 ?_
  refine extension (by decide) check24_22 ?_
  refine extension (by decide) check24_21 ?_
  refine extension (by decide) check24_20 ?_
  refine extension (by decide) check24_19 ?_
  refine extension (by decide) check24_18 ?_
  refine extension (by decide) check24_17 ?_
  refine extension (by decide) check24_16 ?_
  refine extension (by decide) check24_15 ?_
  refine extension (by decide) check24_14 ?_
  refine extension (by decide) check24_13 ?_
  refine extension (by decide) check24_12 ?_
  refine extension (by decide) check24_11 ?_
  refine extension (by decide) check24_10 ?_
  refine extension (by decide) check24_9 ?_
  refine extension (by decide) check24_8 ?_
  refine extension (by decide) check24_7 ?_
  exact check24_6
theorem tiles24 : (keys 24).Perm (intervals starts24 ++ unitSlots) := by
  apply (gatheredProof24).trans
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles24
end OPAC.Core
