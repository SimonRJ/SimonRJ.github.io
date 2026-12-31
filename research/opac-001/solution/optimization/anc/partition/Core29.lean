import CoreIntervals
namespace OPAC.Core
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

def starts29 : List Key := [(-3,-2),(-3,0),(-3,0),(-3,2),(-1,-5),(-1,-5),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,5),(-1,5),(1,-6),(1,-5),(1,-5),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-3),(1,-3),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,6),(3,-3),(3,-2),(3,-2),(3,-2),(3,-1),(3,0),(3,0),(3,1),(3,2),(3,2),(3,2),(3,3)]
private def chunk29_6 : List Key := [(-3,0),(-3,1),(-3,2),(-3,3),(-3,4),(-1,-4),(-1,-3),(-1,-3),(-1,-3),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,4),(-1,4),(-1,5),(-1,5),(-1,6),(-1,6),(-1,6),(-1,6),(-1,7),(-1,8),(-1,8),(-1,9),(1,-4),(1,-4),(1,-3),(1,-3),(1,-3),(1,-3),(1,-3),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,5),(1,5),(1,5),(1,7),(1,8),(1,9),(3,-2),(3,-1),(3,1),(3,3),(3,4)]
private theorem check29_6 : (upto 29 6).Perm chunk29_6 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_7 : List Key := [(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,5),(-1,5),(-1,6),(-1,6),(-1,7),(-1,7),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,5),(1,5),(1,6),(1,6),(1,6),(1,6),(1,6),(1,6),(1,7),(1,7),(1,7),(1,7),(1,8),(1,9),(1,10),(3,-2),(3,-1),(3,0),(3,1),(3,1),(3,2),(3,2),(3,2),(3,3),(3,3),(3,4),(3,4),(3,5),(3,5),(3,6),(3,7)]
private theorem check29_7 : (block 29 7).Perm chunk29_7 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_8 : List Key := [(-3,0),(-3,2),(-3,2),(-3,3),(-3,4),(-3,5),(-3,6),(-1,-2),(-1,-2),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,6),(-1,6),(-1,6),(-1,6),(-1,6),(-1,6),(-1,7),(-1,7),(-1,7),(-1,7),(-1,9),(1,-2),(1,-1),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,6),(1,6),(1,7),(1,8),(1,8),(1,8),(1,8),(1,8),(1,8)]
private theorem check29_8 : (block 29 8).Perm chunk29_8 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_9 : List Key := [(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,5),(-1,5),(-1,6),(1,-3),(1,-3),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,3),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,6),(1,6),(1,6),(1,6),(1,6),(1,6),(1,7),(1,7),(1,7),(1,9),(3,-3),(3,-1),(3,-1),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(3,5),(3,5),(3,6)]
private theorem check29_9 : (block 29 9).Perm chunk29_9 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_10 : List Key := [(-3,-2),(-3,-1),(-3,0),(-3,1),(-3,2),(-1,-5),(-1,-5),(-1,-4),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-3),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-2),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(1,-6),(1,-5),(1,-5),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-4),(1,-3),(1,-3),(1,-3),(1,-3),(1,-3),(1,-2),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,1),(1,2)]
private theorem check29_10 : (block 29 10).Perm chunk29_10 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_11 : List Key := [(-1,-1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,5),(1,-4),(1,-3),(1,-2),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,-1),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,3),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,5),(1,5),(1,6),(1,6),(1,6),(1,6),(1,7),(1,8),(3,-2),(3,0),(3,0),(3,0),(3,1),(3,2),(3,2),(3,2),(3,2),(3,3),(3,4),(3,4),(3,4),(3,6)]
private theorem check29_11 : (block 29 11).Perm chunk29_11 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_12 : List Key := [(-3,1),(-3,4),(-1,-1),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,3),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,4),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,5),(-1,6),(-1,6),(-1,6),(-1,6),(-1,7),(-1,7),(-1,7),(1,1),(1,2),(1,3),(1,3),(1,3),(1,3),(1,4),(1,4),(1,5),(1,5),(1,6),(1,7),(1,7),(1,7)]
private theorem check29_12 : (block 29 12).Perm chunk29_12 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_13 : List Key := [(-1,4),(1,0),(1,1),(1,1),(1,2),(1,2),(1,2),(1,3),(1,3),(1,4),(1,4),(1,4),(1,4),(1,4),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,6),(1,6),(1,6),(1,6),(1,7),(1,8),(1,8),(1,8),(1,8),(3,2),(3,2),(3,2),(3,4),(3,5),(3,6)]
private theorem check29_13 : (block 29 13).Perm chunk29_13 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_14 : List Key := [(-3,3),(-1,-3),(-1,-1),(-1,-1),(-1,0),(-1,0),(-1,0),(-1,1),(-1,1),(-1,1),(-1,1),(-1,2),(-1,3),(-1,3),(-1,3),(-1,3),(-1,5),(-1,5),(-1,6),(1,0),(1,1),(1,3)]
private theorem check29_14 : (block 29 14).Perm chunk29_14 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_15 : List Key := [(1,-5),(1,-4),(1,-4),(1,-4),(1,-4),(1,-3),(1,-3),(1,-2),(1,-2),(1,-2),(1,-1),(1,-1),(1,-1),(1,0),(3,-2),(3,-1)]
private theorem check29_15 : (block 29 15).Perm chunk29_15 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_16 : List Key := [(-1,-1),(-1,1),(-1,2),(-1,2),(-1,2),(-1,2),(-1,3),(-1,5)]
private theorem check29_16 : (block 29 16).Perm chunk29_16 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_17 : List Key := [(1,3),(1,5),(1,7)]
private theorem check29_17 : (block 29 17).Perm chunk29_17 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_18 : List Key := [(-1,4)]
private theorem check29_18 : (block 29 18).Perm chunk29_18 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_19 : List Key := []
private theorem check29_19 : (block 29 19).Perm chunk29_19 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_20 : List Key := []
private theorem check29_20 : (block 29 20).Perm chunk29_20 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_21 : List Key := []
private theorem check29_21 : (block 29 21).Perm chunk29_21 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_22 : List Key := []
private theorem check29_22 : (block 29 22).Perm chunk29_22 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_23 : List Key := []
private theorem check29_23 : (block 29 23).Perm chunk29_23 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_24 : List Key := []
private theorem check29_24 : (block 29 24).Perm chunk29_24 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_25 : List Key := []
private theorem check29_25 : (block 29 25).Perm chunk29_25 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_26 : List Key := []
private theorem check29_26 : (block 29 26).Perm chunk29_26 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_27 : List Key := []
private theorem check29_27 : (block 29 27).Perm chunk29_27 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_28 : List Key := []
private theorem check29_28 : (block 29 28).Perm chunk29_28 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def chunk29_29 : List Key := []
private theorem check29_29 : (block 29 29).Perm chunk29_29 := by
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)
private def gathered29 := chunk29_29 ++ (chunk29_28 ++ (chunk29_27 ++ (chunk29_26 ++ (chunk29_25 ++ (chunk29_24 ++ (chunk29_23 ++ (chunk29_22 ++ (chunk29_21 ++ (chunk29_20 ++ (chunk29_19 ++ (chunk29_18 ++ (chunk29_17 ++ (chunk29_16 ++ (chunk29_15 ++ (chunk29_14 ++ (chunk29_13 ++ (chunk29_12 ++ (chunk29_11 ++ (chunk29_10 ++ (chunk29_9 ++ (chunk29_8 ++ (chunk29_7 ++ (chunk29_6)))))))))))))))))))))))
private theorem gatheredProof29 : (keys 29).Perm gathered29 := by
  rw [full]
  refine extension (by decide) check29_29 ?_
  refine extension (by decide) check29_28 ?_
  refine extension (by decide) check29_27 ?_
  refine extension (by decide) check29_26 ?_
  refine extension (by decide) check29_25 ?_
  refine extension (by decide) check29_24 ?_
  refine extension (by decide) check29_23 ?_
  refine extension (by decide) check29_22 ?_
  refine extension (by decide) check29_21 ?_
  refine extension (by decide) check29_20 ?_
  refine extension (by decide) check29_19 ?_
  refine extension (by decide) check29_18 ?_
  refine extension (by decide) check29_17 ?_
  refine extension (by decide) check29_16 ?_
  refine extension (by decide) check29_15 ?_
  refine extension (by decide) check29_14 ?_
  refine extension (by decide) check29_13 ?_
  refine extension (by decide) check29_12 ?_
  refine extension (by decide) check29_11 ?_
  refine extension (by decide) check29_10 ?_
  refine extension (by decide) check29_9 ?_
  refine extension (by decide) check29_8 ?_
  refine extension (by decide) check29_7 ?_
  exact check29_6
theorem tiles29 : (keys 29).Perm (intervals starts29) := by
  apply (gatheredProof29).trans
  apply permOfOrder
  exact eq_of_beq (by decide +kernel)

#print axioms tiles29
end OPAC.Core
