import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_108 : Row := (4,[12, 1, 1],[([7, 7],0),([9, 3, 1, 1],3),([12, 2],0),([8, 5, 1],1),([4, 4, 3, 3],4)])
theorem end14_108_0 : signedWire false 14 (by simp [good]) 4 ([12, 1, 1],0)=([7, 7],0) := by decide +kernel
theorem end14_108_1 : signedWire false 14 (by simp [good]) 4 ([12, 1, 1],1)=([9, 3, 1, 1],3) := by decide +kernel
theorem end14_108_2 : signedWire false 14 (by simp [good]) 4 ([12, 1, 1],2)=([12, 2],0) := by decide +kernel
theorem end14_108_3 : signedWire false 14 (by simp [good]) 4 ([12, 1, 1],3)=([8, 5, 1],1) := by decide +kernel
theorem end14_108_4 : signedWire false 14 (by simp [good]) 4 ([12, 1, 1],4)=([4, 4, 3, 3],4) := by decide +kernel
theorem true14_108 : rowTrue false 14 (by simp [good]) row14_108 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([12, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_108_0,end14_108_1,end14_108_2,end14_108_3,end14_108_4,row14_108]
def row14_109 : Row := (4,[11, 3],[([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],2),([5, 3, 3, 2, 1],2),([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([5, 3, 3, 2, 1],4),([3, 3, 2, 2, 1, 1, 1, 1],0)])
theorem end14_109_0 : signedWire false 14 (by simp [good]) 4 ([11, 3],0)=([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_109_1 : signedWire false 14 (by simp [good]) 4 ([11, 3],1)=([5, 3, 3, 2, 1],2) := by decide +kernel
theorem end14_109_2 : signedWire false 14 (by simp [good]) 4 ([11, 3],2)=([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_109_3 : signedWire false 14 (by simp [good]) 4 ([11, 3],3)=([5, 3, 3, 2, 1],4) := by decide +kernel
theorem end14_109_4 : signedWire false 14 (by simp [good]) 4 ([11, 3],4)=([3, 3, 2, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_109 : rowTrue false 14 (by simp [good]) row14_109 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([11, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_109_0,end14_109_1,end14_109_2,end14_109_3,end14_109_4,row14_109]
def row14_110 : Row := (4,[9, 2, 1, 1, 1],[([4, 3, 1, 1, 1, 1, 1, 1, 1],2),([7, 2, 1, 1, 1, 1, 1],3),([7, 2, 1, 1, 1, 1, 1],0),([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([5, 4, 2, 2, 1],4)])
theorem end14_110_0 : signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],0)=([4, 3, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_110_1 : signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],1)=([7, 2, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_110_2 : signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],2)=([7, 2, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_110_3 : signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],3)=([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_110_4 : signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],4)=([5, 4, 2, 2, 1],4) := by decide +kernel
theorem true14_110 : rowTrue false 14 (by simp [good]) row14_110 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([9, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_110_0,end14_110_1,end14_110_2,end14_110_3,end14_110_4,row14_110]
#print axioms true14_110
end Logged
