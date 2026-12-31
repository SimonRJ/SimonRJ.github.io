import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_93 : Row := (3,[6, 4, 4],[([7, 6, 1],2),([4, 4, 4, 1, 1],3),([7, 6, 1],4),([4, 3, 3, 3, 1],4),([5, 4, 2, 1, 1, 1],4)])
theorem end14_93_0 : signedWire false 14 (by simp [good]) 3 ([6, 4, 4],0)=([7, 6, 1],2) := by decide +kernel
theorem end14_93_1 : signedWire false 14 (by simp [good]) 3 ([6, 4, 4],1)=([4, 4, 4, 1, 1],3) := by decide +kernel
theorem end14_93_2 : signedWire false 14 (by simp [good]) 3 ([6, 4, 4],2)=([7, 6, 1],4) := by decide +kernel
theorem end14_93_3 : signedWire false 14 (by simp [good]) 3 ([6, 4, 4],3)=([4, 3, 3, 3, 1],4) := by decide +kernel
theorem end14_93_4 : signedWire false 14 (by simp [good]) 3 ([6, 4, 4],4)=([5, 4, 2, 1, 1, 1],4) := by decide +kernel
theorem true14_93 : rowTrue false 14 (by simp [good]) row14_93 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([6, 4, 4],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_93_0,end14_93_1,end14_93_2,end14_93_3,end14_93_4,row14_93]
def row14_94 : Row := (3,[6, 2, 1, 1, 1, 1, 1, 1],[([9, 2, 1, 1, 1],2),([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],3),([3, 3, 2, 1, 1, 1, 1, 1, 1],4),([9, 2, 1, 1, 1],4),([3, 3, 2, 1, 1, 1, 1, 1, 1],0)])
theorem end14_94_0 : signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],0)=([9, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_94_1 : signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],1)=([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_94_2 : signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],2)=([3, 3, 2, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_94_3 : signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],3)=([9, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_94_4 : signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],4)=([3, 3, 2, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_94 : rowTrue false 14 (by simp [good]) row14_94 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([6, 2, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_94_0,end14_94_1,end14_94_2,end14_94_3,end14_94_4,row14_94]
def row14_95 : Row := (3,[5, 4, 1, 1, 1, 1, 1],[([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],0),([6, 3, 1, 1, 1, 1, 1],1),([3, 2, 2, 2, 1, 1, 1, 1, 1],0),([12, 1, 1],1),([11, 3],0)])
theorem end14_95_0 : signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],0)=([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_95_1 : signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],1)=([6, 3, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_95_2 : signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],2)=([3, 2, 2, 2, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_95_3 : signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],3)=([12, 1, 1],1) := by decide +kernel
theorem end14_95_4 : signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],4)=([11, 3],0) := by decide +kernel
theorem true14_95 : rowTrue false 14 (by simp [good]) row14_95 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([5, 4, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_95_0,end14_95_1,end14_95_2,end14_95_3,end14_95_4,row14_95]
#print axioms true14_95
end Logged
