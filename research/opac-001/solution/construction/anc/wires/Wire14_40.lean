import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_120 : Row := (4,[5, 5, 1, 1, 1, 1],[([4, 4, 3, 3],3),([5, 4, 3, 1, 1],2),([8, 5, 1],3),([5, 4, 3, 1, 1],4),([5, 4, 2, 2, 1],2)])
theorem end14_120_0 : signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],0)=([4, 4, 3, 3],3) := by decide +kernel
theorem end14_120_1 : signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],1)=([5, 4, 3, 1, 1],2) := by decide +kernel
theorem end14_120_2 : signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],2)=([8, 5, 1],3) := by decide +kernel
theorem end14_120_3 : signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],3)=([5, 4, 3, 1, 1],4) := by decide +kernel
theorem end14_120_4 : signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],4)=([5, 4, 2, 2, 1],2) := by decide +kernel
theorem true14_120 : rowTrue false 14 (by simp [good]) row14_120 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([5, 5, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_120_0,end14_120_1,end14_120_2,end14_120_3,end14_120_4,row14_120]
def row14_121 : Row := (4,[5, 4, 2, 1, 1, 1],[([5, 4, 3, 1, 1],0),([4, 4, 3, 3],1),([5, 3, 3, 2, 1],1),([3, 3, 3, 1, 1, 1, 1, 1],1),([4, 4, 4, 2],4)])
theorem end14_121_0 : signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],0)=([5, 4, 3, 1, 1],0) := by decide +kernel
theorem end14_121_1 : signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],1)=([4, 4, 3, 3],1) := by decide +kernel
theorem end14_121_2 : signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],2)=([5, 3, 3, 2, 1],1) := by decide +kernel
theorem end14_121_3 : signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],3)=([3, 3, 3, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_121_4 : signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],4)=([4, 4, 4, 2],4) := by decide +kernel
theorem true14_121 : rowTrue false 14 (by simp [good]) row14_121 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([5, 4, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_121_0,end14_121_1,end14_121_2,end14_121_3,end14_121_4,row14_121]
def row14_122 : Row := (4,[5, 3, 3, 1, 1, 1],[([3, 3, 2, 2, 1, 1, 1, 1],2),([3, 3, 3, 1, 1, 1, 1, 1],3),([3, 3, 2, 2, 1, 1, 1, 1],4),([8, 3, 3],4),([7, 7],1)])
theorem end14_122_0 : signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],0)=([3, 3, 2, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_122_1 : signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],1)=([3, 3, 3, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_122_2 : signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],2)=([3, 3, 2, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_122_3 : signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],3)=([8, 3, 3],4) := by decide +kernel
theorem end14_122_4 : signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],4)=([7, 7],1) := by decide +kernel
theorem true14_122 : rowTrue false 14 (by simp [good]) row14_122 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([5, 3, 3, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_122_0,end14_122_1,end14_122_2,end14_122_3,end14_122_4,row14_122]
#print axioms true14_122
end Logged
