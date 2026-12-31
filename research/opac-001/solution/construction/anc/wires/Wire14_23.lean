import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_69 : Row := (2,[5, 3, 1, 1, 1, 1, 1, 1],[([8, 3, 1, 1, 1],2),([6, 6, 2],3),([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],4),([4, 3, 2, 2, 2, 1],0),([5, 4, 1, 1, 1, 1, 1],0)])
theorem end14_69_0 : signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],0)=([8, 3, 1, 1, 1],2) := by decide +kernel
theorem end14_69_1 : signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],1)=([6, 6, 2],3) := by decide +kernel
theorem end14_69_2 : signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],2)=([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_69_3 : signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],3)=([4, 3, 2, 2, 2, 1],0) := by decide +kernel
theorem end14_69_4 : signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],4)=([5, 4, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_69 : rowTrue false 14 (by simp [good]) row14_69 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([5, 3, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_69_0,end14_69_1,end14_69_2,end14_69_3,end14_69_4,row14_69]
def row14_70 : Row := (2,[5, 2, 2, 1, 1, 1, 1, 1],[([8, 2, 2, 1, 1],2),([7, 4, 2, 1],3),([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([7, 4, 2, 1],0),([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],0)])
theorem end14_70_0 : signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],0)=([8, 2, 2, 1, 1],2) := by decide +kernel
theorem end14_70_1 : signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],1)=([7, 4, 2, 1],3) := by decide +kernel
theorem end14_70_2 : signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],2)=([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_70_3 : signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],3)=([7, 4, 2, 1],0) := by decide +kernel
theorem end14_70_4 : signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],4)=([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_70 : rowTrue false 14 (by simp [good]) row14_70 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([5, 2, 2, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_70_0,end14_70_1,end14_70_2,end14_70_3,end14_70_4,row14_70]
def row14_71 : Row := (2,[4, 4, 2, 1, 1, 1, 1],[([7, 3, 2, 2],2),([2, 2, 2, 2, 2, 1, 1, 1, 1],3),([7, 3, 2, 2],4),([7, 5, 1, 1],3),([6, 6, 2],1)])
theorem end14_71_0 : signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],0)=([7, 3, 2, 2],2) := by decide +kernel
theorem end14_71_1 : signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],1)=([2, 2, 2, 2, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_71_2 : signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],2)=([7, 3, 2, 2],4) := by decide +kernel
theorem end14_71_3 : signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],3)=([7, 5, 1, 1],3) := by decide +kernel
theorem end14_71_4 : signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],4)=([6, 6, 2],1) := by decide +kernel
theorem true14_71 : rowTrue false 14 (by simp [good]) row14_71 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([4, 4, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_71_0,end14_71_1,end14_71_2,end14_71_3,end14_71_4,row14_71]
#print axioms true14_71
end Logged
