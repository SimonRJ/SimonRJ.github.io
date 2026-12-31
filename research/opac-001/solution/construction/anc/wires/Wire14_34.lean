import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_102 : Row := (3,[4, 2, 2, 2, 2, 2],[([6, 2, 2, 1, 1, 1, 1],1),([2, 2, 2, 2, 2, 2, 1, 1],3),([4, 4, 3, 2, 1],1),([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([5, 2, 2, 2, 2, 1],4)])
theorem end14_102_0 : signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],0)=([6, 2, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_102_1 : signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],1)=([2, 2, 2, 2, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_102_2 : signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],2)=([4, 4, 3, 2, 1],1) := by decide +kernel
theorem end14_102_3 : signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],3)=([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_102_4 : signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],4)=([5, 2, 2, 2, 2, 1],4) := by decide +kernel
theorem true14_102 : rowTrue false 14 (by simp [good]) row14_102 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 2, 2, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_102_0,end14_102_1,end14_102_2,end14_102_3,end14_102_4,row14_102]
def row14_103 : Row := (3,[4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([6, 2, 2, 1, 1, 1, 1],0),([4, 3, 3, 2, 2],3),([6, 2, 2, 1, 1, 1, 1],4),([4, 3, 3, 3, 1],0),([7, 5, 2],1)])
theorem end14_103_0 : signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([6, 2, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_103_1 : signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([4, 3, 3, 2, 2],3) := by decide +kernel
theorem end14_103_2 : signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([6, 2, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_103_3 : signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([4, 3, 3, 3, 1],0) := by decide +kernel
theorem end14_103_4 : signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([7, 5, 2],1) := by decide +kernel
theorem true14_103 : rowTrue false 14 (by simp [good]) row14_103 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_103_0,end14_103_1,end14_103_2,end14_103_3,end14_103_4,row14_103]
def row14_104 : Row := (3,[3, 3, 3, 3, 2],[([5, 2, 2, 2, 2, 1],3),([7, 5, 2],3),([5, 2, 2, 2, 2, 1],2),([4, 4, 4, 1, 1],1),([5, 3, 3, 1, 1, 1],0)])
theorem end14_104_0 : signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],0)=([5, 2, 2, 2, 2, 1],3) := by decide +kernel
theorem end14_104_1 : signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],1)=([7, 5, 2],3) := by decide +kernel
theorem end14_104_2 : signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],2)=([5, 2, 2, 2, 2, 1],2) := by decide +kernel
theorem end14_104_3 : signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],3)=([4, 4, 4, 1, 1],1) := by decide +kernel
theorem end14_104_4 : signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],4)=([5, 3, 3, 1, 1, 1],0) := by decide +kernel
theorem true14_104 : rowTrue false 14 (by simp [good]) row14_104 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([3, 3, 3, 3, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_104_0,end14_104_1,end14_104_2,end14_104_3,end14_104_4,row14_104]
#print axioms true14_104
end Logged
