import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_117 : Row := (4,[7, 1, 1, 1, 1, 1, 1, 1],[([10, 1, 1, 1, 1],2),([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([4, 3, 1, 1, 1, 1, 1, 1, 1],4),([10, 1, 1, 1, 1],4),([4, 3, 1, 1, 1, 1, 1, 1, 1],1)])
theorem end14_117_0 : signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],0)=([10, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_117_1 : signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],1)=([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_117_2 : signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],2)=([4, 3, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_117_3 : signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],3)=([10, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_117_4 : signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],4)=([4, 3, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_117 : rowTrue false 14 (by simp [good]) row14_117 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([7, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_117_0,end14_117_1,end14_117_2,end14_117_3,end14_117_4,row14_117]
def row14_118 : Row := (4,[6, 3, 1, 1, 1, 1, 1],[([9, 3, 1, 1],2),([4, 3, 1, 1, 1, 1, 1, 1, 1],3),([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([9, 3, 1, 1],4),([5, 5, 2, 1, 1],2)])
theorem end14_118_0 : signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],0)=([9, 3, 1, 1],2) := by decide +kernel
theorem end14_118_1 : signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],1)=([4, 3, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_118_2 : signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],2)=([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_118_3 : signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],3)=([9, 3, 1, 1],4) := by decide +kernel
theorem end14_118_4 : signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],4)=([5, 5, 2, 1, 1],2) := by decide +kernel
theorem true14_118 : rowTrue false 14 (by simp [good]) row14_118 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([6, 3, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_118_0,end14_118_1,end14_118_2,end14_118_3,end14_118_4,row14_118]
def row14_119 : Row := (4,[6, 2, 2, 1, 1, 1, 1],[([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([4, 2, 2, 1, 1, 1, 1, 1, 1],3),([10, 1, 1, 1, 1],1),([9, 2, 2, 1],4),([3, 3, 3, 1, 1, 1, 1, 1],4)])
theorem end14_119_0 : signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],0)=([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_119_1 : signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],1)=([4, 2, 2, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_119_2 : signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],2)=([10, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_119_3 : signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],3)=([9, 2, 2, 1],4) := by decide +kernel
theorem end14_119_4 : signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],4)=([3, 3, 3, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_119 : rowTrue false 14 (by simp [good]) row14_119 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([6, 2, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_119_0,end14_119_1,end14_119_2,end14_119_3,end14_119_4,row14_119]
#print axioms true14_119
end Logged
