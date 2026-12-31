import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_66 : Row := (2,[6, 3, 3, 2],[([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([4, 3, 3, 2, 1, 1],3),([5, 3, 2, 1, 1, 1, 1],0),([11, 2, 1],1),([7, 3, 2, 2],1)])
theorem end14_66_0 : signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],0)=([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_66_1 : signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],1)=([4, 3, 3, 2, 1, 1],3) := by decide +kernel
theorem end14_66_2 : signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],2)=([5, 3, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_66_3 : signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],3)=([11, 2, 1],1) := by decide +kernel
theorem end14_66_4 : signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],4)=([7, 3, 2, 2],1) := by decide +kernel
theorem true14_66 : rowTrue false 14 (by simp [good]) row14_66 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 3, 3, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_66_0,end14_66_1,end14_66_2,end14_66_3,end14_66_4,row14_66]
def row14_67 : Row := (2,[6, 1, 1, 1, 1, 1, 1, 1, 1],[([9, 1, 1, 1, 1, 1],2),([6, 2, 1, 1, 1, 1, 1, 1],1),([9, 1, 1, 1, 1, 1],0),([4, 4, 2, 2, 1, 1],4),([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],4)])
theorem end14_67_0 : signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],0)=([9, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_67_1 : signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],1)=([6, 2, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_67_2 : signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],2)=([9, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_67_3 : signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],3)=([4, 4, 2, 2, 1, 1],4) := by decide +kernel
theorem end14_67_4 : signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],4)=([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_67 : rowTrue false 14 (by simp [good]) row14_67 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_67_0,end14_67_1,end14_67_2,end14_67_3,end14_67_4,row14_67]
def row14_68 : Row := (2,[5, 5, 4],[([5, 3, 2, 1, 1, 1, 1],2),([10, 4],3),([5, 3, 2, 1, 1, 1, 1],4),([6, 4, 4],0),([7, 3, 3, 1],0)])
theorem end14_68_0 : signedWire false 14 (by simp [good]) 2 ([5, 5, 4],0)=([5, 3, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_68_1 : signedWire false 14 (by simp [good]) 2 ([5, 5, 4],1)=([10, 4],3) := by decide +kernel
theorem end14_68_2 : signedWire false 14 (by simp [good]) 2 ([5, 5, 4],2)=([5, 3, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_68_3 : signedWire false 14 (by simp [good]) 2 ([5, 5, 4],3)=([6, 4, 4],0) := by decide +kernel
theorem end14_68_4 : signedWire false 14 (by simp [good]) 2 ([5, 5, 4],4)=([7, 3, 3, 1],0) := by decide +kernel
theorem true14_68 : rowTrue false 14 (by simp [good]) row14_68 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([5, 5, 4],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_68_0,end14_68_1,end14_68_2,end14_68_3,end14_68_4,row14_68]
#print axioms true14_68
end Logged
