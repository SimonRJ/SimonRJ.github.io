import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_39 : Row := (1,[6, 2, 2, 2, 2],[([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],3),([4, 2, 2, 2, 2, 1, 1],3),([7, 2, 2, 2, 1],4),([6, 1, 1, 1, 1, 1, 1, 1, 1],1),([5, 5, 4],2)])
theorem end14_39_0 : signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],0)=([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_39_1 : signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],1)=([4, 2, 2, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_39_2 : signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],2)=([7, 2, 2, 2, 1],4) := by decide +kernel
theorem end14_39_3 : signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],3)=([6, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_39_4 : signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],4)=([5, 5, 4],2) := by decide +kernel
theorem true14_39 : rowTrue false 14 (by simp [good]) row14_39 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([6, 2, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_39_0,end14_39_1,end14_39_2,end14_39_3,end14_39_4,row14_39]
def row14_40 : Row := (1,[5, 5, 3, 1],[([6, 3, 3, 2],3),([11, 1, 1, 1],3),([5, 5, 4],0),([4, 3, 3, 1, 1, 1, 1],0),([5, 2, 2, 1, 1, 1, 1, 1],1)])
theorem end14_40_0 : signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],0)=([6, 3, 3, 2],3) := by decide +kernel
theorem end14_40_1 : signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],1)=([11, 1, 1, 1],3) := by decide +kernel
theorem end14_40_2 : signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],2)=([5, 5, 4],0) := by decide +kernel
theorem end14_40_3 : signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],3)=([4, 3, 3, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_40_4 : signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],4)=([5, 2, 2, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_40 : rowTrue false 14 (by simp [good]) row14_40 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 5, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_40_0,end14_40_1,end14_40_2,end14_40_3,end14_40_4,row14_40]
def row14_41 : Row := (1,[5, 5, 2, 2],[([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([6, 3, 3, 2],2),([8, 2, 1, 1, 1, 1],4),([6, 3, 3, 2],4),([7, 4, 1, 1, 1],4)])
theorem end14_41_0 : signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],0)=([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_41_1 : signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],1)=([6, 3, 3, 2],2) := by decide +kernel
theorem end14_41_2 : signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],2)=([8, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_41_3 : signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],3)=([6, 3, 3, 2],4) := by decide +kernel
theorem end14_41_4 : signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],4)=([7, 4, 1, 1, 1],4) := by decide +kernel
theorem true14_41 : rowTrue false 14 (by simp [good]) row14_41 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 5, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_41_0,end14_41_1,end14_41_2,end14_41_3,end14_41_4,row14_41]
#print axioms true14_41
end Logged
