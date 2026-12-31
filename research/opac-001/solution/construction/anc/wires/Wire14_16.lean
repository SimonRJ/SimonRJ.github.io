import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_48 : Row := (1,[4, 2, 2, 2, 1, 1, 1, 1],[([4, 2, 2, 2, 2, 1, 1],2),([4, 3, 3, 1, 1, 1, 1],2),([4, 2, 2, 2, 2, 1, 1],4),([4, 3, 3, 1, 1, 1, 1],4),([6, 4, 3, 1],2)])
theorem end14_48_0 : signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],0)=([4, 2, 2, 2, 2, 1, 1],2) := by decide +kernel
theorem end14_48_1 : signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],1)=([4, 3, 3, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_48_2 : signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],2)=([4, 2, 2, 2, 2, 1, 1],4) := by decide +kernel
theorem end14_48_3 : signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],3)=([4, 3, 3, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_48_4 : signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],4)=([6, 4, 3, 1],2) := by decide +kernel
theorem true14_48 : rowTrue false 14 (by simp [good]) row14_48 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([4, 2, 2, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_48_0,end14_48_1,end14_48_2,end14_48_3,end14_48_4,row14_48]
def row14_49 : Row := (1,[3, 3, 3, 2, 1, 1, 1],[([8, 2, 1, 1, 1, 1],3),([4, 4, 2, 1, 1, 1, 1],0),([8, 2, 1, 1, 1, 1],1),([10, 3, 1],1),([10, 2, 2],3)])
theorem end14_49_0 : signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],0)=([8, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_49_1 : signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],1)=([4, 4, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_49_2 : signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],2)=([8, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_49_3 : signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],3)=([10, 3, 1],1) := by decide +kernel
theorem end14_49_4 : signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],4)=([10, 2, 2],3) := by decide +kernel
theorem true14_49 : rowTrue false 14 (by simp [good]) row14_49 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([3, 3, 3, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_49_0,end14_49_1,end14_49_2,end14_49_3,end14_49_4,row14_49]
def row14_50 : Row := (1,[3, 3, 2, 2, 2, 1, 1],[([3, 3, 2, 2, 2, 2],2),([6, 4, 3, 1],3),([3, 3, 2, 2, 2, 2],4),([7, 2, 2, 2, 1],0),([3, 3, 2, 2, 2, 2],0)])
theorem end14_50_0 : signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],0)=([3, 3, 2, 2, 2, 2],2) := by decide +kernel
theorem end14_50_1 : signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],1)=([6, 4, 3, 1],3) := by decide +kernel
theorem end14_50_2 : signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],2)=([3, 3, 2, 2, 2, 2],4) := by decide +kernel
theorem end14_50_3 : signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],3)=([7, 2, 2, 2, 1],0) := by decide +kernel
theorem end14_50_4 : signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],4)=([3, 3, 2, 2, 2, 2],0) := by decide +kernel
theorem true14_50 : rowTrue false 14 (by simp [good]) row14_50 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([3, 3, 2, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_50_0,end14_50_1,end14_50_2,end14_50_3,end14_50_4,row14_50]
#print axioms true14_50
end Logged
