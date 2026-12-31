import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_63 : Row := (2,[6, 5, 2, 1],[([4, 4, 3, 1, 1, 1],2),([6, 4, 4],2),([7, 4, 2, 1],1),([6, 4, 4],4),([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],1)])
theorem end14_63_0 : signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],0)=([4, 4, 3, 1, 1, 1],2) := by decide +kernel
theorem end14_63_1 : signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],1)=([6, 4, 4],2) := by decide +kernel
theorem end14_63_2 : signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],2)=([7, 4, 2, 1],1) := by decide +kernel
theorem end14_63_3 : signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],3)=([6, 4, 4],4) := by decide +kernel
theorem end14_63_4 : signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],4)=([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_63 : rowTrue false 14 (by simp [good]) row14_63 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 5, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_63_0,end14_63_1,end14_63_2,end14_63_3,end14_63_4,row14_63]
def row14_64 : Row := (2,[6, 4, 3, 1],[([8, 3, 1, 1, 1],1),([4, 4, 3, 1, 1, 1],3),([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],1),([4, 4, 2, 2, 1, 1],0),([4, 3, 3, 2, 1, 1],0)])
theorem end14_64_0 : signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],0)=([8, 3, 1, 1, 1],1) := by decide +kernel
theorem end14_64_1 : signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],1)=([4, 4, 3, 1, 1, 1],3) := by decide +kernel
theorem end14_64_2 : signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],2)=([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_64_3 : signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],3)=([4, 4, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_64_4 : signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],4)=([4, 3, 3, 2, 1, 1],0) := by decide +kernel
theorem true14_64 : rowTrue false 14 (by simp [good]) row14_64 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 4, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_64_0,end14_64_1,end14_64_2,end14_64_3,end14_64_4,row14_64]
def row14_65 : Row := (2,[6, 4, 2, 2],[([8, 3, 1, 1, 1],3),([4, 4, 2, 2, 1, 1],3),([5, 4, 1, 1, 1, 1, 1],2),([6, 6, 2],2),([4, 4, 3, 1, 1, 1],1)])
theorem end14_65_0 : signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],0)=([8, 3, 1, 1, 1],3) := by decide +kernel
theorem end14_65_1 : signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],1)=([4, 4, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_65_2 : signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],2)=([5, 4, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_65_3 : signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],3)=([6, 6, 2],2) := by decide +kernel
theorem end14_65_4 : signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],4)=([4, 4, 3, 1, 1, 1],1) := by decide +kernel
theorem true14_65 : rowTrue false 14 (by simp [good]) row14_65 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 4, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_65_0,end14_65_1,end14_65_2,end14_65_3,end14_65_4,row14_65]
#print axioms true14_65
end Logged
