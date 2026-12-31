import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_42 : Row := (1,[5, 4, 4, 1],[([7, 4, 1, 1, 1],3),([8, 2, 1, 1, 1, 1],0),([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([6, 6, 1, 1],0),([6, 4, 2, 2],1)])
theorem end14_42_0 : signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],0)=([7, 4, 1, 1, 1],3) := by decide +kernel
theorem end14_42_1 : signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],1)=([8, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_42_2 : signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],2)=([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_42_3 : signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],3)=([6, 6, 1, 1],0) := by decide +kernel
theorem end14_42_4 : signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],4)=([6, 4, 2, 2],1) := by decide +kernel
theorem true14_42 : rowTrue false 14 (by simp [good]) row14_42 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 4, 4, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_42_0,end14_42_1,end14_42_2,end14_42_3,end14_42_4,row14_42]
def row14_43 : Row := (1,[5, 4, 3, 2],[([7, 3, 2, 1, 1],3),([10, 3, 1],3),([3, 3, 3, 3, 1, 1],0),([4, 3, 2, 2, 1, 1, 1],0),([4, 4, 2, 1, 1, 1, 1],1)])
theorem end14_43_0 : signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],0)=([7, 3, 2, 1, 1],3) := by decide +kernel
theorem end14_43_1 : signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],1)=([10, 3, 1],3) := by decide +kernel
theorem end14_43_2 : signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],2)=([3, 3, 3, 3, 1, 1],0) := by decide +kernel
theorem end14_43_3 : signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],3)=([4, 3, 2, 2, 1, 1, 1],0) := by decide +kernel
theorem end14_43_4 : signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],4)=([4, 4, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_43 : rowTrue false 14 (by simp [good]) row14_43 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 4, 3, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_43_0,end14_43_1,end14_43_2,end14_43_3,end14_43_4,row14_43]
def row14_44 : Row := (1,[5, 3, 3, 3],[([3, 3, 2, 2, 2, 2],3),([3, 3, 3, 3, 1, 1],3),([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],4),([6, 4, 3, 1],4)])
theorem end14_44_0 : signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],0)=([3, 3, 2, 2, 2, 2],3) := by decide +kernel
theorem end14_44_1 : signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],1)=([3, 3, 3, 3, 1, 1],3) := by decide +kernel
theorem end14_44_2 : signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],2)=([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_44_3 : signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],3)=([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_44_4 : signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],4)=([6, 4, 3, 1],4) := by decide +kernel
theorem true14_44 : rowTrue false 14 (by simp [good]) row14_44 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 3, 3, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_44_0,end14_44_1,end14_44_2,end14_44_3,end14_44_4,row14_44]
#print axioms true14_44
end Logged
