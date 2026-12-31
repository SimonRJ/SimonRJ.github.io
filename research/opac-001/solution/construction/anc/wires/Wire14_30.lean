import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_90 : Row := (3,[7, 3, 2, 2],[([11, 3],1),([5, 3, 2, 2, 1, 1],3),([2, 2, 2, 2, 2, 2, 1, 1],1),([4, 3, 3, 2, 2],2),([4, 4, 3, 2, 1],4)])
theorem end14_90_0 : signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],0)=([11, 3],1) := by decide +kernel
theorem end14_90_1 : signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],1)=([5, 3, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_90_2 : signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],2)=([2, 2, 2, 2, 2, 2, 1, 1],1) := by decide +kernel
theorem end14_90_3 : signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],3)=([4, 3, 3, 2, 2],2) := by decide +kernel
theorem end14_90_4 : signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],4)=([4, 4, 3, 2, 1],4) := by decide +kernel
theorem true14_90 : rowTrue false 14 (by simp [good]) row14_90 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([7, 3, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_90_0,end14_90_1,end14_90_2,end14_90_3,end14_90_4,row14_90]
def row14_91 : Row := (3,[6, 6, 2],[([7, 5, 2],2),([9, 2, 1, 1, 1],0),([7, 5, 2],4),([7, 1, 1, 1, 1, 1, 1, 1],1),([4, 3, 3, 2, 2],4)])
theorem end14_91_0 : signedWire false 14 (by simp [good]) 3 ([6, 6, 2],0)=([7, 5, 2],2) := by decide +kernel
theorem end14_91_1 : signedWire false 14 (by simp [good]) 3 ([6, 6, 2],1)=([9, 2, 1, 1, 1],0) := by decide +kernel
theorem end14_91_2 : signedWire false 14 (by simp [good]) 3 ([6, 6, 2],2)=([7, 5, 2],4) := by decide +kernel
theorem end14_91_3 : signedWire false 14 (by simp [good]) 3 ([6, 6, 2],3)=([7, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_91_4 : signedWire false 14 (by simp [good]) 3 ([6, 6, 2],4)=([4, 3, 3, 2, 2],4) := by decide +kernel
theorem true14_91 : rowTrue false 14 (by simp [good]) row14_91 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([6, 6, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_91_0,end14_91_1,end14_91_2,end14_91_3,end14_91_4,row14_91]
def row14_92 : Row := (3,[6, 5, 3],[([7, 4, 3],3),([12, 1, 1],3),([5, 2, 2, 2, 2, 1],1),([7, 1, 1, 1, 1, 1, 1, 1],4),([5, 3, 3, 1, 1, 1],1)])
theorem end14_92_0 : signedWire false 14 (by simp [good]) 3 ([6, 5, 3],0)=([7, 4, 3],3) := by decide +kernel
theorem end14_92_1 : signedWire false 14 (by simp [good]) 3 ([6, 5, 3],1)=([12, 1, 1],3) := by decide +kernel
theorem end14_92_2 : signedWire false 14 (by simp [good]) 3 ([6, 5, 3],2)=([5, 2, 2, 2, 2, 1],1) := by decide +kernel
theorem end14_92_3 : signedWire false 14 (by simp [good]) 3 ([6, 5, 3],3)=([7, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_92_4 : signedWire false 14 (by simp [good]) 3 ([6, 5, 3],4)=([5, 3, 3, 1, 1, 1],1) := by decide +kernel
theorem true14_92 : rowTrue false 14 (by simp [good]) row14_92 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([6, 5, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_92_0,end14_92_1,end14_92_2,end14_92_3,end14_92_4,row14_92]
#print axioms true14_92
end Logged
