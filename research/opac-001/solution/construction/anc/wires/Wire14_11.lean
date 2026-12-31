import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_33 : Row := (1,[7, 3, 1, 1, 1, 1],[([7, 4, 1, 1, 1],2),([5, 3, 1, 1, 1, 1, 1, 1],3),([10, 2, 2],0),([10, 3, 1],4),([7, 4, 1, 1, 1],0)])
theorem end14_33_0 : signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],0)=([7, 4, 1, 1, 1],2) := by decide +kernel
theorem end14_33_1 : signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],1)=([5, 3, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_33_2 : signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],2)=([10, 2, 2],0) := by decide +kernel
theorem end14_33_3 : signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],3)=([10, 3, 1],4) := by decide +kernel
theorem end14_33_4 : signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],4)=([7, 4, 1, 1, 1],0) := by decide +kernel
theorem true14_33 : rowTrue false 14 (by simp [good]) row14_33 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([7, 3, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_33_0,end14_33_1,end14_33_2,end14_33_3,end14_33_4,row14_33]
def row14_34 : Row := (1,[7, 2, 2, 1, 1, 1],[([6, 5, 2, 1],3),([5, 2, 2, 1, 1, 1, 1, 1],3),([6, 5, 2, 1],0),([10, 2, 2],4),([3, 3, 3, 2, 2, 1],0)])
theorem end14_34_0 : signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],0)=([6, 5, 2, 1],3) := by decide +kernel
theorem end14_34_1 : signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],1)=([5, 2, 2, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_34_2 : signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],2)=([6, 5, 2, 1],0) := by decide +kernel
theorem end14_34_3 : signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],3)=([10, 2, 2],4) := by decide +kernel
theorem end14_34_4 : signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],4)=([3, 3, 3, 2, 2, 1],0) := by decide +kernel
theorem true14_34 : rowTrue false 14 (by simp [good]) row14_34 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([7, 2, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_34_0,end14_34_1,end14_34_2,end14_34_3,end14_34_4,row14_34]
def row14_35 : Row := (1,[6, 5, 1, 1, 1],[([5, 5, 4],4),([7, 3, 2, 1, 1],2),([4, 2, 2, 2, 2, 1, 1],1),([7, 3, 2, 1, 1],4),([7, 3, 2, 1, 1],1)])
theorem end14_35_0 : signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],0)=([5, 5, 4],4) := by decide +kernel
theorem end14_35_1 : signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],1)=([7, 3, 2, 1, 1],2) := by decide +kernel
theorem end14_35_2 : signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],2)=([4, 2, 2, 2, 2, 1, 1],1) := by decide +kernel
theorem end14_35_3 : signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],3)=([7, 3, 2, 1, 1],4) := by decide +kernel
theorem end14_35_4 : signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],4)=([7, 3, 2, 1, 1],1) := by decide +kernel
theorem true14_35 : rowTrue false 14 (by simp [good]) row14_35 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([6, 5, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_35_0,end14_35_1,end14_35_2,end14_35_3,end14_35_4,row14_35]
#print axioms true14_35
end Logged
