import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_84 : Row := (3,[9, 1, 1, 1, 1, 1],[([6, 2, 2, 1, 1, 1, 1],2),([7, 1, 1, 1, 1, 1, 1, 1],3),([12, 1, 1],0),([7, 1, 1, 1, 1, 1, 1, 1],2),([4, 3, 3, 2, 2],1)])
theorem end14_84_0 : signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],0)=([6, 2, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_84_1 : signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],1)=([7, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_84_2 : signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],2)=([12, 1, 1],0) := by decide +kernel
theorem end14_84_3 : signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],3)=([7, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_84_4 : signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],4)=([4, 3, 3, 2, 2],1) := by decide +kernel
theorem true14_84 : rowTrue false 14 (by simp [good]) row14_84 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([9, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_84_0,end14_84_1,end14_84_2,end14_84_3,end14_84_4,row14_84]
def row14_85 : Row := (3,[8, 3, 1, 1, 1],[([8, 3, 2, 1],2),([6, 3, 1, 1, 1, 1, 1],3),([3, 3, 2, 1, 1, 1, 1, 1, 1],2),([8, 4, 1, 1],0),([5, 4, 2, 1, 1, 1],0)])
theorem end14_85_0 : signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],0)=([8, 3, 2, 1],2) := by decide +kernel
theorem end14_85_1 : signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],1)=([6, 3, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_85_2 : signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],2)=([3, 3, 2, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_85_3 : signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],3)=([8, 4, 1, 1],0) := by decide +kernel
theorem end14_85_4 : signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],4)=([5, 4, 2, 1, 1, 1],0) := by decide +kernel
theorem true14_85 : rowTrue false 14 (by simp [good]) row14_85 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([8, 3, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_85_0,end14_85_1,end14_85_2,end14_85_3,end14_85_4,row14_85]
def row14_86 : Row := (3,[8, 2, 2, 1, 1],[([8, 2, 2, 2],2),([6, 2, 2, 1, 1, 1, 1],3),([6, 3, 1, 1, 1, 1, 1],0),([12, 1, 1],4),([4, 4, 2, 2, 2],0)])
theorem end14_86_0 : signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],0)=([8, 2, 2, 2],2) := by decide +kernel
theorem end14_86_1 : signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],1)=([6, 2, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_86_2 : signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],2)=([6, 3, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_86_3 : signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],3)=([12, 1, 1],4) := by decide +kernel
theorem end14_86_4 : signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],4)=([4, 4, 2, 2, 2],0) := by decide +kernel
theorem true14_86 : rowTrue false 14 (by simp [good]) row14_86 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([8, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_86_0,end14_86_1,end14_86_2,end14_86_3,end14_86_4,row14_86]
#print axioms true14_86
end Logged
