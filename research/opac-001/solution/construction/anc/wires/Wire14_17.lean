import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_51 : Row := (1,[3, 2, 2, 2, 2, 2, 1],[([3, 3, 3, 3, 1, 1],2),([3, 3, 3, 2, 2, 1],2),([3, 3, 3, 3, 1, 1],4),([3, 3, 3, 2, 2, 1],4),([6, 1, 1, 1, 1, 1, 1, 1, 1],2)])
theorem end14_51_0 : signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],0)=([3, 3, 3, 3, 1, 1],2) := by decide +kernel
theorem end14_51_1 : signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],1)=([3, 3, 3, 2, 2, 1],2) := by decide +kernel
theorem end14_51_2 : signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],2)=([3, 3, 3, 3, 1, 1],4) := by decide +kernel
theorem end14_51_3 : signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],3)=([3, 3, 3, 2, 2, 1],4) := by decide +kernel
theorem end14_51_4 : signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],4)=([6, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_51 : rowTrue false 14 (by simp [good]) row14_51 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([3, 2, 2, 2, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_51_0,end14_51_1,end14_51_2,end14_51_3,end14_51_4,row14_51]
def row14_52 : Row := (1,[3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([4, 4, 2, 1, 1, 1, 1],2),([3, 3, 3, 2, 2, 1],3),([6, 1, 1, 1, 1, 1, 1, 1, 1],4),([6, 4, 2, 2],4),([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)])
theorem end14_52_0 : signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([4, 4, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_52_1 : signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([3, 3, 3, 2, 2, 1],3) := by decide +kernel
theorem end14_52_2 : signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([6, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_52_3 : signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([6, 4, 2, 2],4) := by decide +kernel
theorem end14_52_4 : signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_52 : rowTrue false 14 (by simp [good]) row14_52 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_52_0,end14_52_1,end14_52_2,end14_52_3,end14_52_4,row14_52]
def row14_53 : Row := (1,[2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],[([11, 1, 1, 1],2),([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([5, 3, 1, 1, 1, 1, 1, 1],0),([4, 4, 2, 1, 1, 1, 1],4),([10, 3, 1],0)])
theorem end14_53_0 : signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],0)=([11, 1, 1, 1],2) := by decide +kernel
theorem end14_53_1 : signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],1)=([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_53_2 : signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],2)=([5, 3, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_53_3 : signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],3)=([4, 4, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_53_4 : signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],4)=([10, 3, 1],0) := by decide +kernel
theorem true14_53 : rowTrue false 14 (by simp [good]) row14_53 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_53_0,end14_53_1,end14_53_2,end14_53_3,end14_53_4,row14_53]
#print axioms true14_53
end Logged
