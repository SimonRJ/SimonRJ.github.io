import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_105 : Row := (3,[3, 3, 1, 1, 1, 1, 1, 1, 1, 1],[([12, 1, 1],2),([7, 4, 3],0),([8, 2, 2, 2],0),([8, 3, 2, 1],1),([8, 3, 2, 1],0)])
theorem end14_105_0 : signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],0)=([12, 1, 1],2) := by decide +kernel
theorem end14_105_1 : signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],1)=([7, 4, 3],0) := by decide +kernel
theorem end14_105_2 : signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],2)=([8, 2, 2, 2],0) := by decide +kernel
theorem end14_105_3 : signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],3)=([8, 3, 2, 1],1) := by decide +kernel
theorem end14_105_4 : signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],4)=([8, 3, 2, 1],0) := by decide +kernel
theorem true14_105 : rowTrue false 14 (by simp [good]) row14_105 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_105_0,end14_105_1,end14_105_2,end14_105_3,end14_105_4,row14_105]
def row14_106 : Row := (3,[3, 2, 2, 1, 1, 1, 1, 1, 1, 1],[([3, 2, 2, 2, 1, 1, 1, 1, 1],2),([4, 4, 3, 2, 1],3),([3, 2, 2, 2, 1, 1, 1, 1, 1],4),([4, 4, 3, 2, 1],2),([7, 1, 1, 1, 1, 1, 1, 1],0)])
theorem end14_106_0 : signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],0)=([3, 2, 2, 2, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_106_1 : signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],1)=([4, 4, 3, 2, 1],3) := by decide +kernel
theorem end14_106_2 : signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],2)=([3, 2, 2, 2, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_106_3 : signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],3)=([4, 4, 3, 2, 1],2) := by decide +kernel
theorem end14_106_4 : signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],4)=([7, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_106 : rowTrue false 14 (by simp [good]) row14_106 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_106_0,end14_106_1,end14_106_2,end14_106_3,end14_106_4,row14_106]
def row14_107 : Row := (3,[2, 2, 2, 2, 2, 1, 1, 1, 1],[([2, 2, 2, 2, 2, 2, 1, 1],2),([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([2, 2, 2, 2, 2, 2, 1, 1],4),([2, 2, 2, 2, 2, 2, 1, 1],0),([5, 3, 3, 1, 1, 1],2)])
theorem end14_107_0 : signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],0)=([2, 2, 2, 2, 2, 2, 1, 1],2) := by decide +kernel
theorem end14_107_1 : signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],1)=([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_107_2 : signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],2)=([2, 2, 2, 2, 2, 2, 1, 1],4) := by decide +kernel
theorem end14_107_3 : signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],3)=([2, 2, 2, 2, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_107_4 : signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],4)=([5, 3, 3, 1, 1, 1],2) := by decide +kernel
theorem true14_107 : rowTrue false 14 (by simp [good]) row14_107 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([2, 2, 2, 2, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_107_0,end14_107_1,end14_107_2,end14_107_3,end14_107_4,row14_107]
#print axioms true14_107
end Logged
