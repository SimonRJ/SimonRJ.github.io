import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_96 : Row := (3,[5, 3, 2, 1, 1, 1, 1],[([4, 3, 3, 3, 1],3),([3, 3, 2, 1, 1, 1, 1, 1, 1],3),([4, 3, 3, 3, 1],2),([8, 3, 2, 1],4),([5, 5, 1, 1, 1, 1],1)])
theorem end14_96_0 : signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],0)=([4, 3, 3, 3, 1],3) := by decide +kernel
theorem end14_96_1 : signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],1)=([3, 3, 2, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_96_2 : signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],2)=([4, 3, 3, 3, 1],2) := by decide +kernel
theorem end14_96_3 : signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],3)=([8, 3, 2, 1],4) := by decide +kernel
theorem end14_96_4 : signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],4)=([5, 5, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_96 : rowTrue false 14 (by simp [good]) row14_96 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([5, 3, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_96_0,end14_96_1,end14_96_2,end14_96_3,end14_96_4,row14_96]
def row14_97 : Row := (3,[5, 2, 2, 2, 1, 1, 1],[([5, 5, 1, 1, 1, 1],2),([3, 2, 2, 2, 1, 1, 1, 1, 1],3),([5, 5, 1, 1, 1, 1],4),([8, 2, 2, 2],4),([5, 3, 2, 2, 1, 1],1)])
theorem end14_97_0 : signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],0)=([5, 5, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_97_1 : signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],1)=([3, 2, 2, 2, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_97_2 : signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],2)=([5, 5, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_97_3 : signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],3)=([8, 2, 2, 2],4) := by decide +kernel
theorem end14_97_4 : signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],4)=([5, 3, 2, 2, 1, 1],1) := by decide +kernel
theorem true14_97 : rowTrue false 14 (by simp [good]) row14_97 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([5, 2, 2, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_97_0,end14_97_1,end14_97_2,end14_97_3,end14_97_4,row14_97]
def row14_98 : Row := (3,[4, 4, 3, 1, 1, 1],[([6, 3, 1, 1, 1, 1, 1],2),([5, 5, 1, 1, 1, 1],0),([6, 3, 1, 1, 1, 1, 1],4),([8, 2, 2, 2],1),([5, 2, 2, 2, 2, 1],0)])
theorem end14_98_0 : signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],0)=([6, 3, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_98_1 : signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],1)=([5, 5, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_98_2 : signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],2)=([6, 3, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_98_3 : signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],3)=([8, 2, 2, 2],1) := by decide +kernel
theorem end14_98_4 : signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],4)=([5, 2, 2, 2, 2, 1],0) := by decide +kernel
theorem true14_98 : rowTrue false 14 (by simp [good]) row14_98 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 4, 3, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_98_0,end14_98_1,end14_98_2,end14_98_3,end14_98_4,row14_98]
#print axioms true14_98
end Logged
