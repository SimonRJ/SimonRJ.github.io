import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_6 : Row := (1,[8, 1],[([6, 1, 1, 1],0),([3, 2, 1, 1, 1, 1],0),([1, 1, 1, 1, 1, 1, 1, 1, 1],2),([5, 2, 2],0),([5, 2, 2],1)])
theorem end9_6_0 : signedWire false 9 (by simp [good]) 1 ([8, 1],0)=([6, 1, 1, 1],0) := by decide +kernel
theorem end9_6_1 : signedWire false 9 (by simp [good]) 1 ([8, 1],1)=([3, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end9_6_2 : signedWire false 9 (by simp [good]) 1 ([8, 1],2)=([1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_6_3 : signedWire false 9 (by simp [good]) 1 ([8, 1],3)=([5, 2, 2],0) := by decide +kernel
theorem end9_6_4 : signedWire false 9 (by simp [good]) 1 ([8, 1],4)=([5, 2, 2],1) := by decide +kernel
theorem true9_6 : rowTrue false 9 (by simp [good]) row9_6 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([8, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_6_0,end9_6_1,end9_6_2,end9_6_3,end9_6_4,row9_6]
def row9_7 : Row := (1,[5, 2, 1, 1],[([5, 3, 1],3),([3, 2, 1, 1, 1, 1],3),([5, 3, 1],2),([2, 2, 2, 2, 1],3),([3, 2, 1, 1, 1, 1],1)])
theorem end9_7_0 : signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],0)=([5, 3, 1],3) := by decide +kernel
theorem end9_7_1 : signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],1)=([3, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_7_2 : signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],2)=([5, 3, 1],2) := by decide +kernel
theorem end9_7_3 : signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],3)=([2, 2, 2, 2, 1],3) := by decide +kernel
theorem end9_7_4 : signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],4)=([3, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem true9_7 : rowTrue false 9 (by simp [good]) row9_7 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([5, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_7_0,end9_7_1,end9_7_2,end9_7_3,end9_7_4,row9_7]
def row9_8 : Row := (1,[4, 4, 1],[([3, 2, 1, 1, 1, 1],2),([6, 1, 1, 1],1),([3, 2, 1, 1, 1, 1],4),([1, 1, 1, 1, 1, 1, 1, 1, 1],1),([2, 2, 2, 2, 1],1)])
theorem end9_8_0 : signedWire false 9 (by simp [good]) 1 ([4, 4, 1],0)=([3, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_8_1 : signedWire false 9 (by simp [good]) 1 ([4, 4, 1],1)=([6, 1, 1, 1],1) := by decide +kernel
theorem end9_8_2 : signedWire false 9 (by simp [good]) 1 ([4, 4, 1],2)=([3, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_8_3 : signedWire false 9 (by simp [good]) 1 ([4, 4, 1],3)=([1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end9_8_4 : signedWire false 9 (by simp [good]) 1 ([4, 4, 1],4)=([2, 2, 2, 2, 1],1) := by decide +kernel
theorem true9_8 : rowTrue false 9 (by simp [good]) row9_8 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([4, 4, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_8_0,end9_8_1,end9_8_2,end9_8_3,end9_8_4,row9_8]
#print axioms true9_8
end Logged
