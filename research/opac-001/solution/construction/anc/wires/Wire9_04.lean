import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_12 : Row := (2,[6, 1, 1, 1],[([4, 1, 1, 1, 1, 1],2),([4, 1, 1, 1, 1, 1],3),([4, 1, 1, 1, 1, 1],4),([9],4),([3, 3, 1, 1, 1],4)])
theorem end9_12_0 : signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],0)=([4, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_12_1 : signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],1)=([4, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_12_2 : signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],2)=([4, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_12_3 : signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],3)=([9],4) := by decide +kernel
theorem end9_12_4 : signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],4)=([3, 3, 1, 1, 1],4) := by decide +kernel
theorem true9_12 : rowTrue false 9 (by simp [good]) row9_12 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([6, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_12_0,end9_12_1,end9_12_2,end9_12_3,end9_12_4,row9_12]
def row9_13 : Row := (2,[5, 3, 1],[([3, 2, 2, 1, 1],1),([3, 3, 1, 1, 1],3),([3, 3, 1, 1, 1],0),([3, 2, 2, 1, 1],4),([5, 4],1)])
theorem end9_13_0 : signedWire false 9 (by simp [good]) 2 ([5, 3, 1],0)=([3, 2, 2, 1, 1],1) := by decide +kernel
theorem end9_13_1 : signedWire false 9 (by simp [good]) 2 ([5, 3, 1],1)=([3, 3, 1, 1, 1],3) := by decide +kernel
theorem end9_13_2 : signedWire false 9 (by simp [good]) 2 ([5, 3, 1],2)=([3, 3, 1, 1, 1],0) := by decide +kernel
theorem end9_13_3 : signedWire false 9 (by simp [good]) 2 ([5, 3, 1],3)=([3, 2, 2, 1, 1],4) := by decide +kernel
theorem end9_13_4 : signedWire false 9 (by simp [good]) 2 ([5, 3, 1],4)=([5, 4],1) := by decide +kernel
theorem true9_13 : rowTrue false 9 (by simp [good]) row9_13 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([5, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_13_0,end9_13_1,end9_13_2,end9_13_3,end9_13_4,row9_13]
def row9_14 : Row := (2,[5, 2, 2],[([6, 2, 1],3),([3, 2, 2, 1, 1],3),([3, 2, 2, 1, 1],2),([4, 1, 1, 1, 1, 1],1),([3, 3, 1, 1, 1],1)])
theorem end9_14_0 : signedWire false 9 (by simp [good]) 2 ([5, 2, 2],0)=([6, 2, 1],3) := by decide +kernel
theorem end9_14_1 : signedWire false 9 (by simp [good]) 2 ([5, 2, 2],1)=([3, 2, 2, 1, 1],3) := by decide +kernel
theorem end9_14_2 : signedWire false 9 (by simp [good]) 2 ([5, 2, 2],2)=([3, 2, 2, 1, 1],2) := by decide +kernel
theorem end9_14_3 : signedWire false 9 (by simp [good]) 2 ([5, 2, 2],3)=([4, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end9_14_4 : signedWire false 9 (by simp [good]) 2 ([5, 2, 2],4)=([3, 3, 1, 1, 1],1) := by decide +kernel
theorem true9_14 : rowTrue false 9 (by simp [good]) row9_14 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([5, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_14_0,end9_14_1,end9_14_2,end9_14_3,end9_14_4,row9_14]
#print axioms true9_14
end Logged
