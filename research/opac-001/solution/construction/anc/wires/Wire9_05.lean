import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_15 : Row := (2,[3, 2, 1, 1, 1, 1],[([6, 2, 1],2),([5, 4],0),([6, 2, 1],4),([9],1),([6, 2, 1],0)])
theorem end9_15_0 : signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],0)=([6, 2, 1],2) := by decide +kernel
theorem end9_15_1 : signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],1)=([5, 4],0) := by decide +kernel
theorem end9_15_2 : signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],2)=([6, 2, 1],4) := by decide +kernel
theorem end9_15_3 : signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],3)=([9],1) := by decide +kernel
theorem end9_15_4 : signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],4)=([6, 2, 1],0) := by decide +kernel
theorem true9_15 : rowTrue false 9 (by simp [good]) row9_15 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_15_0,end9_15_1,end9_15_2,end9_15_3,end9_15_4,row9_15]
def row9_16 : Row := (2,[2, 2, 2, 2, 1],[([5, 4],2),([5, 4],3),([5, 4],4),([3, 2, 2, 1, 1],0),([3, 3, 1, 1, 1],2)])
theorem end9_16_0 : signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],0)=([5, 4],2) := by decide +kernel
theorem end9_16_1 : signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],1)=([5, 4],3) := by decide +kernel
theorem end9_16_2 : signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],2)=([5, 4],4) := by decide +kernel
theorem end9_16_3 : signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],3)=([3, 2, 2, 1, 1],0) := by decide +kernel
theorem end9_16_4 : signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],4)=([3, 3, 1, 1, 1],2) := by decide +kernel
theorem true9_16 : rowTrue false 9 (by simp [good]) row9_16 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([2, 2, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_16_0,end9_16_1,end9_16_2,end9_16_3,end9_16_4,row9_16]
def row9_17 : Row := (2,[1, 1, 1, 1, 1, 1, 1, 1, 1],[([9],0),([9],3),([4, 1, 1, 1, 1, 1],0),([6, 2, 1],1),([9],2)])
theorem end9_17_0 : signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([9],0) := by decide +kernel
theorem end9_17_1 : signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([9],3) := by decide +kernel
theorem end9_17_2 : signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([4, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end9_17_3 : signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([6, 2, 1],1) := by decide +kernel
theorem end9_17_4 : signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([9],2) := by decide +kernel
theorem true9_17 : rowTrue false 9 (by simp [good]) row9_17 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_17_0,end9_17_1,end9_17_2,end9_17_3,end9_17_4,row9_17]
#print axioms true9_17
end Logged
