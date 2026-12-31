import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_18 : Row := (3,[9],[([2, 1, 1, 1, 1, 1, 1, 1],2),([6, 3],3),([2, 1, 1, 1, 1, 1, 1, 1],4),([2, 1, 1, 1, 1, 1, 1, 1],1),([4, 2, 1, 1, 1],0)])
theorem end9_18_0 : signedWire false 9 (by simp [good]) 3 ([9],0)=([2, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_18_1 : signedWire false 9 (by simp [good]) 3 ([9],1)=([6, 3],3) := by decide +kernel
theorem end9_18_2 : signedWire false 9 (by simp [good]) 3 ([9],2)=([2, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_18_3 : signedWire false 9 (by simp [good]) 3 ([9],3)=([2, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end9_18_4 : signedWire false 9 (by simp [good]) 3 ([9],4)=([4, 2, 1, 1, 1],0) := by decide +kernel
theorem true9_18 : rowTrue false 9 (by simp [good]) row9_18 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([9],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_18_0,end9_18_1,end9_18_2,end9_18_3,end9_18_4,row9_18]
def row9_19 : Row := (3,[6, 2, 1],[([4, 2, 1, 1, 1],2),([4, 2, 1, 1, 1],3),([4, 2, 1, 1, 1],4),([3, 3, 2, 1],4),([3, 3, 2, 1],1)])
theorem end9_19_0 : signedWire false 9 (by simp [good]) 3 ([6, 2, 1],0)=([4, 2, 1, 1, 1],2) := by decide +kernel
theorem end9_19_1 : signedWire false 9 (by simp [good]) 3 ([6, 2, 1],1)=([4, 2, 1, 1, 1],3) := by decide +kernel
theorem end9_19_2 : signedWire false 9 (by simp [good]) 3 ([6, 2, 1],2)=([4, 2, 1, 1, 1],4) := by decide +kernel
theorem end9_19_3 : signedWire false 9 (by simp [good]) 3 ([6, 2, 1],3)=([3, 3, 2, 1],4) := by decide +kernel
theorem end9_19_4 : signedWire false 9 (by simp [good]) 3 ([6, 2, 1],4)=([3, 3, 2, 1],1) := by decide +kernel
theorem true9_19 : rowTrue false 9 (by simp [good]) row9_19 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([6, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_19_0,end9_19_1,end9_19_2,end9_19_3,end9_19_4,row9_19]
def row9_20 : Row := (3,[5, 4],[([6, 3],2),([4, 2, 1, 1, 1],1),([6, 3],4),([3, 2, 2, 2],1),([6, 3],0)])
theorem end9_20_0 : signedWire false 9 (by simp [good]) 3 ([5, 4],0)=([6, 3],2) := by decide +kernel
theorem end9_20_1 : signedWire false 9 (by simp [good]) 3 ([5, 4],1)=([4, 2, 1, 1, 1],1) := by decide +kernel
theorem end9_20_2 : signedWire false 9 (by simp [good]) 3 ([5, 4],2)=([6, 3],4) := by decide +kernel
theorem end9_20_3 : signedWire false 9 (by simp [good]) 3 ([5, 4],3)=([3, 2, 2, 2],1) := by decide +kernel
theorem end9_20_4 : signedWire false 9 (by simp [good]) 3 ([5, 4],4)=([6, 3],0) := by decide +kernel
theorem true9_20 : rowTrue false 9 (by simp [good]) row9_20 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([5, 4],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_20_0,end9_20_1,end9_20_2,end9_20_3,end9_20_4,row9_20]
#print axioms true9_20
end Logged
