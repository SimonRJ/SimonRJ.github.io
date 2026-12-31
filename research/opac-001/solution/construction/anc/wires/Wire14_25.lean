import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_75 : Row := (2,[3, 3, 3, 3, 1, 1],[([4, 2, 2, 2, 2, 2],3),([4, 3, 3, 2, 1, 1],2),([4, 2, 2, 2, 2, 2],0),([4, 3, 3, 2, 1, 1],4),([6, 5, 3],1)])
theorem end14_75_0 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],0)=([4, 2, 2, 2, 2, 2],3) := by decide +kernel
theorem end14_75_1 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],1)=([4, 3, 3, 2, 1, 1],2) := by decide +kernel
theorem end14_75_2 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],2)=([4, 2, 2, 2, 2, 2],0) := by decide +kernel
theorem end14_75_3 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],3)=([4, 3, 3, 2, 1, 1],4) := by decide +kernel
theorem end14_75_4 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],4)=([6, 5, 3],1) := by decide +kernel
theorem true14_75 : rowTrue false 14 (by simp [good]) row14_75 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 3, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_75_0,end14_75_1,end14_75_2,end14_75_3,end14_75_4,row14_75]
def row14_76 : Row := (2,[3, 3, 3, 2, 2, 1],[([4, 4, 2, 2, 1, 1],2),([4, 4, 3, 1, 1, 1],4),([2, 2, 2, 2, 2, 1, 1, 1, 1],0),([6, 5, 3],0),([8, 2, 2, 1, 1],1)])
theorem end14_76_0 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],0)=([4, 4, 2, 2, 1, 1],2) := by decide +kernel
theorem end14_76_1 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],1)=([4, 4, 3, 1, 1, 1],4) := by decide +kernel
theorem end14_76_2 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],2)=([2, 2, 2, 2, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_76_3 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],3)=([6, 5, 3],0) := by decide +kernel
theorem end14_76_4 : signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],4)=([8, 2, 2, 1, 1],1) := by decide +kernel
theorem true14_76 : rowTrue false 14 (by simp [good]) row14_76 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([3, 3, 3, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_76_0,end14_76_1,end14_76_2,end14_76_3,end14_76_4,row14_76]
def row14_77 : Row := (2,[3, 3, 2, 2, 2, 2],[([3, 3, 3, 3, 2],2),([5, 2, 2, 2, 1, 1, 1],2),([3, 3, 3, 3, 2],4),([5, 2, 2, 2, 1, 1, 1],4),([4, 4, 3, 1, 1, 1],0)])
theorem end14_77_0 : signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],0)=([3, 3, 3, 3, 2],2) := by decide +kernel
theorem end14_77_1 : signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],1)=([5, 2, 2, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_77_2 : signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],2)=([3, 3, 3, 3, 2],4) := by decide +kernel
theorem end14_77_3 : signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],3)=([5, 2, 2, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_77_4 : signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],4)=([4, 4, 3, 1, 1, 1],0) := by decide +kernel
theorem true14_77 : rowTrue false 14 (by simp [good]) row14_77 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([3, 3, 2, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_77_0,end14_77_1,end14_77_2,end14_77_3,end14_77_4,row14_77]
#print axioms true14_77
end Logged
