import AccessData
namespace Logged
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def reports (p k data m hundredths : Nat) :=
  let xs := (List.range (p*k)).map (at16 data)
  (xs.filter (· < m)).length*2<p*k &&
  (xs.filter (m < ·)).length*2<p*k &&
  xs.all (fun a => 0<a && a≤k) && xs.contains k &&
  (20000*m+k)/(2*k)==hundredths
theorem access4_0 : reports 5 1 log4_0 1 10000=true := by decide +kernel
theorem access4_1 : reports 5 1 log4_1 1 10000=true := by decide +kernel
theorem access4_2 : reports 5 1 log4_2 1 10000=true := by decide +kernel
theorem access5_0 : reports 7 1 log5_0 1 10000=true := by decide +kernel
theorem access5_1 : reports 7 1 log5_1 1 10000=true := by decide +kernel
theorem access5_2 : reports 7 1 log5_2 1 10000=true := by decide +kernel
theorem access9_0 : reports 5 6 log9_0 2 3333=true := by decide +kernel
theorem access9_1 : reports 5 6 log9_1 1 1667=true := by decide +kernel
theorem access9_2 : reports 5 6 log9_2 1 1667=true := by decide +kernel
theorem access14_0 : reports 5 27 log14_0 3 1111=true := by decide +kernel
theorem access14_1 : reports 5 27 log14_1 1 370=true := by decide +kernel
theorem access14_2 : reports 5 27 log14_2 2 741=true := by decide +kernel
theorem access19_0 : reports 5 98 log19_0 3 306=true := by decide +kernel
theorem access19_1 : reports 5 98 log19_1 1 102=true := by decide +kernel
theorem access19_2 : reports 5 98 log19_2 2 204=true := by decide +kernel
theorem access24_0 : reports 5 315 log24_0 3 95=true := by decide +kernel
theorem access24_1 : reports 5 315 log24_1 1 32=true := by decide +kernel
theorem access24_2 : reports 5 315 log24_2 2 63=true := by decide +kernel
#print axioms access24_2
end Logged
