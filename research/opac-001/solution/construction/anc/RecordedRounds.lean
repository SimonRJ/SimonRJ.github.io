import RoundData
namespace Logged
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
def follow (f w : Nat) : Nat → Nat → Nat
| 0,_ => 65534
| n+1,y =>
  let x := at16 w (y/5)
  if x=65535 then y else follow f w n (at16 f (5*x+y%5))
def validate (f w g k : Nat) :=
  let xs := List.range 315
  let proposal := fun x => at16 f (5*x)
  (xs.filter (fun y => at16 w y != 65535)).length==k &&
  xs.all (fun y => let u := at16 w y
    u==65535 || (u<315 && proposal u / 5==y)) &&
  xs.all (fun x =>
    let y := proposal x
    let u := at16 w (y/5)
    (y==65535 || (y<1575 && u<315 && proposal u ≤ y)) &&
    (List.range 5).all (fun j =>
      let a := at16 f (5*x+j)
      let b := at16 g (5*x+j)
      if y=65535 then a==65535 && b==65535
      else if x=u then b==65535
      else b<1575 && b==follow f w 21 a))
theorem round1 : validate tab24.f win0 net1 231=true := by decide +kernel
theorem round2 : validate net1 win1 net2 55=true := by decide +kernel
theorem round3 : validate net2 win2 net3 19=true := by decide +kernel
theorem round4 : validate net3 win3 net4 7=true := by decide +kernel
theorem round5 : validate net4 win4 net5 2=true := by decide +kernel
theorem round6 : validate net5 win5 net6 1=true := by decide +kernel
theorem finished : (List.range 1575).all (fun j => at16 net6 j==65535)=true := by decide +kernel
#print axioms round1
end Logged
