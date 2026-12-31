import GridMain
open OPAC OPAC.Grid

def roundExample (p : Nat) (x : Shape) :=
  let f := forward p x.sum
  let b := backward p x.sum
  let A := (List.range p).map (fun k => iterate f x k)
  (A.map (fun y => (y,rank y,rankMod p y)),
   A.all (fun y=>y.sum==x.sum && b (f y)==y && f (b y)==y &&
     f (conjugate (f y))==conjugate y), iterate f x p==x)

#eval roundExample 5 [7,2]
#eval roundExample 7 [4,4,4]
#eval roundExample 5 [8,7,7,7]
#eval roundExample 7 [9,8,8,8]
#eval roundExample 5 (List.replicate 9 11)
#eval roundExample 7 (List.replicate 10 11)
