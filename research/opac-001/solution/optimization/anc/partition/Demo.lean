import Main
open OPAC OPAC.Port
-- Behavioural checks alone. The main theorem has no dependency on this module.
def roundTrip (s : Bool) (n : Nat) (r : Int) (h : good s n) (x : Shape) (j : Nat) :=
  let f := point s n r h
  let y := f (x,j)
  ((x,j),y,f y == (x,j))
#eval (List.range 5).map (roundTrip false 4 0 (by simp [good]) [2,2])
#eval (List.range 14).map (roundTrip true 5 0 (by simp [good]) [3,1,1])
#eval roundTrip false 9 0 (by simp [good]) [7,2] 0
#eval turn5 0 [2,2]
#eval turn7 0 [3,1,1]
