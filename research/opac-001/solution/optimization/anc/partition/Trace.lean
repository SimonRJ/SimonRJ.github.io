import Main
open OPAC OPAC.Port
def steps : Nat → (Mark ⊕ EndPt) → IO Unit
| 0,_ => throw (IO.userError "expand bound")
| j+1,t => do
   match (jointEnds false 10 1).run t with
   | .inl m => IO.println s!"Finish {repr m}"
   | .inr e =>
     let y := (endMatch false 4 1 (by simp [good])).run e
     IO.println s!"{repr e} => {repr y}"
     steps j (.inr y)
#eval steps 20 (.inl ((-1,[2,2]),0))
