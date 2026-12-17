import GroupedAlgorithm
import Fives
#eval (List.range 12).map (fun k => Valley.groupedRaw 9 (fun r => if r = 5 then 2 else 0) k)
#eval (List.range 6).map (fun x => FiveLocal.kernel 2 (x:ℤ))
#eval (List.range 15).map (fun k => Valley.groupedRaw 14 (fun r => if r = 5 then 3 else 0) k)
#eval (List.range 8).map (fun x => FiveLocal.kernel 3 (x:ℤ))
