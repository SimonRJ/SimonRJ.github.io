import DurfeePF
/-! The polynomial parts of the partial fractions summed over square sizes 1 through 5. -/
namespace OPAC.Durfee.PF

def smoothRaw (i : Nat) (v : Int) : Int :=
  match i with
  | 1 => (((((((504*v - 37044)*v + 1569960)*v - 31421250)*v + 442977444)*v - 2754255798)*v + 12992613900)*v - 12398737050)
  | 2 => (((((((1152*v - 88704)*v + 3648960)*v - 73039680)*v + 920892672)*v - 5468617728)*v + 17789543520)*v - 14357330976)
  | 3 => (((((((972*v - 78246)*v + 3027780)*v - 57553335)*v + 585555642)*v - 2624535837)*v + 2088810990)*v + 5942382993)
  | 4 => (((((((384*v - 32256)*v + 1135680)*v - 18789120)*v + 124717824)*v - 11031552)*v - 2172335200)*v + 2524492416)
  | 5 => (((((((60*v - 5250)*v + 161700)*v - 1903125)*v + 1639890)*v + 102566625)*v - 368213650)*v - 344048125)
  | _ => 0

def smooth (i : Nat) (v : Int) : Int := if v<0 then 0 else smoothRaw i v

end OPAC.Durfee.PF
