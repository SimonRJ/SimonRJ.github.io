import Boundary
import Paths
import DP
namespace OPAC.Grid
def transport (p n : Nat) (r t : Int) (x : Shape) : Shape :=
  decode n (send (tableCap p n r) (tableCap p n t) (2*n+1) (encode n x))
end OPAC.Grid
