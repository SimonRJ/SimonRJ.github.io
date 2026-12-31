import DissectSum
import MixedMock
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Lattice (Q T)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def line (p r N a : Int) := atN N (p*p*T a+2*p*r*a) (sigma a)
def jacobi (p r N : Int) := evalZ (line p r N)
