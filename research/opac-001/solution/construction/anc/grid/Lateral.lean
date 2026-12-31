import Cross
namespace OPAC.Port
set_option maxHeartbeats 1400000
theorem symmetric (N a b : Int) (q : Bool) (g : geo N (q,a,b)) :
    geo N (q,b,a) ∧ sign (q,b,a)=sign (q,a,b) := by
  cases q <;> simp [geo,Cell.rawP,sign,Cell.rawC,Tiles.parity,Tiles.definite,Tiles.cone,
    Lattice.D,Lattice.Q] at * <;> grind

instance (N : Int) (g : G) : Decidable (geo N g) := by
  rcases g with ⟨q,i,j⟩;cases q <;> simp [geo,Cell.rawP] <;> infer_instance
end OPAC.Port
