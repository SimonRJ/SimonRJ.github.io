import TailSmall

/-! Exact triples (size, self-conjugate count, central quotient
coefficient) for all twelve progression entries below 39. -/
namespace OPAC.Tail
def triple (p N : Nat) := (N,s N,centred N p 0)
def shortTriple (p N : Nat) := (N,sNum N,cNum N p 0)

theorem shortEq (p N : Nat) (hp : p=5 ∨ p=7) (h : 4≤N) :
    triple p N=shortTriple p N := by
  rw [triple,shortTriple,cNumSpec _ _ _ hp h,sNumSpec]
  rfl

theorem fiveTriples :
    (List.range 7).map (fun k => triple 5 (5*k+4)) =
      [(4,1,1),(9,2,2),(14,3,3),(19,6,10),(24,11,21),(29,17,63),(34,26,138)] := by
  rw [List.map_congr_left (g:=fun k => shortTriple 5 (5*k+4))
    (fun k _ => shortEq _ _ (by omega) (by omega))]
  decide +kernel

theorem sevenTriples :
    (List.range 5).map (fun k => triple 7 (7*k+5)) =
      [(5,1,1),(12,3,3),(19,6,6),(26,12,28),(33,25,85)] := by
  rw [List.map_congr_left (g:=fun k => shortTriple 7 (7*k+5))
    (fun k _ => shortEq _ _ (by omega) (by omega))]
  decide +kernel

#print axioms fiveTriples
#print axioms sevenTriples
end OPAC.Tail
