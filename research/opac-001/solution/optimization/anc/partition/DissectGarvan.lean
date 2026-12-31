import DissectGarvanData
/-!
Garvan's ordinary crank series in the range n ≥ 2 used by the
inequalities. This identifies every coefficient with a partition count.
-/
namespace OPAC.Crank.JZ
noncomputable section

theorem coordinatesPerm (m : Nat) (n : Int) (h : 2≤n) :
    ((coords m n).map Data.rows).Perm
      ((parts n.toNat).filter fun x => decide (crank x=m)) := by
  have nd : ((coords m n).map Data.rows).Nodup := by
    apply List.Pairwise.map _ (R:=fun x y => x.rows ≠ y.rows) (fun _ _ t => t)
    apply List.Pairwise.imp_of_mem _ (coordsND m n)
    intro a b ha hb ne eq
    apply ne
    rw [←(Data.rowsSpec ((coordMem a m n h).mp ha).1).2.1,
        ←(Data.rowsSpec ((coordMem b m n h).mp hb).1).2.1,eq]
  apply (List.perm_ext_iff_of_nodup nd ((OPAC.Tail.ndParts _).filter _)).mpr
  intro x
  rw [List.mem_filter,Port.partsEq,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨d,g,rfl⟩
    obtain ⟨v,s,w⟩ := (coordMem _ m n h).mp g
    obtain ⟨y,b,t⟩ := Data.rowsSpec v
    exact ⟨⟨y,by omega⟩,by rw [←loadCrank,b,w]⟩
  · rintro ⟨⟨v,s⟩,w⟩
    obtain ⟨g,r,t⟩ := Data.encodeSpec v (by omega)
    exact ⟨Data.encode x,(coordMem _ _ _ h).mpr ⟨g,by omega,by rw [loadCrank,w]⟩,r⟩

theorem garvan (m : Nat) (n : Int) (h : 2≤n) : Tail.M n m=F m n := by
  rw [Tail.M,dite_eq_left (show 2≤n.toNat by omega),histogram,
      ←(coordinatesPerm m n h).length_eq,List.length_map,coordSize]

#print axioms garvan
end
end OPAC.Crank.JZ
