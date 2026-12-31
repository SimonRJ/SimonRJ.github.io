import GridMain

namespace OPAC.Grid

-- Each rank residue is reached exactly once in the first p iterates.
theorem once {p n : Nat} (h : Prog p n) (x : Shape) (v : IsPart x)
    (a : x.sum=n) (r : Fin p) :
    let atRank := fun k : Fin p => rankMod p (iterate (forward p n) x k.val)
    ∃ k : Fin p, atRank k=r.val ∧ ∀ j : Fin p, atRank j=r.val → j=k := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,steps,_⟩ := direct h x v a
  have l := (residue (by unfold Prog at h;omega : p=5 ∨ p=7) (x:=x) (n:=n) ⟨v,a⟩).1
  let k : Fin p := ⟨(p+r.val-rankMod p x)%p,Nat.mod_lt _ (by omega)⟩
  have e : rankMod p (iterate (forward p n) x k.val)=r.val := by
    rw [steps]
    dsimp only [k]
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  refine ⟨k,e,?_⟩
  intro j u
  apply Fin.ext
  rw [steps] at u e
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

-- Direct expression of conjugation as reversal on the diagram itself.
theorem mirrorInverse {p n : Nat} (h : Prog p n) (x : Shape) (v : IsPart x)
    (a : x.sum=n) :
    conjugate (forward p n (conjugate x))=backward p n x := by
  obtain ⟨w,_,e,t⟩ := conjugation x v
  obtain ⟨y,z,_,_,_,_,_,_,_,_,q⟩ := direct h _ w (e.trans a)
  rw [t] at q
  obtain ⟨m,_,s,_⟩ := conjugation _ y
  have b := (direct h _ m (s.trans z)).2.2.2.2.2.1
  rw [q] at b
  exact b.symm

-- The complete statement has no restriction on shape or intermediate depth.
theorem ferrers {p n : Nat} (h : Prog p n) :
    Laws p n ∧ ∀ x : Shape, IsPart x → x.sum=n →
      conjugate (forward p n (conjugate x))=backward p n x ∧
      ∀ r : Fin p, ∃ k : Fin p, rankMod p (iterate (forward p n) x k.val)=r.val ∧
        ∀ j : Fin p, rankMod p (iterate (forward p n) x j.val)=r.val → j=k :=
  ⟨direct h,fun x v a => ⟨mirrorInverse h x v a,once h x v a⟩⟩

#print axioms ferrers
end OPAC.Grid
