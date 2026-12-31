import TailCounts

/-! Common tail bound for the rank and crank arguments.
P counts all partition shapes, s counts fixed points of conjugation.
All weights are natural numbers, with the hypothesis on t cleared of
denominators. The second difference is taken in the integers. -/
namespace OPAC.Tail

theorem strict {N t : Nat} (hi : 16000≤N) (lo : N≤2*t+24) :
    s N < (targets t).length := by
  have g (x : Shape) (v : x∈self N) :
      encode t x∈targets t ∧ 28≤width (encode t x) ∧ unpack N (encode t x)=x := by
    obtain ⟨a,b,c⟩ := memSelf.mp v
    obtain ⟨u,w,z⟩ := injection hi lo x a c b
    exact ⟨memTargets.mpr u,w,z⟩
  have m := missedSpec t (by omega)
  have d : ((self N).map (encode t)).Nodup := by
    apply ndMap (ndSelf N)
    intro x hx y hy e
    have u := (g x hx).2.2
    rw [e,(g y hy).2.2] at u
    exact u.symm
  have e : (missed t::(self N).map (encode t)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,d⟩
    intro h
    obtain ⟨x,hx,b⟩ := List.mem_map.mp h
    have a := (g x hx).2.1
    rw [b] at a
    exact Nat.not_le_of_lt m.2 a
  have l : missed t::(self N).map (encode t) ⊆ targets t := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact memTargets.mpr m.1
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact (g x hx).1
  have c := e.length_le_of_subset l
  rw [List.length_cons,List.length_map] at c
  exact c

def g (t : Nat) : Int := (P t : Int) - 2*(P (t-1) : Int) + P (t-2)

theorem tailBound (N t : Nat) (hi : 16000≤N) (lo : N≤2*t+24) :
    g t > s N := by
  have c := secondDifference t (by omega)
  have d := strict hi lo
  unfold g
  omega

theorem integerTailBound (N t : Int) (hi : 16000≤N) (lo : N≤2*t+24) :
    (P t.toNat : Int) - 2*(P (t-1).toNat : Int) + P (t-2).toNat > s N.toNat := by
  have w := tailBound N.toNat t.toNat (by omega) (by omega)
  rw [show (t-1).toNat=t.toNat-1 by omega,show (t-2).toNat=t.toNat-2 by omega]
  exact w

#print axioms strict
#print axioms tailBound
#print axioms integerTailBound
end OPAC.Tail
