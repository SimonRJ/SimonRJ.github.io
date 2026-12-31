import TableShares
namespace Strip.Series
private theorem fork (l : List Nat) (a : Nat) :
    (l.flatMap fun x => [x,x+a]).Perm (l ++ l.map (·+a)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons]
    apply List.Perm.cons
    exact (List.Perm.cons _ ih).trans List.perm_middle.symm
theorem binaryExpansion (i j : Nat) :
    (terms (geom i j)).Perm ((List.range (2^j)).map (i*·)) := by
  induction j with
  | zero => simp [geom,terms,List.range_succ]
  | succ j ih =>
    rw [geom,terms]
    simp only [terms,List.replicate_succ,List.replicate_zero,List.cons_append,
      List.nil_append,List.map_cons,List.map_nil,Nat.add_zero]
    apply (fork _ _).trans
    apply (ih.append (ih.map _)).trans
    rw [Nat.pow_succ,Nat.mul_two,List.range_add,List.map_append,List.map_map,List.map_map]
    simp [Function.comp_def,Nat.mul_add,Nat.add_comm]
theorem truncate (i n m : Nat) (pos : 0<i) (small : n<1024) :
    ((List.range (1024+m)).map (i*·)).count n = coefficient (geom i 10) n := by
  unfold coefficient
  rw [(binaryExpansion i 10).count_eq, List.range_add,List.map_append,List.count_append]
  have h : n ∉ (((List.range m).map (fun x => 1024+x)).map (i*·)) := by
    intro e
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp u
    have := Nat.le_mul_of_pos_left (1024+y) pos
    omega
  rw [List.count_eq_zero_of_not_mem h,Nat.add_zero]
#print axioms binaryExpansion
#print axioms truncate
end Strip.Series
