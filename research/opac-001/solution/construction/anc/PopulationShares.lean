import TotalPopulation
namespace Strip.Series
open Classical OPAC OPAC.Port.Direct
open OPAC.Port.Hybrid.T (U half code hp)
/-! The printed shares, as statements about ordinary partitions and the strip predicate U of Hybrid.lean.
`OPAC.parts n` lists every partition of n once. `U s x` says that the hybrid step moves x by the strip rule. -/
noncomputable def direct (s : Bool) (n : Nat) := (parts n).filter (fun x => decide (U s x))
noncomputable def rest (s : Bool) (n : Nat) := (parts n).filter (fun x => decide (¬U s x))
theorem directFreq (s : Bool) (n : Nat) : (direct s n).length=freq n (live (half s)) := by
  unfold direct freq pop
  rw [List.filter_map,List.length_map]
  rfl
theorem restFreq (s : Bool) (n : Nat) : (rest s n).length=freq n (fun z => ¬live (half s) z) := by
  unfold rest freq pop
  rw [List.filter_map,List.length_map]
  apply congrArg List.length
  exact List.filter_congr (fun x _ => decide_eq_decide.mpr Iff.rfl)
theorem splitCount (s : Bool) (n : Nat) :
    (direct s n).length+(rest s n).length=(parts n).length := by
  unfold direct rest
  induction parts n with
  | nil => rfl
  | cons x l ih => by_cases a : U s x <;> simp [a] at ih ⊢ <;> omega
theorem partsPositive (n : Nat) : 0<(parts n).length := by
  cases n with
  | zero => exact List.length_pos_of_mem ((partsEq 0 []).mpr ⟨trivial,rfl⟩)
  | succ n =>
    exact List.length_pos_of_mem ((partsEq (n+1) [n+1]).mpr
      ⟨⟨Nat.succ_pos n,Nat.le_refl _,trivial⟩,by simp⟩)
def modulus (s : Bool) : Nat := if s then 3 else 2
/-- A3. For n below both bounds the two coefficients count all partitions and those the strip rule leaves,
so their difference counts the partitions selected by U. -/
theorem coverage (s : Bool) {d n : Nat} (small : n<1024) (cut : n<(d+1)^2) :
    (parts n).length=coefficient (series 0 d) n ∧ 0<coefficient (series 0 d) n ∧
    (rest s n).length=coefficient (series (modulus s) d) n ∧
    (direct s n).length=coefficient (series 0 d) n-coefficient (series (modulus s) d) n ∧
    coefficient (series (modulus s) d) n≤coefficient (series 0 d) n := by
  have t : (parts n).length=coefficient (series 0 d) n := by
    rw [totalPopulation small cut,pop,List.length_map]
  have r : (rest s n).length=coefficient (series (modulus s) d) n := by
    rw [restFreq]
    cases s
    · exact (residualPopulation (.inl rfl) small cut).symm
    · exact (residualPopulation (.inr rfl) small cut).symm
  have c := splitCount s n
  have p := partsPositive n
  omega
/-- `Nearest z u v`: z is the integer nearest to 10^6 u/v, with halves rounded up.
Thus z is a percentage in units of 0.0001. -/
def Nearest (z u v : Nat) := 0<v ∧ 2*v*z≤2*1000000*u+v ∧ 2*1000000*u+v<2*v*(z+1)
theorem percentNearest {a b : Nat} (p : 0<a) : Nearest (percent a b) (a-b) a := by
  unfold Nearest percent
  exact ⟨p,Nat.mul_div_le _ _,Nat.lt_mul_div_succ _ (by omega)⟩
/-- A row of the table, stated only with partitions and U. -/
def Share (s : Bool) (n total left z : Nat) :=
  (parts n).length=total ∧ (rest s n).length=left ∧ (direct s n).length=total-left ∧
  Nearest z (direct s n).length (parts n).length
theorem shareRow (s : Bool) {n d a b z : Nat} (r : row (modulus s) n d a b z) : Share s n a b z := by
  obtain ⟨_,cut,small,ea,eb,ez⟩ := r
  obtain ⟨t,p,l,m,_⟩ := coverage s small cut
  rw [ea] at t p m
  rw [eb] at l m
  refine ⟨t,l,m,?_⟩
  rw [m,t,←ez]
  exact percentNearest p
theorem partitions54 : Share false 54 386155 64970 831751 := shareRow false share54
theorem partitions254 : Share false 254 313891991306665 2253772051760 992820 := shareRow false share254
theorem partitions504 : Share false 504 2869289850802400662045 1703543674151625320 999406 :=
  shareRow false share504
theorem partitions75 : Share true 75 8118264 2200793 728908 := shareRow true share75
theorem partitions355 : Share true 355 387632532919029223 8990549522269000 976807 :=
  shareRow true share355
theorem partitions705 : Share true 705 76364642479247406973532354 244331065510626474430351 996800 :=
  shareRow true share705
/-- Every partition counted by `direct` is moved by the strip rule in the hybrid step. -/
theorem directStep (s : Bool) {n : Nat} (h : OPAC.Port.good s n) {x : Shape} (m : x ∈ direct s n) :
    OPAC.Port.Hybrid.step h x=OPAC.Port.Hybrid.T.S s x :=
  OPAC.Port.Hybrid.fastStep h (by simpa using (List.mem_filter.mp m).2)
#print axioms residualPopulation
#print axioms totalPopulation
#print axioms coverage
#print axioms partitions54
#print axioms partitions254
#print axioms partitions504
#print axioms partitions75
#print axioms partitions355
#print axioms partitions705
#print axioms directStep
end Strip.Series
