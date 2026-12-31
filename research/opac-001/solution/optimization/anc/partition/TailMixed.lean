import TailSeeds

/-! A partition carrying one extra bit. Replace the two leading rows
by equal rows of size b+k+3, where b is the second row (zero if absent).
The remaining rows record the mixed radix output. Twos and threes
fill out the weight and record the final carry. -/
namespace OPAC.Tail.Radix
open OPAC.Port

theorem storeAppend (d : Digits) (z : Shape) (v : Wall 3 z) (l : Nat)
    (h : ∀ i, i≤3 → d i=0) : Wall (max 3 l) (store false d l ++ z) := by
  induction l with
  | zero => simpa [store] using v
  | succ l ih =>
    rw [store,ite_eq_right (by decide),List.append_assoc]
    by_cases u : l+1≤3
    · rw [h _ u,List.replicate_zero,List.nil_append]
      exact liftWall ih (by omega)
    · exact addCopies _ (liftWall ih (by omega)) (by omega) (by omega)

theorem sizeBound {q : Nat} (p : 0<q) (c k n w : Nat) (x : Shape)
    (u : Valid w x) (v : x.sum≤n) :
    (store false (mapped q c (counts x) k) w).sum ≤ x.sum+n/q+(k+3)^2 := by
  have b := storeCost false (mapped q c (counts x) k) w
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at b
  apply Nat.le_trans b
  have e := mappedCost p c (counts x) k w
  rw [countMass u,Nat.add_mul,Nat.one_mul] at e
  have g := Nat.mul_le_mul_left q (Nat.pow_le_pow_left (Nat.min_le_right w (k+3)) 2)
  have a := Nat.div_add_mod n q
  have z := Nat.mod_lt n p
  apply Nat.le_of_lt_succ
  have f : q*wt (mapped q c (counts x) k) w < q*(x.sum+n/q+(k+3)^2).succ := by
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add]
    omega
  exact Nat.lt_of_mul_lt_mul_left f

def capacity (n q : Nat) :=
  let k := rounds n q
  n+n/q+(k+3)^2+2*(k+3)+6*(1+(q+1)*q)+2

def encode (n t q b : Nat) (x : Shape) : Shape :=
  let k := rounds n q
  let w := width x.tail+k+3
  let d := counts x.tail.tail
  let c := seed n b d
  let a := scan q c d k
  let y := store false (mapped q c d k) w
  w::w::(y++marker (2*a) (t-(2*w+y.sum+6*a)))

theorem shapeData {n : Nat} {x : Shape} (h : x∈parts n) :
    Valid (width x.tail) x.tail.tail ∧
    x.tail.tail.sum + 2*width x.tail ≤ n ∧
    (∀ i, counts x.tail.tail i≤n) := by
  obtain ⟨v,e⟩ := (partsEq _ _).mp h
  have s : Valid (width x.tail) x.tail.tail ∧ x.tail.tail.sum + 2*width x.tail ≤ n := by
    cases x with
    | nil => exact ⟨trivial,Nat.zero_le _⟩
    | cons a z =>
      cases z with
      | nil => exact ⟨trivial,Nat.zero_le _⟩
      | cons b y =>
        have := v.2.2.2.1
        rw [List.sum_cons,List.sum_cons] at e
        exact ⟨v.2.2.2.2,show y.sum+2*b≤n by omega⟩
  refine ⟨s.1,s.2,?_⟩
  intro i
  exact Nat.le_trans List.count_le_length
    (Nat.le_trans (lengthSum s.1) (Nat.le_trans (Nat.le_add_right _ _) s.2))

theorem encodeSpec {n q t b : Nat} (p : 0<q) (g : capacity n q≤t) (u : b≤1)
    {x : Shape} (h : x∈parts n) :
    let k := rounds n q
    let w := width x.tail+k+3
    let d := counts x.tail.tail
    let c := seed n b d
    let z := encode n t q b x
    z∈targets t ∧ width z=w ∧ z.tail.tail.count 3/2=scan q c d k ∧
      ∀ i, 4≤i → i≤w → z.tail.tail.count i=mapped q c d k i := by
  let k := rounds n q
  let w := width x.tail+k+3
  let d := counts x.tail.tail
  let c := seed n b d
  let a := scan q c d k
  let j := mapped q c d k
  let y := store false j w
  let r := t-(2*w+y.sum+6*a)
  obtain ⟨v,e,f⟩ := shapeData h
  have yBound : y.sum ≤ x.tail.tail.sum+n/q+(k+3)^2 :=
    sizeBound p c k n w x.tail.tail (mono v (by unfold w;omega)) (by omega)
  have aBound : a ≤ 1+(q+1)*q := scanBound p c d k (contracts p (seedBound u f))
  have room : 2≤r := by
    change n+n/q+(k+3)^2+2*(k+3)+6*(1+(q+1)*q)+2≤t at g
    unfold r w
    omega
  obtain ⟨m,s,l⟩ := markerSpec (2*a) r room
  have low (i : Nat) (t : i≤3) : j i=0 := by
    rw [show j i=mapped q c d k i by rfl,mapped,ite_eq_left (by omega)]
  have well : Wall w (y++marker (2*a) r) := by
    have z := storeAppend j _ m w low
    rw [Nat.max_eq_right (show 3≤w by unfold w;omega)] at z
    exact z
  have big : 2≤w := by unfold w;omega
  have rows := addRow (addRow well (Nat.le_refl _) big) (Nat.le_refl _) big
  have data (i : Nat) (u : 1≤i) (b : i≤w) : y.count i=j i :=
    pullStore false j w i (fun _ => low _ (by decide)) u b
  refine ⟨memTargets.mpr ⟨rows.1,?_,rows.2,_,_,rfl⟩,rfl,?_,?_⟩
  · change (w::w::(y++marker (2*a) r)).sum=t
    rw [List.sum_cons,List.sum_cons,List.sum_append,s]
    unfold r at room ⊢
    omega
  · change (y++marker (2*a) r).count 3/2=a
    rw [List.count_append,data 3 (by decide) (by unfold w;omega),low 3 (by decide),Nat.zero_add,l]
    omega
  · intro i z b
    change (y++marker (2*a) r).count i=j i
    rw [List.count_append,data i (by omega) b,absent m.1 (by omega),Nat.add_zero]

#print axioms sizeBound
#print axioms encodeSpec
end OPAC.Tail.Radix
