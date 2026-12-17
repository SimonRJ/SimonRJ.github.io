import GroupedProduct

/-! Computing the exponents of the product directly from binomial coefficients. -/
namespace Valley
open Finset
set_option maxHeartbeats 1800000
variable {n r j : ℕ}

def binaryCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, r, j =>
    (r.choose j - ∑ d ∈ (repeats r j).erase 1, (r/d)*binaryCount t (r/d) (j/d))/r

def exponent (r j : ℕ) := binaryCount r r j +
  if r%2=0 ∧ j%4=2 then binaryCount (r/2) (r/2) (j/2) else 0

theorem primitive_zero (j : ℕ) : primitiveCount 0 j=0 := by simp [primitiveCount,colors]

theorem primitive_step (hr : 0<r) (j : ℕ) :
    primitiveCount r j =
      (r.choose j - ∑ d ∈ (repeats r j).erase 1, (r/d)*primitiveCount (r/d) (j/d))/r := by
  have h : 1∈repeats r j := (mem_repeats hr).mpr ⟨by decide,one_dvd _,one_dvd _⟩
  have z:=primitive_recurrence hr j
  rw [←add_sum_erase _ _ h] at z
  simp only [Nat.div_one] at z
  unfold primitiveCount
  rw [z,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hr]

theorem binaryCount_correct (t : ℕ) (r j : ℕ) (hr : r≤t) :
    binaryCount t r j = primitiveCount r j := by
  induction t generalizing r j with
  | zero =>
    have e : r=0 := by omega
    rw [e,primitive_zero,binaryCount]
  | succ t ih =>
    by_cases h : r=0
    · rw [h,primitive_zero,binaryCount,Nat.div_zero]
    have pos := Nat.pos_of_ne_zero h
    rw [binaryCount,primitive_step pos]
    congr 2
    apply sum_congr rfl
    intro d hd
    obtain ⟨ne,m⟩ := mem_erase.mp hd
    have p:=((mem_repeats pos).mp m).1
    have l:=Nat.div_lt_self pos (show 1<d by omega)
    rw [ih _ _ (by omega)]

theorem exponent_correct (r j : ℕ) : exponent r j=labelNumber r j := by
  unfold exponent labelNumber
  simp_rw [binaryCount_correct _ _ _ le_rfl]

def factorList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n+2)).flatMap fun r =>
    (List.range (r+1)).flatMap fun j =>
      List.replicate (exponent r j) (r,j)

noncomputable def listProduct (n : ℕ) (L : List (ℕ × ℕ)) : Series :=
  (L.map fun p => factor n p.1 p.2).prod

theorem list_nil (n : ℕ) : listProduct n []=1 := rfl

theorem list_cons (n r j : ℕ) (L : List (ℕ × ℕ)) :
    listProduct n ((r,j)::L) = factor n r j * listProduct n L := rfl

theorem list_range (n t : ℕ) (g : ℕ → List (ℕ × ℕ)) :
    listProduct n ((List.range t).flatMap g) =
      ∏ i ∈ range t, listProduct n (g i) := by
  induction t with
  | zero => simp [listProduct]
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,prod_range_succ,←ih]
    simp [listProduct]

theorem list_grouped (n : ℕ) : listProduct n (factorList n) = groupedProduct n := by
  rw [factorList,list_range,groupedProduct]
  apply prod_congr rfl
  intro r _
  rw [list_range]
  apply prod_congr rfl
  intro j _
  rw [listProduct,List.map_replicate,List.prod_replicate,exponent_correct]

theorem exponent16 : (List.range 17).map (exponent 16) =
    [0,1,8,35,112,273,504,715,800,715,504,273,112,35,8,1,0] := by
  decide +kernel

#print axioms binaryCount_correct
#print axioms exponent_correct
#print axioms list_grouped
#print axioms exponent16
end Valley
