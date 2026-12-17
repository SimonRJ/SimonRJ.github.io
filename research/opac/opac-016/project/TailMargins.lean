import TailTable

/-!
The numerical certificate of Core §5 on the two endpoints for m.
Multiplying by 10^12 4^8 10^7 clears every denominator, including the
threshold e/2000. Only integer arithmetic is evaluated by the kernel.
The result is transferred back to any linearly ordered field.
-/
namespace TailData
open Finset TailDrop
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def scaled (r : Record) (j : ℕ) : ℤ := (r.raw[j]?).getD 0 * 4^(8-j)

def weightedTerm (r : Record) (m : ℤ) (j : ℕ) : ℤ :=
  scaled r j * 100000 * (100*((j:ℤ)+1)*refNum j - m*j*refNum (j-1)) -
  |scaled r j| * (100*((j:ℤ)+1)*epsNum j + 11*(j:ℤ)*epsNum (j-1))

def num (r : Record) (m : ℤ) : ℤ :=
  ∑ j ∈ range 9, weightedTerm r m j

def goalNum (r : Record) : ℤ := (r.eNum:ℤ) * 4^8 * 5000 + 776*10^13*4^8

def Checked (r : Record) : Prop :=
  goalNum r < num r (-11) ∧ goalNum r < num r 11

instance (r : Record) : Decidable (Checked r) := by
  unfold Checked
  infer_instance

theorem count : table.length = 56 := by decide +kernel

theorem allChecked : table.all (fun r => decide (Checked r)) = true := by
  decide +kernel

theorem checked (r : Record) (hr : r ∈ table) : Checked r :=
  of_decide_eq_true (List.all_eq_true.mp allChecked r hr)

#print axioms count
#print axioms allChecked
#print axioms checked

def Layout (r : Record) (i : ℕ) : Prop :=
  r.lo = 190+2*i ∧ r.hi = (if i < 55 then r.lo + 2 else 10000) ∧
  r.raw.length = 9 ∧ (i = 55 → r.gNum = 0)

instance (r : Record) (i : ℕ) : Decidable (Layout r i) := by
  unfold Layout
  infer_instance

theorem layoutChecked : table.zipIdx.all (fun p => decide (Layout p.1 p.2)) = true := by
  decide +kernel

theorem layout (i : ℕ) (hi : i < table.length) : Layout table[i] i := by
  have m : (table[i],i) ∈ table.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  exact of_decide_eq_true (List.all_eq_true.mp layoutChecked _ m)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem scaled_eq (r : Record) (j : ℕ) (hj : j ≤ 8) :
    (scaled r j : F) = 10^12 * 4^8 * r.cs j := by
  have nz : (10:F)^12 * 4^j ≠ 0 := by positivity
  unfold scaled Record.cs
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have p : (4 : F)^8 = 4^(8-j)*4^j := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [p,←mul_assoc _ ((4:F)^(8-j)), mul_assoc ((10:F)^12)]
  calc
    _ = 4^(8-j) * ((((r.raw[j]?).getD 0 : ℤ) : F)) := by ring
    _ = _ := by
      rw [mul_left_comm ((10:F)^12),mul_assoc, mul_div_cancel₀ _ nz]

private theorem pos_abs (c a : F) (hc : 0 ≤ c) : |c*a| = c*|a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (mul_nonneg hc h)]
  rw [abs_of_nonpos h,abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc h), mul_neg]

def denominator : ℤ := 10^12 * 4^8 * 10000000

theorem term_eq (r : Record) (m : ℤ) (j : ℕ) (hj : j ≤ 8) :
    (weightedTerm r m j : F) = (denominator:F) *
    ((r.cs j : F) * recover ref ((m:F)/100) j -
       |(r.cs j:F)| * (((j:F)+1)*eps j + (11/100)*(j:F)*eps (j-1))) := by
  unfold weightedTerm denominator recover ref eps
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat, Int.cast_natCast,
    Int.cast_one,Int.cast_pow,Int.cast_abs,scaled_eq (F := F) r j hj]
  rw [pos_abs _ _ (by positivity)]
  ring

theorem num_eq (r : Record) (m : ℤ) :
    (num r m : F) = (denominator:F) * lowerValue 8 r.cs ref eps ((m:F)/100) (11/100) := by
  unfold num lowerValue
  rw [Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  exact term_eq r m j (by simp at hj; omega)

theorem threshold_eq (r : Record) :
    (goalNum r : F) = (denominator:F)*((r.e:F)*(1/2000)+776/1000000) := by
  unfold goalNum denominator Record.e
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow]
  ring

theorem endpointMargin (r : Record) (m : ℤ) (h : goalNum r < num r m) :
    (r.e:F)*(1/2000)+776/1000000 < lowerValue 8 r.cs ref eps ((m:F)/100) (11/100) := by
  have p : (goalNum r : F) < (num r m : F) := Int.cast_lt.mpr h
  rw [threshold_eq,num_eq] at p
  exact lt_of_mul_lt_mul_left p (Int.cast_nonneg.mpr (by decide : 0 ≤ denominator))

theorem bothMargins (r : Record) (hr : r ∈ table) :
    (r.e:F)*(1/2000)+776/1000000 < lowerValue 8 r.cs ref eps (-(11/100)) (11/100) ∧
    (r.e:F)*(1/2000)+776/1000000 < lowerValue 8 r.cs ref eps (11/100) (11/100) := by
  obtain ⟨l,t⟩ := checked r hr
  constructor
  · simpa only [Int.cast_neg, Int.cast_ofNat, neg_div] using endpointMargin (F:=F) r (-11) l
  · simpa only [Int.cast_ofNat] using endpointMargin (F:=F) r 11 t

#print axioms layout
#print axioms scaled_eq
#print axioms term_eq
#print axioms num_eq
#print axioms threshold_eq
#print axioms endpointMargin
#print axioms bothMargins
end TailData
