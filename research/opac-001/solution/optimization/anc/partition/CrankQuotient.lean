import CrankTail
/-! Upper-tail extraction of quotient coefficients for arbitrary weights
with a reflection. No unimodality assumption enters extraction. -/
namespace OPAC.Crank.Tail
open Fibre
noncomputable section
variable {X : Type} (A : World X)

def upperRow (q m : Int) :=
  num A.toEnum (fun x => m≤A.wt x ∧ A.wt x%q=m%q)

def coeff (h : Nat) (b j : Int) :=
  upperRow A (Fibre.width h b) (j+h*b)-upperRow A (Fibre.width h b) (j+h*b+b)

def uniformStep (q b : Int) :=
  ∀ i : Int, num A.toEnum (fun x => A.wt x%q=i%q) =
             num A.toEnum (fun x => A.wt x%q=(i+b)%q)

theorem consecutiveUpper (q m : Int) (pq : 0<q) :
    upperRow A q m-upperRow A q (m+q)=A.n m := by
  unfold upperRow num
  rw [←totalSub]
  apply byTerms
  intro x _
  rw [Int.add_emod_right]
  by_cases e : A.wt x=m
  · simp [e,ind];omega
  · have a : (m≤A.wt x ∧ A.wt x%q=m%q) ↔ (m+q≤A.wt x ∧ A.wt x%q=m%q) := by
      constructor
      · rintro ⟨l,t⟩
        have z := Int.le_of_dvd (show 0<A.wt x-m by omega)
          (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp t))
        exact ⟨by omega,t⟩
      · rintro ⟨l,t⟩;exact ⟨by omega,t⟩
    simp [a,e]

theorem expansion (h : Nat) (b : Int) (pb : 0<b) : A.n=expand h b (coeff A h b) := by
  funext m
  let q := Fibre.width h b
  let g (i : Nat) := upperRow A q (m+q-i*b)
  have e (i : Nat) : coeff A h b (m-shift h b i) = g (i+1)-g i := by
    unfold coeff g shift q Fibre.width
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.sub_mul,Int.mul_assoc]
    congr 2 <;> omega
  have t := consecutive g (2*h+1)
  have r : g 0=upperRow A q (m+q) := by simp [g]
  have s : g (2*h+1)=upperRow A q m := by
    rw [show g (2*h+1)=upperRow A q (m+q-q) by
      simp only [g,q,Fibre.width,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
      rfl,Int.add_sub_cancel]
  rw [r,s] at t
  simp only [expand,e,totalSub]
  have u := consecutiveUpper A q m (widthPos h pb)
  omega

theorem recursion (h : Nat) (b : Int) (pb : 0<b) (j : Int) :
    coeff A h b j = A.n (j+h*b) - A.n (j+h*b+b) + coeff A h b (j+Fibre.width h b) := by
  let q := Fibre.width h b
  have a := consecutiveUpper A q (j+h*b) (widthPos h pb)
  have c := consecutiveUpper A q (j+h*b+b) (widthPos h pb)
  unfold coeff
  change _ = _ + (upperRow A q (j+q+h*b)-upperRow A q (j+q+h*b+b))
  rw [show j+q+h*b=j+h*b+q by omega,show j+h*b+q+b=j+h*b+b+q by omega]
  unfold q at a c ⊢
  omega

theorem formula (h : Nat) (b : Int) (pb : 0<b) (j : Int) (k : Nat) :
    coeff A h b j =
      total (List.range k) (fun t => A.n (j+t*Fibre.width h b+h*b) -
        A.n (j+t*Fibre.width h b+h*b+b)) +
      coeff A h b (j+k*Fibre.width h b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih,recursion A h b pb (j+k*Fibre.width h b)]
    simp only [total,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_assoc,Int.zero_add]

theorem shapeBound : ∃ R : Nat, ∀ x, -(R:Int)≤A.wt x ∧ A.wt x≤R := by
  have a (l : List X) : ∃ R : Nat, ∀ x∈l, -(R:Int)≤A.wt x ∧ A.wt x≤R := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨r,v⟩ := ih
      refine ⟨r+(A.wt x).natAbs,?_⟩
      intro y w
      rcases List.mem_cons.mp w with rfl|e
      · omega
      · have := v y e;omega
  obtain ⟨r,j⟩ := a A.all
  exact ⟨r,fun x => j x (A.full x)⟩

theorem rowZero (q m : Int) (g : ∀ x, A.wt x<m) : upperRow A q m=0 := by
  unfold upperRow num
  rw [byTerms A.all (g:=fun _ => 0) (fun x _ => no (fun t => Int.not_le_of_gt (g x) t.1)),
    totalConst,Int.mul_zero]

theorem coeffZero (h : Nat) (b : Int) (pb : 0<b) (j : Int) (g : ∀ x, A.wt x<j+h*b) :
    coeff A h b j=0 := by
  rw [coeff,rowZero A _ _ g,rowZero A _ _ (by intro x;have := g x;omega)]
  rfl

theorem finiteCoeff (h : Nat) (b : Int) (pb : 0<b) (v : uniformStep A (Fibre.width h b) b) :
    finite (coeff A h b) := by
  obtain ⟨r,w⟩ := shapeBound A
  have hb := Int.mul_nonneg (Int.natCast_nonneg h) (show 0≤b by omega)
  refine ⟨r+((h:Int)*b+b).natAbs,?_⟩
  intro j z
  rcases z with l|l
  · have a (m : Int) (e : m≤-(r:Int)) :
        upperRow A (Fibre.width h b) m=num A.toEnum (fun x => A.wt x%Fibre.width h b=m%Fibre.width h b) := by
      apply byTerms
      intro x _
      have t := w x
      simp [show m≤A.wt x by omega]
    rw [coeff,a _ (by omega),a _ (by omega),v (j+h*b),Int.sub_self]
  · exact coeffZero A _ _ pb j (by intro x;have := w x;omega)
#print axioms expansion
#print axioms formula
#print axioms finiteCoeff
end
end OPAC.Crank.Tail
