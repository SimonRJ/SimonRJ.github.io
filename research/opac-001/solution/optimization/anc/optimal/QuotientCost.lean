import Closure
namespace OPAC.Variation.Perm
open OPAC.Fibre
-- Low-end differences with a fixed number of steps. The second
-- component counts histogram reads.
def coefficient (P : Int → Int) (h : Nat) : Nat → Int → Int × Nat
| 0,_ => (0,0)
| k+1,i =>
  let v := coefficient P h k (i-width h 1)
  (P (i-h)-P (i-h-1)+v.1,2+v.2)
theorem calls (P : Int → Int) (h k : Nat) (i : Int) :
    (coefficient P h k i).2=2*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [coefficient,ih];omega

theorem correctCoeff {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B)
    (k : Nat) (i : Int) (l : i < (k:Int)-N) : (coefficient P h k i).1=B i := by
  induction k generalizing i with
  | zero =>
    rw [f i (Or.inl (by omega))];rfl
  | succ k ih =>
    have d := difference h 1 B (i-h)
    rw [←e,Int.mul_one,Int.sub_add_cancel] at d
    have z : 0<width h 1 := by unfold width;omega
    simp only [coefficient,ih (i-width h 1) (by omega)]
    omega

def recover (P : Int → Int) (h N : Nat) (i : Int) :=
  if i < -(N:Int) ∨ (N:Int)<i then 0 else (coefficient P h (2*N+1) i).1
theorem restored {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B) :
    recover P h N=B := by
  funext i;unfold recover
  split
  · rename_i b;exact (f i b).symm
  · exact correctCoeff f e _ i (by omega)

def deckRow (B : Int → Int) (s i : Int) := (rest B s i,defect B s i)
def rows (P : Int → Int) (h N : Nat) (s : Int) :=
  (span (N+1)).map (deckRow (recover P h N) s)
theorem rowIdentity {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B)
    (s : Int) : rows P h N s = (span (N+1)).map (deckRow B s) := by
  rw [rows,restored f e]

theorem finiteTest {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B)
    (s : Int) :
    Test B s ↔ (∀ u ∈ rows P h N s, 0≤u.1) ∧
      s≤rest (recover P h N) s 0 + defect (recover P h N) s 0 := by
  rw [rows,restored f e,Test]
  simp only [List.mem_map,forall_exists_index,and_imp,deckRow,spanMem]
  constructor
  · rintro u;refine ⟨?_,u.2⟩;rintro _ i _ _ rfl;exact u.1 i
  · rintro ⟨g,z⟩
    refine ⟨fun i => ?_,z⟩
    by_cases a : -((N+1:Nat):Int)≤i ∧ i≤((N+1:Nat):Int)
    · exact g _ i a.1 a.2 rfl
    · have v : ∀ j, j=i ∨ j=i-1 ∨ j=i+1 → defect B s j=0 := by
        intro j y
        simp [defect,show j≠0 by omega,f j (by omega)]
      rw [rest,v i (by omega),v (i-1) (by omega),v (i+1) (by omega),f i (by omega)]
      omega

theorem amplitude {P : Int → Int} {M : Int} (g : ∀ x, 0≤P x ∧ P x≤M)
    (h k : Nat) (i : Int) :
    -((k:Int)*M)≤(coefficient P h k i).1 ∧ (coefficient P h k i).1≤k*M := by
  induction k generalizing i with
  | zero => simp [coefficient]
  | succ k ih =>
    have := ih (i-width h 1)
    have := g (i-h)
    have := g (i-h-1)
    simp only [coefficient,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

-- Materialize the finite quotient once.
def tabulate (P : Int → Int) (h N : Nat) :=
  let xs := (span N).map (coefficient P h (2*N+1))
  (xs.map Prod.fst,(xs.map Prod.snd).sum)
theorem tabulated {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B) :
    (tabulate P h N).1=(span N).map B ∧ (tabulate P h N).2=2*(2*N+1)^2 := by
  simp only [tabulate,List.map_map,Function.comp_def,calls]
  constructor
  · apply List.map_congr_left
    intro i a;rw [spanMem] at a;exact correctCoeff f e _ _ (by omega)
  · have c (l : List Int) : (l.map (fun _ => 2*(2*N+1))).sum=l.length*(2*(2*N+1)) := by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul t.length];omega
    rw [c,span,List.length_map,List.length_range,Nat.pow_two];ac_rfl
#print axioms tabulated
#print axioms finiteTest
#print axioms amplitude
end OPAC.Variation.Perm
