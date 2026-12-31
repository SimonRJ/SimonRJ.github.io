import Std

/-!
The two forward paths start at opposite ranks. In their reflected
cycle, the unique edge missing from the forward paths is the seam.
-/
namespace OPAC.Jumps

def allowed (p d : Int) := d=1 ∨ d=1-p
def drop (p d : Int) : Int := if d=1-p then 1 else 0

def valid (p : Int) (ds : List Int) := ∀ d ∈ ds, allowed p d
def drops (p : Int) (ds : List Int) := (ds.map (drop p)).sum

/-- Adjacent signed differences with the closing edge included. -/
def cyclic (xs : List Int) :=
  List.zipWith (fun x y => y-x) xs (xs.tail ++ xs.take 1)

theorem accounting (p : Int) (ds : List Int) (hp : 1<p) (v : valid p ds) :
    ds.sum=(ds.length:Int)-p*drops p ds := by
  induction ds with
  | nil => simp [drops]
  | cons d ds ih =>
    have h := v d (by simp)
    have k := ih (fun t u => v t (List.mem_cons_of_mem d u))
    unfold drops at k ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,
      Int.mul_add]
    rcases h with rfl|rfl
    · simp [drop,show 1≠1-p by omega];omega
    · simp [drop];omega

theorem seam (p : Int) (ds : List Int) (hp : 1<p) (length : (ds.length:Int)=p-1)
    (v : valid p ds) : allowed p (-ds.sum) ↔ drops p ds ≤ 1 := by
  have a := accounting p ds hp v
  rw [length] at a
  have z : 0 ≤ drops p ds := by
    unfold drops
    have g (l : List Int) : 0 ≤ (l.map (drop p)).sum := by
      induction l with
      | nil => simp
      | cons d l ih => simp only [List.map_cons,List.sum_cons,drop];split <;> omega
    exact g ds
  unfold allowed
  constructor
  · intro h
    by_cases c : drops p ds ≤ 1
    · exact c
    have e := Int.mul_pos (show 0<p by omega) (show 0<drops p ds - 1 by omega)
    rw [Int.mul_sub,Int.mul_one] at e
    omega
  · intro h
    have e : drops p ds=0 ∨ drops p ds=1 := by omega
    rcases e with e|e <;> rw [e] at a <;> simp at a <;> omega

def forwardFive (m₀ m₁ m₂ n₀ n₁ n₂ : Int) :=
  [m₁-m₀,m₂-m₁,n₁-n₀,n₂-n₁]

def forwardSeven (m₀ m₁ m₂ m₃ n₀ n₁ n₂ n₃ : Int) :=
  [m₁-m₀,m₂-m₁,m₃-m₂,n₁-n₀,n₂-n₁,n₃-n₂]

theorem five (m₀ m₁ m₂ n₀ n₁ n₂ : Int) (h : m₀+n₀=0) :
    let ds := forwardFive m₀ m₁ m₂ n₀ n₁ n₂
    valid 5 (cyclic [m₀,m₁,m₂,-n₂,-n₁]) ↔ valid 5 ds ∧ drops 5 ds ≤ 1 := by
  intro ds
  have a : valid 5 (cyclic [m₀,m₁,m₂,-n₂,-n₁]) ↔ valid 5 ds ∧ allowed 5 (-ds.sum) := by
    have e : -ds.sum = -n₂-m₂ := by simp [ds,forwardFive];omega
    rw [e]
    simp [valid,cyclic,ds,forwardFive,List.zipWith,
      show -n₁ - -n₂=n₂-n₁ by omega,show m₀ - -n₁=n₁-n₀ by omega]
    grind
  rw [a]
  exact and_congr_right (fun v => seam _ _ (by decide) rfl v)

theorem seven (m₀ m₁ m₂ m₃ n₀ n₁ n₂ n₃ : Int) (h : m₀+n₀=0) :
    let ds := forwardSeven m₀ m₁ m₂ m₃ n₀ n₁ n₂ n₃
    valid 7 (cyclic [m₀,m₁,m₂,m₃,-n₃,-n₂,-n₁]) ↔ valid 7 ds ∧ drops 7 ds ≤ 1 := by
  intro ds
  have a : valid 7 (cyclic [m₀,m₁,m₂,m₃,-n₃,-n₂,-n₁]) ↔ valid 7 ds ∧ allowed 7 (-ds.sum) := by
    have e : -ds.sum = -n₃-m₃ := by simp [ds,forwardSeven];omega
    rw [e]
    simp [valid,cyclic,ds,forwardSeven,List.zipWith,show -n₂ - -n₃=n₃-n₂ by omega,
      show -n₁ - -n₂=n₂-n₁ by omega,show m₀ - -n₁=n₁-n₀ by omega]
    grind
  rw [a]
  exact and_congr_right (fun v => seam _ _ (by decide) rfl v)

theorem countCycle (xs : List Int) : (cyclic xs).sum=0 ∧ (cyclic xs).length=xs.length := by
  have aux (w : List Int) (a b : Int) :
      let ys := List.zipWith (fun x y => y-x) (a::w) (w ++ [b])
      ys.sum = b-a ∧ ys.length = (a::w).length := by
    induction w generalizing a with
    | nil => simp
    | cons x w ih =>
      specialize ih x
      simp only [List.cons_append,List.zipWith_cons_cons,List.sum_cons,List.length_cons] at *
      omega
  cases xs with
  | nil => simp [cyclic]
  | cons x w => simpa [cyclic] using aux w x x

theorem uniqueDrop (xs : List Int) (p : Int) (hp : 1<p) (len : (xs.length:Int)=p)
    (g : valid p (cyclic xs)) : drops p (cyclic xs)=1 := by
  have a := accounting _ _ hp g
  have u := countCycle xs
  rw [u.1,u.2,len] at a
  have b : p*(drops p (cyclic xs)-1)=0 := by rw [Int.mul_sub,Int.mul_one];omega
  have := (Int.mul_eq_zero.mp b).resolve_left (by omega)
  omega

/-- For a conjugation-stable cycle the two forward paths coincide. -/
theorem fiveStable (a b : Int) :
    valid 5 (cyclic [0,a,b,-b,-a]) ↔ a=1 ∧ b=2 := by
  refine Iff.trans (five 0 a b 0 a b (by decide)) ?_
  simp [forwardFive,valid,drops,allowed,drop]
  split <;> split <;> omega

theorem sevenStable (a b c : Int) :
    valid 7 (cyclic [0,a,b,c,-c,-b,-a]) ↔ a=1 ∧ b=2 ∧ c=3 := by
  refine Iff.trans (seven 0 a b c 0 a b c (by decide)) ?_
  simp [forwardSeven,valid,drops,allowed,drop]
  split <;> split <;> split <;> omega

#print axioms seam
#print axioms five
#print axioms seven
#print axioms uniqueDrop
#print axioms fiveStable
#print axioms sevenStable
end OPAC.Jumps
