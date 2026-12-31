import Std

/-!
Arithmetic of advancement by a residue a, in particular 2 ≤ a ≤ p-2.
The lower bounds use only a zero-sum list of jumps with the prescribed
residue. The upper bounds hold whenever the weights have spread at most
p+1, including both the interval and the exceptional support.
-/
namespace OPAC.Steps

def Short (p a d : Int) := d=a ∨ d=a-p
def Moves (p a : Int) (ds : List Int) := ∀ d ∈ ds, d%p=a%p
def Minimal (p a : Int) (ds : List Int) := ∀ d ∈ ds, Short p a d

/-- No congruent integers occur strictly between x-p and x. -/
theorem gap {x p d : Int} (h : d%p=x%p) : x≤d ∨ d≤x-p := by
  by_cases q : x≤d
  · exact .inl q
  have v := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm)
  have := Int.le_of_dvd (show 0<x-d by omega) v
  omega

theorem spread {p a d : Int} (hp : 5≤p) (l : 2≤a) (u : a≤p-2)
    (r : d%p=a%p) (b : (d.natAbs:Int)≤p+1) : Short p a d := by
  have t := gap (x:=a+p) (p:=p) (d:=d) (by rw [Int.add_emod_right,r])
  have w := gap (x:=a-p) (p:=p) (d:=d) (by rw [Int.sub_emod_right,r])
  have := gap r
  unfold Short
  omega

def Interval (p j x : Int) := j≤x ∧ x≤j+p-1
def Exceptional (p j x : Int) := x=j ∨ x=j+p+1 ∨ (j+2≤x ∧ x≤j+p-1)

theorem supports {p a j x y : Int} (hp : 5≤p) (l : 2≤a) (u : a≤p-2)
    (r : (y-x)%p=a%p)
    (b : (Interval p j x ∧ Interval p j y) ∨ (Exceptional p j x ∧ Exceptional p j y)) :
    Short p a (y-x) := by
  apply spread hp l u r
  unfold Interval Exceptional at b
  omega

def positive (ds : List Int) := (ds.map (fun d => max d 0)).sum
def variation (ds : List Int) := (ds.map (fun d => (d.natAbs:Int))).sum

theorem oneJump {p a d : Int} (l : 0<a) (u : a<p) (r : d%p=a%p) :
    a*(d+p-a) ≤ p*max d 0 ∧ (a*(d+p-a) = p*max d 0 ↔ Short p a d) := by
  rcases gap r with q|q
  · rw [Int.max_eq_left (by omega : 0≤d)]
    have v := Int.mul_nonneg (show 0≤p-a by omega) (show 0≤d-a by omega)
    have e : (p-a)*(d-a) = p*d-a*(d+p-a) := by grind
    rw [e] at v
    refine ⟨by omega, ?_⟩
    unfold Short
    constructor
    · intro w
      by_cases z : a=d
      · exact .inl z.symm
      have t := Int.mul_pos (show 0<p-a by omega) (show 0<d-a by omega)
      rw [e] at t
      omega
    · rintro (rfl|f)
      · grind
      · omega
  · rw [Int.max_eq_right (by omega : d≤0),Int.mul_zero]
    have v := Int.mul_nonneg (show 0≤a by omega) (show 0≤-(d+p-a) by omega)
    rw [Int.mul_neg] at v
    refine ⟨by omega,?_⟩
    unfold Short
    constructor
    · intro w
      have := (Int.mul_eq_zero.mp w).resolve_left (by omega)
      omega
    · intro g
      rw [show d+p-a=0 by omega,Int.mul_zero]

theorem summed {p a : Int} (l : 0<a) (u : a<p) (ds : List Int) (r : Moves p a ds) :
    let z := a*ds.sum + a*(p-a)*(ds.length:Int)
    z ≤ p*positive ds ∧ (z=p*positive ds ↔ Minimal p a ds) := by
  induction ds with
  | nil => simp [positive,Minimal]
  | cons d ds ih =>
    have w := oneJump l u (r d (by simp))
    have t := ih (fun e z => r e (List.mem_cons_of_mem _ z))
    have eq : a*(d::ds).sum+a*(p-a)*((d::ds).length:Int) =
        a*(d+p-a)+(a*ds.sum+a*(p-a)*(ds.length:Int)) := by
      simp [Int.natCast_add];grind
    have q : p*positive (d::ds)=p*max d 0+p*positive ds := by simp [positive,Int.mul_add]
    have g : Minimal p a (d::ds) ↔ Short p a d ∧ Minimal p a ds := by simp [Minimal]
    dsimp only at t ⊢
    rw [eq,q,g,←w.2,←t.2]
    omega

theorem twice (ds : List Int) : variation ds + ds.sum=2*positive ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold positive variation at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem zeroSum {p a : Int} (l : 0<a) (u : a<p) (ds : List Int) (r : Moves p a ds)
    (z : ds.sum=0) :
    let t := 2*a*(p-a)*(ds.length:Int)
    t ≤ p*variation ds ∧ (t=p*variation ds ↔ Minimal p a ds) := by
  have w := summed l u ds r
  dsimp only at w ⊢
  rw [z,Int.mul_zero,Int.zero_add] at w
  have v : variation ds=2*positive ds := by have := twice ds;omega
  rw [v,show p*(2*positive ds)=2*(p*positive ds) by grind,
    show 2*a*(p-a)*(ds.length:Int)=2*(a*(p-a)*(ds.length:Int)) by grind,←w.2]
  omega

theorem cycleVariation {p a : Int} (l : 0<a) (u : a<p) (ds : List Int)
    (r : Moves p a ds) (z : ds.sum=0) (len : (ds.length:Int)=p) :
    2*a*(p-a) ≤ variation ds ∧ (2*a*(p-a)=variation ds ↔ Minimal p a ds) := by
  have t := zeroSum l u ds r z
  dsimp only at t
  rw [len,Int.mul_comm _ p] at t
  exact ⟨Int.le_of_mul_le_mul_left t.1 (by omega),
    ⟨fun e => t.2.mp (by rw [e]),fun h => Int.eq_of_mul_eq_mul_left (by omega) (t.2.mpr h)⟩⟩

/-- Every jump has absolute value at most B. -/
def BoundedBy (B : Int) (ds : List Int) := ∀ d ∈ ds, (d.natAbs:Int)≤B

theorem twoSigns {p a : Int} (l : 0<a) (u : a<p) (ds : List Int)
    (r : Moves p a ds) (z : ds.sum=0) (ne : ds≠[]) :
    (∃ d ∈ ds, a≤d) ∧ (∃ d ∈ ds, d≤a-p) := by
  have aux (xs : List Int) (t : Int) (v : ∀ x ∈ xs, t≤x) : t*(xs.length:Int)≤xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have g := v x (by simp)
      have h := ih (fun y m => v y (List.mem_cons_of_mem _ m))
      simp [Int.mul_add];omega
  have aux' (xs : List Int) (t : Int) (v : ∀ x ∈ xs, x≤t) : xs.sum≤t*(xs.length:Int) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have g := v x (by simp)
      have h := ih (fun y m => v y (List.mem_cons_of_mem _ m))
      simp [Int.mul_add];omega
  have len : 0<(ds.length:Int) := by cases ds <;> simp_all
  constructor
  · apply Classical.byContradiction
    intro h
    have e := aux' ds (a-p) (fun x m => (gap (r x m)).resolve_left (fun b => h ⟨x,m,b⟩))
    have w := Int.mul_pos (show 0<p-a by omega) len
    rw [show p-a= -(a-p) by omega,Int.neg_mul] at w
    omega
  · apply Classical.byContradiction
    intro h
    have e := aux ds a (fun x m => (gap (r x m)).resolve_right (fun b => h ⟨x,m,b⟩))
    have w := Int.mul_pos l len
    omega

theorem jumpLower {p a B : Int} (l : 0<a) (u : a<p) (ds : List Int)
    (r : Moves p a ds) (z : ds.sum=0) (ne : ds≠[]) (v : BoundedBy B ds) :
    max a (p-a) ≤ B := by
  obtain ⟨⟨x,m,q⟩,⟨y,t,w⟩⟩ := twoSigns l u ds r z ne
  have g := v x m
  have k := v y t
  omega

/-- A cycle of spread at most p+1 attains both lower bounds at every
interior step. The hypotheses concern its jumps and hold for any statistic. -/
theorem sharp {p a : Int} (hp : 5≤p) (l : 2≤a) (u : a≤p-2)
    (ds : List Int) (r : Moves p a ds) (z : ds.sum=0) (len : (ds.length:Int)=p)
    (w : BoundedBy (p+1) ds) :
    variation ds=2*a*(p-a) ∧ (∀ B, BoundedBy B ds ↔ max a (p-a)≤B) := by
  have m : Minimal p a ds := fun d e => spread hp l u (r d e) (w d e)
  have ne : ds≠[] := by intro e;rw [e] at len;simp at len;omega
  have t := cycleVariation (a:=a) (p:=p) (by omega) (by omega) ds r z len
  refine ⟨(t.2.mpr m).symm,fun B =>
    ⟨jumpLower (p:=p) (a:=a) (by omega) (by omega) _ r z ne,?_⟩⟩
  intro b d e
  rcases m d e with h|h <;> omega

#print axioms supports
#print axioms oneJump
#print axioms zeroSum
#print axioms cycleVariation
#print axioms jumpLower
#print axioms sharp
end OPAC.Steps
