import Steps
import Jumps

/-!
Arbitrary cyclic words advancing by one.  First derive the
variation and diameter estimates, including a converse for short jumps.
No hypothesis on the size or sign of a jump is made.
-/
namespace OPAC.Variation
open OPAC.Steps OPAC.Jumps

def up (p d : Int) := max ((d-1)/p) 0
def A (p : Int) (ds : List Int) := (ds.map (up p)).sum

theorem costOne {p d : Int} (hp : 3 ≤ p) (r : d%p=1%p) :
    0 ≤ up p d ∧
    (p-1)+d+p*(p-1)*up p d ≤ p*max d 0 ∧
    max d 0 ≤ 1+p*up p d ∧ ((d.natAbs:Int) ≤ p → up p d=0) := by
  have e := Int.emod_add_mul_ediv (d-1) p
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp r] at e
  let j := (d-1)/p
  have v : p*j=d-1 := by unfold j; omega
  change 0 ≤ max j 0 ∧ (p-1)+d+p*(p-1)*max j 0 ≤ p*max d 0 ∧
    max d 0 ≤ 1+p*max j 0 ∧ ((d.natAbs:Int) ≤ p → max j 0=0)
  by_cases b : j ≤ 0
  · rw [Int.max_eq_right b]
    by_cases z : j=0
    · rw [z,Int.mul_zero] at v
      rw [show d=1 by omega]
      rw [Int.max_eq_left (show (0:Int) ≤ 1 by decide),Int.mul_one,Int.mul_zero,Int.mul_zero];omega
    · have q := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (show 0 ≤ p by omega)
      rw [Int.mul_neg,Int.mul_one] at q
      rw [Int.max_eq_right (show d ≤ 0 by omega),Int.mul_zero,Int.mul_zero]
      omega
  · have q := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ p by omega)
    rw [Int.mul_one] at q
    rw [Int.max_eq_left (show 0 ≤ j by omega),Int.max_eq_left (show 0 ≤ d by omega)]
    exact ⟨by omega,by rw [show d=1+p*j by omega];grind,by omega,by omega⟩

theorem costSum {p : Int} (hp : 3 ≤ p) {ds : List Int} (r : Moves p 1 ds) :
    0 ≤ A p ds ∧
    (p-1)*(ds.length:Int)+ds.sum+p*(p-1)*A p ds ≤ p*positive ds ∧
    positive ds ≤ (ds.length:Int)+p*A p ds ∧ (BoundedBy p ds → A p ds=0) := by
  induction ds with
  | nil => simp [A,positive]
  | cons d ds ih =>
    obtain ⟨a,b,c,e⟩ := costOne hp (r d (by simp))
    obtain ⟨f,g,h,i⟩ := ih (fun x m => r x (List.mem_cons_of_mem _ m))
    have l : A p (d::ds) = up p d + A p ds := by simp [A]
    have u : positive (d::ds) = max d 0 + positive ds := by simp [positive]
    rw [l,u,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    simp only [Int.mul_add,Int.mul_one]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro s
    rw [e (s d (by simp)),i (fun x m => s x (List.mem_cons_of_mem _ m)),Int.zero_add]

theorem cost {p : Int} (hp : 3 ≤ p) {ds : List Int} (r : Moves p 1 ds)
    (len : (ds.length:Int)=p) (z : ds.sum=0) :
    0 ≤ A p ds ∧ 2*(p-1)*(1+A p ds) ≤ variation ds ∧
    variation ds ≤ 2*(p+p*A p ds) ∧ (BoundedBy p ds → A p ds=0) := by
  obtain ⟨a,b,c,d⟩ := costSum hp r
  rw [len,z] at b
  rw [len] at c
  have t := twice ds
  rw [z] at t
  have k : (p-1)*(1+A p ds) ≤ positive ds := by
    apply Int.le_of_mul_le_mul_left (a:=p) _ (by omega)
    grind
  refine ⟨a,?_,by omega,d⟩
  rw [Int.mul_assoc]
  omega

private def path (a b : Int) (xs : List Int) :=
  List.zipWith (fun x y => y-x) (a::xs) (xs++[b])

private theorem path_cons (a b t : Int) (xs : List Int) :
    path a b (t::xs)=(t-a)::path t b xs := rfl

private theorem path_span (b : Int) (xs : List Int) (t : Int) :
    ((t-b).natAbs:Int) ≤ variation (path t b xs) := by
  induction xs generalizing t with
  | nil => simp [variation,path];omega
  | cons s xs ih =>
    have v : variation (path t b (s::xs)) = ((s-t).natAbs:Int) + variation (path s b xs) :=
      by simp [path_cons,variation]
    have := ih s
    omega

private theorem path_point (a b : Int) (xs : List Int) {x : Int} (hx : x∈a::xs) :
    (x-a).natAbs+(x-b).natAbs ≤ (variation (path a b xs)).toNat ∧
    0 ≤ variation (path a b xs) := by
  induction xs generalizing a with
  | nil =>
    simp [path,variation] at *
    omega
  | cons t xs ih =>
    have u : variation (path a b (t::xs)) = ((t-a).natAbs:Int) + variation (path t b xs) :=
      by simp [path_cons,variation]
    rcases List.mem_cons.mp hx with h|h
    · subst x
      have := path_span b xs t
      omega
    · have := ih t h
      omega

private theorem path_pair (a b : Int) (xs : List Int) {x y : Int} (hx : x∈a::xs)
    (hy : y∈a::xs) :
    ((y-x).natAbs:Int)+min (((a-x).natAbs:Int)+(y-b).natAbs)
      (((a-y).natAbs:Int)+(x-b).natAbs) ≤ variation (path a b xs) := by
  induction xs generalizing a with
  | nil => simp at hx hy; simp [path,variation]; omega
  | cons t xs ih =>
    have u : variation (path a b (t::xs)) = ((t-a).natAbs:Int) + variation (path t b xs) :=
      by simp [path_cons,variation]
    rcases List.mem_cons.mp hx with e|e
    · have := path_point a b (t::xs) hy
      omega
    rcases List.mem_cons.mp hy with f|f
    · have := path_point a b (t::xs) hx
      omega
    have := ih t e f
    omega

theorem spread_variation {xs : List Int} {x y : Int} (hx : x∈xs) (hy : y∈xs) :
    2*(y-x) ≤ variation (cyclic xs) := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    have := path_pair a a xs hx hy
    change 2*(y-x) ≤ variation (path a a xs)
    omega

private theorem path_residue {a b p : Int} {xs : List Int} (r : Moves p 1 (path a b xs))
    (i : Nat) (hi : i < (a::xs).length) :
    (a::xs)[i]%p=(a+(i:Int))%p := by
  induction xs generalizing a i with
  | nil =>
    have : i=0 := by simpa using hi
    subst i
    simp
  | cons t xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [path_cons] at r
      have v := r (t-a) (by simp)
      have s : t%p=(a+1)%p := by
        calc
          _ = (a + (t-a))%p := by rw [show a+(t-a)=t by omega]
          _ = _ := by rw [Int.add_emod,v,← Int.add_emod]
      have h := ih (a:=t) (fun d m => r d (List.mem_cons_of_mem _ m)) i (by simpa using hi)
      rw [List.getElem_cons_succ,h,Int.add_emod,s,← Int.add_emod]
      congr 1
      omega

/-- A word is marked if a reversal-fixed object lies in the cycle.
Only the consequence that its weight set is negation-stable is needed. -/
structure Cycle (p : Int) where
  xs : List Int
  len : (xs.length:Int)=p
  step : Moves p 1 (cyclic xs)
  marked : Bool
  symm : marked=true → ∀ x ∈ xs, -x ∈ xs

variable {p : Int}

theorem transversal (hp : 3 ≤ p) (o : Cycle p) (r : Int) :
    ∃ x ∈ o.xs, x%p=r%p ∧ ∀ y∈o.xs, y%p=r%p → y=x := by
  have l := o.len
  have t := o.step
  cases e : o.xs with
  | nil => rw [e] at l;simp at l;omega
  | cons a xs =>
    rw [e] at l t
    have h := path_residue (b:=a) (xs:=xs) (a:=a) t
    have g := Int.emod_lt_of_pos (r-a) (show 0<p by omega)
    have n := Int.emod_nonneg (r-a) (show p≠0 by omega)
    let i := ((r-a)%p).toNat
    have hi : i < (a::xs).length := by unfold i;omega
    have vi : (i:Int)=(r-a)%p := by unfold i;omega
    have v : (a::xs)[i]%p=r%p := by
      rw [h i hi,vi,Int.add_emod_emod,show a+(r-a)=r by omega]
    refine ⟨(a::xs)[i],List.getElem_mem hi,v,?_⟩
    intro y m z
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
    rw [h j hj] at z
    have c : (j:Int)=(r-a)%p := by
      calc
        _ = ((a+(j:Int))-a)%p := by
          rw [show a+(j:Int)-a=(j:Int) by omega, Int.emod_eq_of_lt (by omega) (by omega)]
        _ = _ := by rw [Int.sub_emod,z,←Int.sub_emod]
    have : j=i := by omega
    subst j
    rfl

def Wide (o : Cycle p) (b : Int) := ∃ x∈o.xs, ∃ y∈o.xs, b ≤ y-x

def excess (o : Cycle p) := A p (cyclic o.xs)
def total (o : Cycle p) := variation (cyclic o.xs)

theorem estimates (hp : 3 ≤ p) (o : Cycle p) :
    0 ≤ excess o ∧ 2*(p-1)*(1+excess o) ≤ total o ∧
    total o ≤ 2*(p+p*excess o) ∧ (BoundedBy p (cyclic o.xs) → excess o=0) := by
  exact cost hp o.step (by rw [(countCycle _).2,o.len]) (countCycle _).1

theorem wide_excess (hp : 3 ≤ p) (o : Cycle p) {a : Int}
    (w : Wide o (p+p*a+1)) : a+1 ≤ excess o := by
  obtain ⟨x,hx,y,hy,b⟩ := w
  have v : 2*(y-x) ≤ total o := spread_variation hx hy
  have u := (estimates hp o).2.2.1
  apply Classical.byContradiction
  intro t
  have := Int.mul_le_mul_of_nonneg_left (show excess o ≤ a by omega) (show 0 ≤ p by omega)
  omega

theorem longJump (hp : 3 ≤ p) (o : Cycle p) (w : Wide o (p+1)) :
    ∃ d∈cyclic o.xs, p+1 ≤ (d.natAbs:Int) := by
  have a := wide_excess hp o (a:=0) (by simpa using w)
  apply Classical.byContradiction
  intro h
  have z := (estimates hp o).2.2.2 (fun d m => by
    have : ¬p+1 ≤ (d.natAbs:Int) := fun b => h ⟨d,m,b⟩
    omega)
  omega

/-- Each end of the support has a missing neighbour. -/
def Ends (K : Int) (o : Cycle p) :=
  ∀ x∈o.xs, -K ≤ x ∧ x ≤ K ∧ x ≠ -K+1 ∧ x ≠ K-1

theorem endsWide (hp : 3 ≤ p) {o : Cycle p} {K : Int} (e : Ends K o)
    (m : -K∈o.xs ∨ K∈o.xs) : Wide o (p+1) := by
  rcases m with m|m
  · obtain ⟨x,hx,r,_⟩ := transversal hp o (-K+1)
    have t := e x hx
    have g := gap (x:=-K+1+p) (d:=x) (p:=p) (by rw [Int.add_emod_right,r])
    have j := gap r
    exact ⟨-K,m,x,hx,by omega⟩
  · obtain ⟨x,hx,r,_⟩ := transversal hp o (K-1)
    have t := e x hx
    have g := gap r
    have j := gap (x:=K-1+p) (d:=x) (p:=p) (by rw [Int.add_emod_right,r])
    exact ⟨x,hx,K,m,by omega⟩

#print axioms cost
#print axioms spread_variation
#print axioms transversal
#print axioms wide_excess
#print axioms longJump
#print axioms endsWide

theorem noRepeats (o : Cycle p) : o.xs.Nodup := by
  have l := o.len
  have t := o.step
  cases e : o.xs with
  | nil => simp
  | cons a xs =>
    rw [e] at l t
    have h := path_residue (b:=a) (xs:=xs) (a:=a) t
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj u f
    have v := h i hi
    rw [f,h j hj] at v
    have w : (j:Int)%p=(i:Int)%p := by
      calc
        _ = (a+j-a)%p := by rw [show a+(j:Int)-a=(j:Int) by omega]
        _ = (a+i-a)%p := by rw [Int.sub_emod,v,←Int.sub_emod]
        _ = _ := by rw [show a+(i:Int)-a=(i:Int) by omega]
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at w
    omega

#print axioms noRepeats
end OPAC.Variation
