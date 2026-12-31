import CrankOperators
import MixedAugment
import DissectRank

/-! Finite signed expansions of the Euler operators. -/
namespace OPAC.Crank.Op
open Beads (Strict)
open Dissect (total sigma)
set_option maxHeartbeats 1500000

def subsets : Nat → List Shape
| 0 => [[]]
| k+1 => subsets k ++ (subsets k).map (List.cons (k+1))

theorem subMem (k : Nat) (a : Shape) : a∈subsets k ↔ Strict a ∧ width a≤k := by
  induction k generalizing a with
  | zero =>
    cases a <;> simp [subsets,width,Strict] <;> omega
  | succ k ih =>
    rw [subsets,List.mem_append,List.mem_map,ih]
    cases a with
    | nil => simp [Strict,width]
    | cons b l =>
      simp [Strict,width,ih]
      by_cases h : Strict l <;> simp [h] <;> omega

theorem subND (k : Nat) : (subsets k).Nodup := by
  induction k with
  | zero => simp [subsets]
  | succ k ih =>
    refine List.nodup_append.mpr ⟨ih,List.Pairwise.map _ (R:=fun a b => a≠b) ?_ ih,?_⟩
    · intros;simp_all
    · intro x h y g e
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp g
      subst x
      have := ((subMem k _).mp h).2
      simp [width] at this;omega

variable {X Y : Type}

def rect (l : List X) (r : List Y) := l.flatMap fun x => r.map (Prod.mk x)

theorem rectMem (l : List X) (r : List Y) (x : X) (y : Y) :
    (x,y)∈rect l r ↔ x∈l ∧ y∈r := by simp [rect]

theorem rectND {l : List X} {r : List Y} (hl : l.Nodup) (hr : r.Nodup) :
    (rect l r).Nodup := by
  apply Dissect.ndFlat _ _ hl
  · intro x;apply List.Pairwise.map _ (R:=fun a b => a≠b) _ hr
    intros;simp_all
  · intro a b z ha hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,_,g⟩ := List.mem_map.mp hb
    exact (Prod.mk.inj g).1.symm

theorem rectTotal (l : List X) (r : List Y) (f : X × Y → Int) :
    total (rect l r) f = total l (fun x => total r (fun y => f (x,y))) := by
  rw [rect,Dissect.totalFlat]
  simp only [total,List.map_map,Function.comp_def]

theorem mulTotal (l : List X) (a : Int) (f : X → Int) :
    a*total l f = total l (fun x => a*f x) := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [Int.mul_add,ih]

theorem totalEq (l : List X) {f g : X → Int} (h : ∀ x, f x=g x) :
    total l f=total l g := by rw [funext h]

theorem totalNeg (l : List X) (f : X → Int) :
    total l (fun x => -f x) = -total l f := by
  simpa using (mulTotal l (-1) f).symm

theorem signedCancel (l : List X) (nd : l.Nodup) (w : X → Int) (f : X → X)
    (h : ∀ x ∈ l, w x≠0 → f x∈l ∧ f (f x)=x ∧ w (f x)= -w x) :
    total l w = 0 := by
  let g (x : X) := if w x=0 then x else f x
  have u (x : X) (a : x∈l) : g x∈l ∧ g (g x)=x ∧ w (g x)= -w x := by
    by_cases e : w x=0
    · simp [g,e,a]
    · obtain ⟨b,c,d⟩ := h x a e
      simp [g,e,b,c,d]
  have p := Dissect.permute nd g (fun x a => ⟨(u x a).1,(u x a).2.1⟩)
  have b : total (l.map g) w=total l w := Dissect.totalPerm p w
  have z : total (l.map g) w=total l (fun x => -w x) := by
    unfold total;rw [List.map_map,List.map_congr_left (f:=w ∘ g) (g:=fun x => -w x)
      (fun x a => (u x a).2.2)]
  rw [b,totalNeg] at z
  omega

theorem sigmaAdd (a b : Int) : sigma (a+b)=sigma a*sigma b := by
  unfold sigma;split <;> split <;> split <;> omega

def action (z : Int) (f : S) (n i : Int) (x : Shape) :=
  sigma x.length * f (n-x.sum) (i-z*x.length)

theorem expansion (z : Int) (k : Nat) (f : S) (n i : Int) :
    E z k f n i = total (subsets k) (action z f n i) := by
  induction k generalizing n i with
  | zero => simp [E,subsets,total,action,sigma]
  | succ k ih =>
    rw [E,atom,ih,ih,subsets]
    have eq : (action z f n i ∘ List.cons (k+1)) =
        (fun x => -action z f (n-(k+1:Nat)) (i-z) x) := by
      funext x
      simp only [Function.comp_apply,action,List.length_cons,List.sum_cons,
                 Int.natCast_add,Int.natCast_one,sigmaAdd]
      have h : sigma 1= -1 := by decide
      rw [h,show i-z*((x.length:Int)+1)=i-z-z*x.length by grind]
      rw [show n-((k:Int)+1+x.sum)=n-(k+1)-x.sum by omega]
      grind
    simp only [total,List.map_append,List.map_map,List.sum_append,eq]
    have := totalNeg (subsets k) (action z f (n-(k+1:Nat)) (i-z))
    unfold total at this
    omega

#print axioms expansion
end OPAC.Crank.Op
