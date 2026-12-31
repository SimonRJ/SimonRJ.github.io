import Reflect
namespace Strip
open OPAC
-- Row and column numbers start at 1.
def row (x : Shape) (i : Nat) := x[i]?.getD 0
theorem insideBox {x : Shape} {w h : Nat} (v : Valid w x) (b : x.length ≤ h) :
    x.sum ≤ h*w ∧ (x.sum=h*w → 0<w → x=List.replicate h w) := by
  induction h generalizing x with
  | zero => simp at b;subst x;simp
  | succ h ih =>
    cases x with
    | nil => simp [Nat.succ_mul];omega
    | cons a t =>
      rw [List.length_cons] at b
      obtain ⟨p,f,u⟩ := v
      obtain ⟨e,d⟩ := ih (mono u f) (by omega)
      rw [Nat.succ_mul,List.sum_cons]
      refine ⟨by omega,?_⟩
      intro z q
      rw [List.replicate_succ,d (by omega) q,show a=w by omega]
theorem containsBox {x : Shape} {w h : Nat} (v : IsPart x) (p : 0<w) (q : w≤row x h) :
    w≤width x ∧ (h+1)*w≤x.sum ∧ (x.sum=(h+1)*w → x=List.replicate (h+1) w) := by
  induction h generalizing x with
  | zero =>
    cases x with
    | nil => simp [row] at q;omega
    | cons a t =>
      change w≤a at q
      have nil : t.sum=0 → t=[] := by
        cases t with
        | nil => simp
        | cons b l => have := v.2.2.1;simp;omega
      rw [List.sum_cons,Nat.one_mul]
      exact ⟨q,by omega,fun e => by rw [nil (by omega),show a=w by omega];rfl⟩
  | succ h ih =>
    cases x with
    | nil => simp [row] at q;omega
    | cons a t =>
      simp [row] at q
      obtain ⟨b,e⟩ := cap (xs:=t) v.2.2
      obtain ⟨f,g,k⟩ := ih b q
      rw [List.sum_cons,Nat.succ_mul]
      refine ⟨show w≤a by omega,by omega,?_⟩
      intro z;rw [List.replicate_succ,k (by omega),show a=w by omega]
theorem rectangle {x : Shape} {w h : Nat} (v : IsPart x) (p : 0<w)
    (size : x.sum=(h+1)*w) (changeBox : x≠List.replicate (h+1) w) :
    row x h < w ∧ (w<width x ∨ h+1<x.length) := by
  constructor
  · apply Classical.byContradiction;intro a
    exact changeBox ((containsBox v p (by omega : w≤row x h)).2.2 size)
  · apply Classical.byContradiction;intro a
    exact changeBox ((insideBox (mono v (by omega : width x≤w)) (by omega : x.length≤h+1)).2 size p)
#print axioms rectangle
