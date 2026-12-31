import VariationProfiles
import TailCounts

/-! Ordinary rank and ordinary crank on the certified partition enumeration. -/
namespace OPAC.Variation
open OPAC.Port

def crank (x : Shape) : Int :=
  let u := x.count 1
  if u=0 then (x.headD 0:Int)
  else ((x.filter (fun a => decide (u<a))).length:Int)-u

private theorem colRows (n : Nat) : Valid 1 (List.replicate n 1) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [List.replicate_succ];exact ⟨by decide,by decide,ih⟩

private theorem column {x : Shape} (h : Valid 1 x) :
    x=List.replicate x.sum 1 := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨p,b,q⟩ := h
    have : a=1 := by omega
    subst a
    rw [List.sum_cons,Nat.add_comm,List.replicate_succ]
    exact congrArg _ (ih q)

private theorem sizeLen (x : Shape) {b : Nat} (h : Valid b x) :
    x.length ≤ x.sum := by
  induction x generalizing b with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨p,_,q⟩ := h
    have := ih q
    simp only [List.length_cons,List.sum_cons]
    omega

theorem extremeShapes {n : Nat} (g : 4 ≤ n) {x : Shape} (m : x∈parts n) :
    (x=[n] ∧ rank x=(n:Int)-1 ∧ crank x=n) ∨
    (x=List.replicate n 1 ∧ rank x=1-(n:Int) ∧ crank x= -(n:Int)) ∨
    (3-(n:Int)≤rank x ∧ rank x≤(n:Int)-3 ∧
      2-(n:Int)≤crank x ∧ crank x≤(n:Int)-2) := by
  obtain ⟨v,e⟩ := (partsEq n x).mp m
  cases x with
  | nil => simp at e;omega
  | cons a xs =>
    obtain ⟨ap,_,vx⟩ := v
    by_cases q : a=1
    · subst a
      have f : 1::xs=List.replicate n 1 := by
        rw [←e];exact column ⟨by decide,by decide,vx⟩
      refine .inr (.inl ⟨f,?_,?_⟩)
      · have l := congrArg List.length f
        simp only [List.length_cons,List.length_replicate] at l
        simp [rank];omega
      · rw [f]
        have w : (List.replicate n 1).count 1=n := by simp
        have z : (List.replicate n 1).filter (fun a => decide (n<a))=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro t b
          obtain ⟨_,rfl⟩ := List.mem_replicate.mp b
          simp;omega
        simp [crank,w,z,show n≠0 by omega]
    cases xs with
    | nil =>
      simp at e;subst a
      left
      simp [rank,crank,q]
    | cons b ys =>
      obtain ⟨bp,_,vy⟩ := vx
      have l := sizeLen _ vy
      simp only [List.sum_cons] at e
      apply Or.inr
      apply Or.inr
      have r : rank (a::b::ys)=(a:Int)-(ys.length+2:Int) := by simp [rank];omega
      rw [r]
      refine ⟨by omega,by omega,?_⟩
      have u : (a::b::ys).count 1≤n-2 := by
        rw [List.count_cons]
        have t : (a==1)=false := by simp [q]
        rw [t]
        have k := List.count_le_length (a:=1) (l:=b::ys)
        simp only [List.length_cons] at k
        simp;omega
      unfold crank
      dsimp only
      split
      · rename_i c
        have w : b≠1 := by
          intro f
          have j := List.count_eq_zero.mp c
          simp [f] at j
        simp;omega
      · have w := List.length_filter_le (fun t => decide ((a::b::ys).count 1<t)) (a::b::ys)
        simp only [List.length_cons] at w
        omega

private theorem uniqueWeight {n : Nat} {f : Shape → Int} {x : Shape} {k : Int}
    (m : x∈parts n) (v : f x=k) (u : ∀ y∈parts n, f y=k → y=x) :
    ((parts n).map f).count k=1 := by
  have t := Tail.ndParts n
  have aux (ys : List Shape) (h : ys.Nodup) (w : x∈ys)
      (sub : ∀ y∈ys, f y=k → y=x) : (ys.map f).count k=1 := by
    induction ys with
    | nil => simp at w
    | cons a ys ih =>
      rw [List.map_cons,List.count_cons]
      have q := List.nodup_cons.mp h
      have s := fun y hy => sub y (List.mem_cons_of_mem a hy)
      by_cases b : a=x
      · subst a
        have z : k∉ys.map f := by
          intro m
          obtain ⟨y,hy,g⟩ := List.mem_map.mp m
          exact q.1 (s y hy g ▸ hy)
        simp [v,List.count_eq_zero_of_not_mem z]
      · have r : f a≠k := fun e => b (sub a (by simp) e)
        have j : x∈ys := (List.mem_cons.mp w).resolve_left (Ne.symm b)
        simp [r,ih q.2 j s]
  exact aux _ t m u

theorem inventories {n : Nat} (g : 4 ≤ n) :
    Profile ((n:Int)-1) ((parts n).map rank) ∧ Profile n ((parts n).map crank) := by
  have low : List.replicate n 1∈parts n := by
    apply (partsEq _ _).mpr
    exact ⟨(cap (colRows n)).1,by simp⟩
  have high : [n]∈parts n := by
    apply (partsEq _ _).mpr
    exact ⟨⟨by omega,Nat.le_refl _,trivial⟩,by simp⟩
  have neq : List.replicate n 1≠[n] := by
    intro e;have := congrArg List.length e;simp at this;omega
  have a : rank (List.replicate n 1)=1-(n:Int) := by
    rcases n with _|n
    · omega
    · simp [rank,List.replicate_succ]
  have b : rank [n]=(n:Int)-1 := by simp [rank]
  have c : crank (List.replicate n 1)= -(n:Int) := by
    have := extremeShapes g low
    omega
  have d : crank [n]=(n:Int) := by simp [crank,show n≠1 by omega]
  constructor
  · constructor
    · intro t m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      have := extremeShapes g mx
      omega
    · apply uniqueWeight low (by omega)
      intro y m z
      rcases extremeShapes g m with h|h|h
      · omega
      · exact h.1
      · omega
    · apply uniqueWeight high b
      intro y m z
      rcases extremeShapes g m with h|h|h
      · exact h.1
      · omega
      · omega
  · constructor
    · intro t m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      have := extremeShapes g mx
      omega
    · apply uniqueWeight low c
      intro y m z
      rcases extremeShapes g m with h|h|h
      · omega
      · exact h.1
      · omega
    · apply uniqueWeight high d
      intro y m z
      rcases extremeShapes g m with h|h|h
      · exact h.1
      · omega
      · omega

#print axioms extremeShapes
#print axioms inventories
end OPAC.Variation
