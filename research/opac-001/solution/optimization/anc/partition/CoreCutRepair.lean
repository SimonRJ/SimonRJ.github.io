import CoreCutLower
namespace OPAC.Core.Cut
open List

variable {F : Type}

theorem walk_append (s : Int) (l r : List F) :
    walk s (l++r)=walk s l ++ walk (s+l.length) r := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons a l ih =>
    rw [List.cons_append,walk,ih,walk,List.cons_append,List.length_cons,
      show s+1+(l.length:Int) = s+((l.length+1:Nat):Int) by omega]

theorem lineLeft (s : Int) (x : F) (n : Nat) :
    interval (n+1) (x,s) = (x,s)::interval n (x,s+1) := by
  simp [interval,List.replicate_succ,walk]

theorem lineRight (s : Int) (x : F) (n : Nat) :
    interval (n+1) (x,s) = interval n (x,s) ++ [(x,s+n)] := by
  simp [interval,List.replicate_succ',walk_append,walk]

/-- Here p = k+3. -/
def pair (k : Nat) (t : Int) (x y : F) : List (Cycle F) :=
  [⟨t-1,x,List.replicate (k+2) y⟩,⟨t+1,x,List.replicate k x ++ [y,x]⟩]

def triple (t : Int) (x y : F) := [(x,t-1),(x,t+1),(y,t)]

theorem pair_size (k : Nat) (t : Int) (x y : F) : Sizes (k+3) (pair k t x y) := by
  simp [Sizes,pair,Size]

theorem pair_walk (k : Nat) (t : Int) (x y : F) :
    (pair k t x y).flatMap sites =
    ((x,t-1)::interval (k+2) (y,t)) ++
      (interval (k+1) (x,t+1) ++ [(y,t+(k+2:Nat)),(x,t+(k+3:Nat))]) := by
  unfold pair
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,sites]
  rw [show x::(List.replicate k x ++ [y,x]) =
      List.replicate (k+1) x ++ [y,x] by rw [List.replicate_succ,List.cons_append],walk_append,
      List.length_replicate,show t+1+((k+1:Nat):Int)=t+((k+2:Nat):Int) by omega]
  simp only [interval,walk,Int.sub_add_cancel,show t+((k+2:Nat):Int)+1=t+((k+3:Nat):Int) by omega]

variable [DecidableEq F]
theorem pair_identity (k : Nat) (t : Int) (x y : F) :
    ((pair k t x y).flatMap sites ++ interval (k+3) (x,t)).Perm
    (expand (k+3) (triple t x y)) := by
  rw [pair_walk,expand,triple]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [lineLeft (t-1) x (k+2),Int.sub_add_cancel,
    lineRight t y (k+2),lineRight (t+1) x (k+2),lineRight (t+1) x (k+1),
    lineRight t x (k+2),lineLeft t x (k+1),
    show t+1+((k+2:Nat):Int) = t+((k+3:Nat):Int) by omega,
    show t+1+((k+1:Nat):Int) = t+((k+2:Nat):Int) by omega]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

theorem path_replicate (n : Nat) (a b : F) :
    path a (List.replicate n a) b=step a b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,path,ih];simp [step]

theorem pair_cost (k : Nat) (t : Int) (x y : F) (e : y≠x) :
    total variableRow (pair k t x y)=2 ∧ total changes (pair k t x y)=4 := by
  constructor
  · have h : ¬ ∀ b ∈ List.replicate k x ++ [y,x], b=x := fun g => e (g y (by simp))
    simp [total,variableRow,pair,e]
    rw [ite_eq_right h];decide
  · simp only [pair,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,changes]
    rw [List.replicate_succ,path,path_replicate,pathAppend,path_replicate]
    simp [path,step,e,Ne.symm e]

def plain (k : Nat) (z : F × Int) : Cycle F := ⟨z.2,z.1,List.replicate (k+2) z.1⟩

omit [DecidableEq F] in
theorem plain_size (k : Nat) (z : F × Int) : Size (k+3) (plain k z) := by
  simp [Size,plain]
omit [DecidableEq F] in
theorem plain_eq (k : Nat) (z : F × Int) : sites (plain k z)=interval (k+3) z := by
  simp [sites,plain,interval,List.replicate_succ]
theorem plain_cost (k : Nat) (z : F × Int) :
    variableRow (plain k z)=0 ∧ changes (plain k z)=0 := by
  simp [variableRow,plain,changes,path_replicate,step]

#print axioms pair_identity
#print axioms pair_cost
end OPAC.Core.Cut
