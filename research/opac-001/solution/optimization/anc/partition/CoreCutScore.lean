import CorePadding
namespace OPAC.Core.Cut
open List

/-- Difference of this potential on consecutive weights gives a
dual inequality for every interval with an arbitrary subset selected. -/
def mark (p t i : Int) :=
  if i%p=t%p then (if i≤t then (-1:Int) else 1) else 0

def point (p t i : Int) := mark p t i - mark p t (i+1)

theorem near {p a b : Int} (h : a%p=b%p) (l : a≤b) (u : b<a+p) : a=b := by
  have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

theorem markShift {p : Int} (t s : Int) (h : 2≤p) :
    mark p t s - mark p t (s+p) = if s=t then -2 else 0 := by
  unfold mark
  rw [Int.add_emod_right]
  by_cases e : s=t
  · simp [e];omega
  · rw [ite_eq_right e]
    split
    · rename_i w
      by_cases k : s≤t
      · have : s+p≤t := by
          apply Classical.byContradiction;intro g
          exact e (near w k (by omega))
        rw [ite_eq_left k,ite_eq_left this];omega
      · rw [ite_eq_right k,ite_eq_right (by omega)];omega
    · omega

theorem positive {p : Int} (t i : Int) (h : 2≤p) (u : 0<point p t i) :
    point p t i = 1 ∧ ((i%p=t%p ∧ t<i) ∨ ((i+1)%p=t%p ∧ i+1≤t)) := by
  have n : i%p=t%p → (i+1)%p=t%p → False := by
    intro a b
    have := near (a.trans b.symm) (by omega) (by omega)
    omega
  unfold point mark at *
  split <;> split <;> try split
  all_goals first | omega | split <;> omega

theorem sole {p t i j : Int} (h : 2≤p)
    (u : 0<point p t i) (v : 0<point p t j) (w : i<j) (b : j<i+p) : False := by
  rcases (positive _ _ h u).2 with ⟨a,g⟩|⟨a,g⟩ <;>
    rcases (positive _ _ h v).2 with ⟨c,k⟩|⟨c,k⟩
  · have := near (a.trans c.symm) (by omega) (by omega);omega
  · omega
  · have := near (a.trans c.symm) (by omega) (by omega);omega
  · have := near (a.trans c.symm) (by omega) (by omega);omega

variable {F : Type}
def walk : Int → List F → List (F × Int)
| _,[] => []
| s,a::l => (a,s)::walk (s+1) l

def interval (p : Nat) (z : F × Int) := walk z.2 (List.replicate p z.1)
def expand (p : Nat) (l : List (F × Int)) := l.flatMap (interval p)

def price [DecidableEq F] (p t : Int) (x : F) (z : F × Int) :=
  if z.1=x then point p t z.2 else 0

variable [DecidableEq F]

theorem priceWalk (p t s : Int) (x a : F) (l : List F) (h : ∀ b∈l, b=a) :
    total (price p t x) (walk s l) =
      if a=x then mark p t s - mark p t (s+l.length) else 0 := by
  induction l generalizing s with
  | nil => simp [walk,total]
  | cons b l ih =>
    rw [walk,total_cons,ih _ (fun c m => h c (by simp [m])),h b (by simp)]
    simp only [price,point,List.length_cons,Int.natCast_add,Int.natCast_one,
      show s+1+(l.length:Int)=s+(l.length+1:Int) by omega]
    split <;> omega

theorem priceInterval {p : Nat} (t : Int) (x : F) (z : F × Int) (h : 2≤p) :
    total (price p t x) (interval p z) = if z=(x,t) then -2 else 0 := by
  rw [interval,priceWalk _ _ _ _ z.1 _ (by simp),List.length_replicate,
    markShift _ _ (by omega)]
  obtain ⟨a,s⟩ := z
  simp only [Prod.mk.injEq]
  split <;> simp_all

theorem priceExpand {p : Nat} (t : Int) (x : F) (l : List (F × Int)) (h : 2≤p) :
    total (price p t x) (expand p l) = -2*(l.count (x,t):Int) := by
  induction l with
  | nil => simp [expand,total]
  | cons z l ih =>
    rw [show expand p (z::l)=interval p z ++ expand p l from List.flatMap_cons,
      total_append,priceInterval _ _ _ h,ih,List.count_cons]
    simp only [beq_iff_eq]
    split <;> omega

theorem walkNonpos (p t s : Int) (x : F) (l : List F)
    (h : ∀ i, s≤i → i<s+l.length → point p t i≤0) :
    total (price p t x) (walk s l) ≤ 0 := by
  induction l generalizing s with
  | nil => simp [total,walk]
  | cons a l ih =>
    rw [List.length_cons] at h
    have u := ih (s+1) (by intro i v w;exact h i (by omega) (by omega))
    have := h s (by omega) (by omega)
    rw [walk,total_cons,price];dsimp only
    split <;> omega

theorem walkBound {p : Int} (t s : Int) (x : F) (l : List F)
    (h : 2≤p) (w : (l.length:Int)≤p) :
    total (price p t x) (walk s l) ≤ 1 := by
  induction l generalizing s with
  | nil => simp [total,walk]
  | cons a l ih =>
    rw [List.length_cons] at w
    rw [walk,total_cons,price];dsimp only
    by_cases g : 0<point p t s
    · have v := walkNonpos p t (s+1) x l (by
        intro i b k
        apply Classical.byContradiction;intro u
        exact sole h g (by omega : 0<point p t i) (by omega) (by omega))
      have := (positive _ _ h g).1
      split <;> omega
    · have := ih (s+1) (by omega)
      split <;> omega

#print axioms priceExpand
#print axioms walkBound
end OPAC.Core.Cut
