import CoreStats
namespace OPAC.Core
def can (x : Nat) (xs : Shape) :=
  let t := x + xs.length
  t < 10 || (beads xs).contains (t-10)

theorem bnd (xs : Shape) (x : Nat) (h : Valid x xs) (t : Nat) (m : t ∈ beads xs) :
    t < x + xs.length := by
  induction xs generalizing x with
  | nil => simp [beads] at m
  | cons y ys ih =>
    simp only [beads,List.mem_cons] at m
    simp only [Valid] at h
    simp only [List.length_cons]
    rcases m with rfl|m
    · omega
    · have := ih y h.2.2 m
      omega

theorem check (xs : Shape) (x : Nat) (h : Valid x xs) :
    isCore (x::xs) = (isCore xs && can x xs) := by
  apply Bool.eq_iff_iff.mpr
  simp [isCore, can, beads, List.all_eq_true]
  constructor
  · rintro ⟨e,m⟩
    constructor
    · intro t ht
      have := bnd xs x h t ht
      rcases m t ht with f|g|g
      · exact .inl f
      · omega
      · exact .inr g
    · rcases e with f|g|g
      · exact .inl f
      · left;omega
      · exact .inr g
  · rintro ⟨m,e⟩
    exact ⟨e.imp_right Or.inr, fun t ht => (m t ht).imp_right Or.inr⟩

def fast : Nat → Nat → Nat → List Shape
| 0,_,_ => []
| _+1,0,_ => [[]]
| _+1,_+1,0 => []
| f+1,n+1,b+1 =>
  (if b ≤ n then ((fast f (n-b) (b+1)).filter (can (b+1))).map ((b+1)::·) else []) ++ fast f (n+1) b

theorem fast_eq (f n b : Nat) (h : n+b<f) :
    fast f n b = (enumP f n b).filter isCore := by
  induction f generalizing n b with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [fast,enumP,List.filter_append,ih _ b (by omega)]
        by_cases e : b ≤ n
        · rw [ite_eq_left e,ite_eq_left e,ih _ _ (by omega),List.filter_map,List.filter_filter]
          congr 2
          apply List.filter_congr
          intro xs m
          rw [Bool.and_comm]
          exact (check xs _ (((spec _ _ _ _ (by omega)).mp m).1)).symm
        · rw [ite_eq_right e,ite_eq_right e,List.filter_nil]

def computed (n : Nat) := fast (2*n+1) n n

theorem computed_eq (n : Nat) : computed n = cores n := fast_eq _ _ _ (by omega)

end OPAC.Core
