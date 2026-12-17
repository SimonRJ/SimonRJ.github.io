import Inventory

/-! Local contributions to the cycle counts for each distinct periodic stream. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ}

def rootLength (w : Stream) : ℕ :=
  if h : ∃ q, 0<q ∧ Shift q w = w then Nat.find h else 0

theorem root_tape (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    rootLength (tape S x) = primitive S x := by
  rw [rootLength,dif_pos (tape_periodic S x)]
  rfl

def ones (w : Stream) := weight w (rootLength w)

def fiber (S : Finset (Fin (n+1))) (w : Stream) :=
  univ.filter (fun i => tape S i = w)

theorem mem_fiber (S : Finset (Fin (n+1))) (w : Stream) (x : Fin (n+1)) :
    x∈fiber S w ↔ tape S x=w := by simp [fiber]

theorem fiber_size (S : Finset (Fin (n+1))) (w : Stream) :
    (fiber S w).card = (inventory S).val.count w := by
  change _ = (bag (tape S)).count w
  rw [bag_count,Fintype.card_subtype]
  rfl

theorem paired_fiber (A : Finset (Fin (n+1))) (f : Fin (n+1) → Fin (n+1))
    (cls : ∀ i∈A, f i∈A) (ret : ∀ i∈A, f (f i) = i)
    (bound : ∀ i∈A, ∀ j∈A, f i=i → f j=j → i=j) :
    (A.filter (fun i => f i=i)).card=A.card%2 := by
  let L := A.filter (fun i => i<f i)
  let R := A.filter (fun i => f i<i)
  let U := A.filter (fun i => f i=i)
  have eq : L.card=R.card := by
    apply card_bij (fun i _ => f i)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨cls i a,(ret i a).symm ▸ b⟩
    · intro i hi j hj e
      have u := congrArg f e
      rwa [ret _ (mem_filter.mp hi).1,ret _ (mem_filter.mp hj).1] at u
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact ⟨f j,mem_filter.mpr ⟨cls j a,by rw [ret j a];exact b⟩,ret j a⟩
  have partition : L.card + R.card + U.card = A.card := by
    unfold L R U
    rw [card_filter,card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
    calc
      _ = ∑ _i ∈ A, 1 := by
        apply sum_congr rfl
        intro i _
        split_ifs <;> omega
      _ = _ := by simp
  have sm : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact bound i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  change U.card=A.card%2
  omega

def singles (w : Stream) (b : ℕ) := if ones w%2=0 then b else b%2

/-- Number of points over w on cycles of undoubled primitive length. -/
theorem singles_count (S : Finset (Fin (n+1))) (w : Stream) :
    ((fiber S w).filter (fun i => period (encode S) i = rootLength w)).card =
      singles w (fiber S w).card := by
  unfold singles
  split
  · rename_i even
    have eq : (fiber S w).filter (fun i => period (encode S) i = rootLength w) = fiber S w := by
      apply filter_true_of_mem
      intro i hi
      have e := (mem_fiber _ _ _).mp hi
      rw [←e,root_tape]
      unfold ones at even
      rw [←e,root_tape] at even
      exact (cycle_rule S i).resolve_right (fun h => by omega)
    rw [eq]
  rename_i odd
  let q := rootLength w
  let F := (encode S)^[q]
  have info (i) (hi : i ∈ fiber S w) :
      Shift q (tape S i) = tape S i ∧ 0<q ∧ q ≤ period (encode S) i := by
    have e := (mem_fiber _ _ _).mp hi
    unfold q
    rw [←e,root_tape]
    exact ⟨(primitive_spec _ _).2,(primitive_spec _ _).1,primitive_le _ _⟩
  have same : (fiber S w).filter (fun i => period (encode S) i = rootLength w) =
      (fiber S w).filter (fun i => F i=i) := by
    ext i
    simp only [mem_filter]
    apply and_congr_right
    intro hi
    obtain ⟨_,p,l⟩ := info i hi
    constructor
    · intro e
      unfold F q
      rw [←e]
      exact (period_spec _ _).2.2
    intro e
    exact le_antisymm (period_min _ _ _ p e) l
  rw [same]
  apply paired_fiber
  · intro i hi
    rw [mem_fiber]
    unfold F
    rw [tape_shift,(info i hi).1,(mem_fiber _ _ _).mp hi]
  · intro i hi
    unfold F
    rw [←Function.iterate_add_apply,←two_mul]
    exact double_fixed (info i hi).1
  intro i hi j hj fi fj
  have eq := (mem_fiber _ _ _).mp hi
  have e := (mem_fiber _ _ _).mp hj
  apply odd_fixed_unique (eq.trans e.symm) _ fi fj
  rw [eq]
  unfold ones at odd
  unfold q
  omega

/-- The number of points in length d from a single distinct word, which
occurs with multiplicity b. This is a point count, before division by d. -/
def points (w : Stream) (b d : ℕ) :=
  (if rootLength w=d then singles w b else 0) +
    (if 2*rootLength w=d then b-singles w b else 0)

theorem point_count (S : Finset (Fin (n+1))) (w : Stream) (d : ℕ) :
    ((stratum (encode S) d).filter (fun i => tape S i=w)).card =
      points w ((inventory S).val.count w) d := by
  let A := fiber S w
  let f := period (encode S)
  let q := rootLength w
  have split : (stratum (encode S) d).filter (fun i => tape S i=w) =
      A.filter (fun i => f i=d) := by
    ext i
    simp [A,f,fiber,stratum,and_comm]
  have allowed (i) (hi : i∈A) : 0<q ∧ (f i=q ∨ f i=2*q) := by
    have eq := (mem_fiber _ _ _).mp hi
    unfold q
    rw [←eq,root_tape]
    exact ⟨(primitive_spec _ _).1,(cycle_rule S i).imp_right And.left⟩
  have num : (A.filter (fun i => f i=q)).card = singles w A.card := singles_count S w
  have sum : (A.filter (fun i => f i=q)).card +
      (A.filter (fun i => f i≠q)).card = A.card := by
    have h := sum_filter_add_sum_filter_not A (fun i => f i=q) (fun _ => (1:ℕ))
    simpa using h
  rw [split,←fiber_size]
  change (A.filter (fun i => f i=d)).card =
    (if q=d then singles w A.card else 0)+(if 2*q=d then A.card-singles w A.card else 0)
  by_cases zero : A=∅
  · simp [zero,singles]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr zero
  have pos := (allowed _ hx).1
  by_cases e : q=d
  · subst d
    rw [if_pos rfl,if_neg (by omega : ¬2*q=q),add_zero,num]
  rw [if_neg e,zero_add]
  split
  · rename_i t
    have eq : A.filter (fun i => f i=d) = A.filter (fun i => f i≠q) := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      have := allowed i hi
      omega
    rw [eq]
    omega
  have eq : A.filter (fun i => f i=d) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro i hi
    obtain ⟨hi,a⟩ := mem_filter.mp hi
    have := allowed i hi
    omega
  simp [eq]

#print axioms paired_fiber
#print axioms singles_count
#print axioms point_count
end
end Valley
