import MidPL

/-! Greedy choice of rounding orders, one sign per coordinate block. -/
namespace MidPL
open Finset
set_option maxHeartbeats 900000

/-- The block widths are encoded as w−1, so that every block has at
least one coordinate. err is twice the signed midpoint error accumulated
by the first output. left counts the other coordinates in the current block. -/
structure State where
  err : ℤ
  up : Bool
  left : ℕ
  future : List ℕ

/-- After the given widths have been consumed, continue with singleton blocks. -/
def start (δ : ℤ) (w : List ℕ) : State :=
  ⟨δ,decide (δ<0),w.headD 0,w.tail⟩

def jump (up : Bool) (a b : ℤ) : ℤ :=
  if up then 2*((a+b+1)/2)-(a+b) else 2*((a+b)/2)-(a+b)

def advance (s : State) (a b : ℤ) : State :=
  let d := s.err + jump s.up a b
  match s.left with
  | 0 => start d s.future
  | n+1 => ⟨d,s.up,n,s.future⟩

theorem constant_order (s : State) (a b : ℤ) (h : s.left ≠ 0) :
    (advance s a b).up = s.up := by
  unfold advance
  cases hs : s.left with
  | zero => exact (h hs).elim
  | succ n => rfl

def Valid (E : ℤ) (s : State) : Prop :=
  (∀ j ∈ s.future, (j:ℤ)+1 ≤ E) ∧
  (if s.up then -E ≤ s.err ∧ s.err+s.left+1 ≤ E
        else s.err ≤ E ∧ -E ≤ s.err-s.left-1)

theorem initial {δ E : ℤ} (hE : 1 ≤ E) (hlo : -E ≤ δ) (hhi : δ ≤ E)
    (w : List ℕ) (hw : ∀ j ∈ w, (j:ℤ)+1 ≤ E) : Valid E (start δ w) := by
  cases w with
  | nil => simp [Valid,start]; split <;> omega
  | cons j w =>
    have hj := hw j (by simp)
    refine ⟨fun i hi => hw i (List.mem_cons_of_mem _ hi), ?_⟩
    simp [start]
    split <;> omega

theorem maintain (s : State) (a b E : ℤ) (hE : 1 ≤ E)
    (h : Valid E s) : Valid E (advance s a b) := by
  rcases s with ⟨δ,flag,n,w⟩
  rcases h with ⟨hw,h⟩
  cases n with
  | zero =>
    change Valid E (start (δ+jump flag a b) w)
    apply initial hE _ _ w hw
    all_goals cases flag <;> simp [jump] at h ⊢ <;> omega
  | succ n =>
    change Valid E ⟨δ+jump flag a b,flag,n,w⟩
    refine ⟨hw,?_⟩
    cases flag <;> simp [jump] at h ⊢ <;> omega

/-- Compute the next order from the two prefixes consumed so far. -/
def schedule (s : State) : Row → Row → Bool
  | a::x,b::y => schedule (advance s a b) x y
  | _,_ => s.up

theorem schedule_extend (s : State) (a b : ℤ) :
    extend (schedule s) a b = schedule (advance s a b) := by
  funext x y; rfl

theorem degree_bound (s : State) (x y : Row) (E : ℤ) (hE : 1 ≤ E)
    (h : Valid E s) (len : x.length=y.length) :
    let m := rounds (schedule s) x y
    x.sum+y.sum ≤ 2*m.1.sum+s.err+E ∧
    x.sum+y.sum ≤ 2*m.2.sum-s.err+E ∧
    m.1.sum+m.2.sum=x.sum+y.sum := by
  induction x generalizing y s with
  | nil =>
    have : y=[] := List.length_eq_zero_iff.mp len.symm
    subst y
    simp only [rounds,List.sum_nil]
    unfold Valid at h
    split at h <;> simp <;> omega
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      have h' := ih (advance s a b) y (maintain s a b E hE h) (by simpa using len)
      have he : (advance s a b).err=s.err+jump s.up a b := by
        unfold advance
        cases s.left <;> rfl
      rw [rounds,schedule_extend]
      rw [he] at h'
      cases hs : s.up <;> simp [schedule,hs,jump] at h' ⊢ <;> omega

#print axioms constant_order
#print axioms degree_bound
end MidPL

namespace MidPL
open Finset

theorem cube_length {s : Finset ℤ} {x : Row} {n : ℕ} (h : x ∈ cube s n) :
    x.length=n := by
  induction n generalizing x with
  | zero => simp [cube] at h; simp [h]
  | succ n ih =>
    rw [cube] at h
    obtain ⟨⟨a,x⟩,hm,rfl⟩ := mem_image.mp h
    have hx : x ∈ cube s n := (mem_product.mp hm).2
    simp [ih hx]

/-- The degree of a selection is the sum of cumulative coordinates, up
to translation and optional reflection. -/
def degree (base : ℤ) (rev : Bool) (x : Row) :=
  if rev then base-x.sum else base+x.sum

/-- The integer tail conclusion with the degree bound fully discharged.
The pointwise product inequality on legal selections remains an input.
The list w records widths minus one, as in State above. -/
theorem greedy_tail (s : Finset ℤ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x+y)/2 ∈ s ∧ (x+y+1)/2 ∈ s)
    (n : ℕ) (w : List ℕ) (f : Row → ℕ) (base : ℤ) (rev : Bool)
    (good : Row → Bool) (a b c E : ℤ) (hE : 1 ≤ E) (hcut : 2*c+E ≤ a+b)
    (hw : ∀ j ∈ w, (j:ℤ)+1 ≤ E)
    (hp : ∀ x ∈ cube s n, ∀ y ∈ cube s n, good x = true → 0 < f x → 0 < f y →
      let z := rounds (schedule (start 0 w)) x y
      f x*f y ≤ f z.1 * f z.2) :
    tail (cube s n) f (degree base rev) a * tail (cube s n) f (degree base rev) b ≤
      tail (cube s n) f (degree base rev) c ^ 2 +
      excluded (cube s n) f good * tail (cube s n) f (degree base rev) b := by
  apply tail_transfer s hs n (schedule (start 0 w)) f _ good a b c E hcut
  intro x hx y hy h1 h2 h3
  refine ⟨hp x hx y hy h1 h2 h3,?_⟩
  have hd := degree_bound (start 0 w) x y E hE
    (initial hE (by omega) (by omega) w hw)
    ((cube_length hx).trans (cube_length hy).symm)
  have he : (start 0 w).err=0 := rfl
  rw [he] at hd
  cases rev <;> simp [degree] <;> omega

#print axioms greedy_tail
end MidPL
