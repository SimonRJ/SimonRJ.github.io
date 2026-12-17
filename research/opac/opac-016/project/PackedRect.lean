import Rectangle
/-!
The recurrence keeps the x-variable as one large natural number. Only the
multiplicity dimension needs an array. Internal carries do not matter, since
the invariant is an exact identity at every prefix, before interpreting digits.
-/
namespace Valley.Rect
open Finset
set_option maxHeartbeats 2000000
variable {B x y : ℕ} {f g : ℕ → ℕ}

def Prefix (B x : ℕ) (f : ℕ → ℕ) := ∀ n : ℕ, ∃ t : ℕ,
    x = (∑ i ∈ range n, f i * B^i) + B^n * t

theorem Prefix.zero (B : ℕ) : Prefix B 0 (fun _ => 0) := by
  intro n
  exact ⟨0,by simp⟩

theorem Prefix.add (a : Prefix B x f) (b : Prefix B y g) :
    Prefix B (x+y) (fun i => f i + g i) := by
  intro n
  obtain ⟨s,hs⟩ := a n
  obtain ⟨t,ht⟩ := b n
  refine ⟨s+t,?_⟩
  simp only [add_mul,sum_add_distrib,hs,ht,mul_add]
  ring

theorem Prefix.scale (a : Prefix B x f) (c : ℕ) :
    Prefix B (c*x) (fun i => c*f i) := by
  intro n
  obtain ⟨s,hs⟩ := a n
  refine ⟨c*s,?_⟩
  rw [hs,mul_add,mul_sum]
  simp only [mul_assoc]
  ring

theorem Prefix.shift (a : Prefix B x f) (d : ℕ) :
    Prefix B (B^d*x) (fun i => if d≤i then f (i-d) else 0) := by
  intro n
  have h (m : ℕ) (hm : m ≤ d) :
      (∑ i ∈ range m, (if d ≤ i then f (i-d) else 0) * B^i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (by omega),zero_mul]
  by_cases le : n ≤ d
  · obtain ⟨u,hu⟩ := pow_dvd_pow B le
    refine ⟨u*x,?_⟩
    rw [h n le,zero_add,hu,mul_assoc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  obtain ⟨s,hs⟩ := a m
  refine ⟨s,?_⟩
  rw [sum_range_add,h d le_rfl,zero_add,hs,mul_add,mul_sum,pow_add,mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add]
  ring

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

theorem Prefix.total {q : ℕ → ℕ} {w : ℕ → ℕ → ℕ}
    (n : ℕ) (h : ∀ b < n, Prefix B (q b) (w b)) :
    Prefix B (Rect.total q n) (fun i => ∑ b ∈ range n, w b i) := by
  induction n with
  | zero => simpa [Rect.total] using Prefix.zero B
  | succ n ih =>
    simp only [Rect.total,sum_range_succ]
    exact (ih (fun b hb => h b (by omega))).add (h n (by omega))

theorem Prefix.digit (a : Prefix B x f) (bound : ∀ i, f i < B) (k : ℕ) :
    x / B^k % B = f k := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (bound 0)
  have low (n : ℕ) : ∑ i ∈ range n, f i * B^i < B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ']
      calc
        _ < B^n + f n * B^n := Nat.add_lt_add_right ih _
        _ = (f n + 1) * B^n := by ring
        _ ≤ B * B^n := Nat.mul_le_mul_right _ (bound n)
  obtain ⟨t,ht⟩ := a (k+1)
  rw [ht,sum_range_succ,pow_succ,add_assoc,mul_comm (f k),mul_assoc (B^k),← mul_add,
    Nat.add_mul_div_left _ _ (pow_pos hb _),Nat.div_eq_of_lt (low k),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound k)]

def quickPick (j e b : ℕ) :=
  if j%2=1 then Nat.fast_choose e b else Nat.fast_choose (e+b-1) b

theorem quickPick_eq (j e b : ℕ) : quickPick j e b = pick j e b := by
  rw [pick,Nat.choose_eq_fast_choose]
  rfl

def tally (B S : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (j,e)::L =>
    let T := tally B S L
    (List.range (S+1)).map fun s =>
      total (fun b => quickPick j e b * (B^(b*j) * T[s-b]?.getD 0)) (s+1)

theorem tally_prefix (B S : ℕ) (L : List (ℕ × ℕ)) (s : ℕ) (hs : s ≤ S) :
    Prefix B ((tally B S L)[s]?.getD 0) (row L s) := by
  induction L generalizing s with
  | nil =>
    intro n
    cases s with
    | zero =>
      cases n with
      | zero => exact ⟨1,by simp [tally]⟩
      | succ n => exact ⟨0,by simp [tally,row,sum_range_succ']⟩
    | succ s => exact ⟨0,by simp [tally,row]⟩
  | cons p L ih =>
    obtain ⟨j,e⟩ := p
    rw [tally,List.getElem?_map,List.getElem?_range (by omega)]
    rw [show row ((j,e)::L) s = (fun i => ∑ b ∈ range (s+1), if b*j ≤ i then pick j e b * row L (s-b) (i-b*j) else 0) from funext (fun i => by rw [row])]
    apply Prefix.total (w := fun b i =>
      if b*j ≤ i then pick j e b * row L (s-b) (i-b*j) else 0)
    intro b _
    rw [quickPick_eq]
    have h := ((ih (s-b) (by omega)).shift (b*j)).scale (pick j e b)
    simpa only [mul_ite,mul_zero] using h

def radix (r s : ℕ) := 2^(r*s+1)
def packed (r s : ℕ) (L : List (ℕ × ℕ)) := (tally (radix r s) s L)[s]?.getD 0
def digit (B x k : ℕ) := x / B^k % B

theorem raw_digit {n r s : ℕ} (hr : 0<r) (hs : 0<s) (hn : r*s=n+1) (k : ℕ) :
    signedRow n (shape r s) k =
      digit (radix r s) (packed r s (table r)) k := by
  rw [row_signed hr hs hn]
  exact congrArg Nat.cast ((tally_prefix (radix r s) s (table r) s le_rfl).digit
    (row_bound hr hs hn) k).symm

#print axioms tally_prefix
#print axioms raw_digit
end Valley.Rect
