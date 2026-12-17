import QuickTable

/-! Optional, single-pass executable form of the same check. -/
namespace Valley.Rect
open Through32
set_option maxHeartbeats 2000000

def localTest (r s p k a b c : ℕ) :=
  let i := k+1
  decide ((k < p → a ≤ b) ∧ (p ≤ k → b ≤ a) ∧
    (2*s ≤ i → i + rightStart r s < r*s → a*c ≤ b*b) ∧
    (r*s ≤ 2*i+s → 2*i ≤ r*s+s → a*c < b*b))

def stream (r s p B X : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m+1, k, a, b =>
    let c := digit B X (k+2) - b
    localTest r s p k a b c && stream r s p B X m (k+1) b c

def triple (r s p B X k : ℕ) :=
  localTest r s p k (hook B X k) (hook B X (k+1)) (hook B X (k+2))

theorem stream_eq (r s p B X m k : ℕ) :
    stream r s p B X m k (hook B X k) (hook B X (k+1)) =
      (List.range m).all (fun j => triple r s p B X (k+j)) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [stream,List.range_succ_eq_map,List.all_cons,List.all_map]
    change (triple r s p B X k &&
      stream r s p B X m (k+1) (hook B X (k+1)) (hook B X (k+2))) = _
    rw [ih]
    congr 2
    funext j
    simp only [Function.comp_apply,show k+1+j=k+j.succ by omega]

def onePass (r s p : ℕ) (L : List (ℕ × ℕ)) :=
  let B := radix r s
  let X := packed r s L
  stream r s p B X (r*s) 0 (hook B X 0) (hook B X 1)

theorem onePass_eq (r s p : ℕ) (L : List (ℕ × ℕ)) :
    onePass r s p L = check r s p L := by
  unfold onePass
  rw [stream_eq]
  simp only [Nat.zero_add]
  rfl

theorem onePass_sound {r s p : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    (h : onePass r s p (quickTable r) = true) : Verified r s :=
  verified hr hs (table_eq r) ((onePass_eq r s p _).symm.trans h)

#print axioms onePass_eq
#print axioms onePass_sound

set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
theorem multiplicity16 : Verified 16 16 ∧ Verified 17 16 ∧ Verified 18 16 :=
  ⟨onePass_sound (p:=128) (by decide) (by decide) (by decide +kernel),
   onePass_sound (p:=136) (by decide) (by decide) (by decide +kernel),
   onePass_sound (p:=144) (by decide) (by decide) (by decide +kernel)⟩

#print axioms multiplicity16
end Valley.Rect
