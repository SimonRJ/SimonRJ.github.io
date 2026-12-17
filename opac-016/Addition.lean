import Allocation

/-!
Constructing a full allocation expansion from an identity for adding one layer.
-/
namespace OddLayers
open Finset

def Family (k s q b : ℕ) (v : ZRow) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ZRow), (∀ j < n, ∃ d ≤ b, Term k s q d (p j)) ∧
    ∀ i, v i = ∑ j ∈ range n, p j i

theorem zeroFamily (k s q b : ℕ) : Family k s q b (fun _ => 0) := by
  exact ⟨0,fun _ _ => 0,by simp,by simp⟩

theorem atomFamily (k : ℕ) : Family k 0 0 0 atom := by
  refine ⟨1,fun _ => atom,?_,by simp⟩
  exact fun j _ => ⟨0,le_rfl,Term.unit⟩

theorem Family.weaken {k s q b b' : ℕ} {v : ZRow} (h : Family k s q b v)
    (le : b ≤ b') : Family k s q b' v := by
  obtain ⟨n,p,terms,eq⟩ := h
  refine ⟨n,p,?_,eq⟩
  intro j hj
  obtain ⟨d,hd,t⟩ := terms j hj
  exact ⟨d,hd.trans le,t⟩

theorem Family.add {k s q b : ℕ} {v w : ZRow} (h : Family k s q b v)
    (g : Family k s q b w) : Family k s q b (fun j => v j + w j) := by
  obtain ⟨n,p,tp,ep⟩ := h
  obtain ⟨m,r,tr,er⟩ := g
  refine ⟨n+m,fun i => if i<n then p i else r (i-n),?_,?_⟩
  · intro i hi
    dsimp only
    by_cases t : i<n
    · rw [if_pos t]; exact tp i t
    rw [if_neg t]; exact tr _ (by omega)
  · intro j
    dsimp only
    rw [ep,er,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [if_pos (mem_range.mp hi)]
    apply sum_congr rfl
    intro i _
    rw [if_neg (by omega : ¬ n+i<n),show n+i-n = i by omega]

theorem finiteFamily (k s q b n : ℕ) (p : ℕ → ZRow)
    (terms : ∀ z < n, Family k s q b (p z)) :
    Family k s q b (fun j => ∑ z ∈ range n, p z j) := by
  induction n with
  | zero => simpa using zeroFamily k s q b
  | succ n ih =>
    have h := ih (fun z hz => terms z (by omega))
    simpa only [sum_range_succ] using h.add (terms n (by omega))

/-- The argument c t is twice the center for t copies before the hook quotient. -/
inductive Layer (k : ℕ) : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → Prop
  | interval {i j : ℕ} : Allowed k i j →
      Layer k (seg i j) (fun t => ((i:ℤ)+j+1)*t) 0
  | point {i : ℕ} : (evenDeg i = k ∨ evenDeg i = k+1) →
      Layer k (seg i i) (fun t =>
        2*(evenDeg i:ℤ)*t+(2*(i:ℤ)+1-2*(evenDeg i:ℤ))) 1

theorem Family.multiply {k s q t b d n : ℕ} {p : ℕ → ℤ} {c : ℕ → ℤ}
    {v : ZRow} {a : ℤ} (h : Family k s q 0 v)
    (layer : Layer k p c b) (ht : 0<t) (hd : d≤1)
    (center : 2*a+n = c t - d) :
    Family k (s+t) (q+d) b (block a n v) := by
  obtain ⟨m,w,terms,eq⟩ := h
  refine ⟨m,fun z => block a n (w z),?_,?_⟩
  · intro j hj
    obtain ⟨l,hl,term⟩ := terms j hj
    have hz : l = 0 := by omega
    subst l
    cases layer with
    | interval ok => exact ⟨0,le_rfl,Term.level term ok ht hd center⟩
    | point ok => exact ⟨1,le_rfl,Term.single term ok ht hd center⟩
  · intro i
    unfold block
    simp_rw [eq]
    exact sum_comm

theorem Family.expanded {k s : ℕ} {v : ZRow} (h : Family k s 1 1 v) :
    Expanded k s (fun i => v i) := by
  obtain ⟨n,p,terms,e⟩ := h
  exact ⟨n,p,fun _ => 1,fun j hj => ⟨by simp,terms j hj⟩,by simpa using fun i : ℕ => e i⟩
#print axioms finiteFamily
#print axioms Family.expanded
#print axioms Family.multiply
end OddLayers
