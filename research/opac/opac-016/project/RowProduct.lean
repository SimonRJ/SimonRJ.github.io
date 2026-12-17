import CoreStep
import Multiplicative

/-!
The integer-indexed product and its reflection for the actual cycle-type rows.
The algebra holds for all nonempty sets of positive lengths and multiplicities,
so it applies in particular to every split of an eligible core.
-/
namespace CoreStep
open Finset OPAC016 FinalCut
noncomputable section
set_option maxHeartbeats 1700000

variable {n : ℕ → ℕ} {S A B : Finset ℕ}

/-- Nonempty support on positive lengths with positive multiplicities. -/
def Live (n : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ r ∈ S, 0<r ∧ 0<n r

theorem Eligible.live (h : Eligible n S) : Live n S := by
  refine ⟨h.1,?_⟩
  intro r hr
  have t:=h.2 r hr
  omega

theorem Live.member_bound (h : Live n S) {r : ℕ} (hr : r∈S) : r≤mass n S := by
  have t : r*n r ≤ mass n S :=
    single_le_sum (f:=fun d => d*n d) (fun _ _ => Nat.zero_le _) hr
  exact le_trans (Nat.le_mul_of_pos_right _ (h.2 r hr).2) t

theorem Live.mass_pos (h : Live n S) : 0<mass n S := by
  obtain ⟨r,hr⟩ := h.1
  exact lt_of_lt_of_le (h.2 r hr).1 (h.member_bound hr)

theorem Live.partition (h : Live n S) :
    Valley.Partition (mass n S-1) (Valley.restrict n S) := by
  have t:=h.mass_pos
  have o : 0∉S := fun m => (lt_irrefl 0) (h.2 _ m).1
  refine ⟨by simp [Valley.restrict,o],?_,?_⟩
  · intro d hd
    apply if_neg
    intro m
    have v:=h.member_bound m
    omega
  rw [Nat.sub_add_cancel t,show mass n S-1+2=mass n S+1 by omega]
  have valid : S ⊆ range (mass n S+1) := by
    intro d m
    exact mem_range.mpr (Nat.lt_succ_of_le (h.member_bound m))
  symm
  calc
    _ = ∑ r ∈ S, r*Valley.restrict n S r :=
      sum_congr rfl (fun r m => by simp [Valley.restrict,m])
    _ = _ := sum_subset valid (fun r _ out => by simp [Valley.restrict,out])

theorem disjoint_restrict (n : ℕ → ℕ) (h : Disjoint A B) :
    Valley.Apart (Valley.restrict n A) (Valley.restrict n B) := by
  intro r
  by_cases ha : r∈A
  · exact Or.inr (if_neg (disjoint_left.mp h ha))
  exact Or.inl (if_neg ha)

theorem restrict_union (n : ℕ → ℕ) (h : Disjoint A B) :
    Valley.restrict n (A∪B) = Valley.restrict n A + Valley.restrict n B := by
  funext d
  by_cases ha : d∈A
  · have hb := disjoint_left.mp h ha
    simp [Valley.restrict,ha,hb]
  simp [Valley.restrict,ha]

theorem mass_union (n : ℕ → ℕ) (h : Disjoint A B) :
    mass n (A∪B) = mass n A + mass n B := sum_union h

theorem row_nonneg (n : ℕ → ℕ) (S : Finset ℕ) (i : ℤ) : 0≤row n S i := by
  unfold row
  split
  · exact le_rfl
  exact (Valley.hook_bounds _ _ _).1

theorem row_neg (n : ℕ → ℕ) (S : Finset ℕ) (i : ℤ) (h : i<0) : row n S i=0 := if_pos h

theorem row_top (v : Live n S) (i : ℤ) (h : (mass n S:ℤ)-1<i) : row n S i=0 := by
  have t := v.mass_pos
  rw [row,if_neg (by omega)]
  obtain ⟨lo,hi⟩:=Valley.hook_bounds (mass n S-1) (Valley.restrict n S) i.toNat
  rw [Nat.choose_eq_zero_of_lt (show mass n S-1<i.toNat by omega),Nat.cast_zero] at hi
  exact le_antisymm hi lo

theorem row_nat (n : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) :
    row n S i = Valley.hookRow (mass n S-1) (Valley.restrict n S) i := by
  rw [row,if_neg (by omega),Int.toNat_natCast]

theorem raw_nat (n : ℕ → ℕ) (S : Finset ℕ) (i : ℕ) :
    row n S i + row n S (i-1:ℤ) =
      Valley.signedRow (mass n S-1) (Valley.restrict n S) i := by
  cases i with
  | zero =>
    rw [row_nat,row_neg _ _ _ (by omega),add_zero,Valley.signed_zero]
  | succ i =>
    rw [show (↑(i+1):ℤ)-1=i by omega,row_nat,row_nat,Valley.signed_succ]

theorem product_nat (f g : ZSeq) (k : ℕ) :
    Split.product f g k = ∑ i ∈ range (k+1), f i * g ((k-i:ℕ):ℤ) := by
  unfold Split.product conv
  refine sum_bij' (fun j _ => (k-j:ℤ).toNat) (fun i _ => (k:ℤ)-i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_window] at hj
    rw [mem_range]
    dsimp only; omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_window]
    dsimp only; omega
  · intro j hj;rw [mem_window] at hj;dsimp only;omega
  · intro i hi;rw [mem_range] at hi;dsimp only;omega
  intro j hj
  rw [mem_window] at hj
  dsimp only
  rw [show (↑((k:ℤ)-j).toNat : ℤ)=(k:ℤ)-j by omega,
      show (↑(k-((k:ℤ)-j).toNat):ℤ)=j by omega]

theorem Live.product (ha : Live n A) (hb : Live n B) (dis : Disjoint A B) (eq : S=A∪B) :
    row n S = Split.product (row n A) (fun i => row n B i + row n B (i-1)) := by
  subst S
  funext x
  by_cases lt : x<0
  · have z : window (-1) x=∅ := by ext i;simp [mem_window];omega
    rw [row_neg n _ _ lt,Split.product,conv,z,sum_empty]
  obtain ⟨k,rfl⟩ : ∃ k : ℕ,(k:ℤ)=x := ⟨x.toNat,by omega⟩
  have a:=ha.mass_pos
  have b:=hb.mass_pos
  have e : mass n (A∪B)-1=(mass n A-1)+(mass n B-1)+1 := by
    rw [mass_union n dis];omega
  rw [row_nat,e,restrict_union n dis,
    Valley.hook_multiplicative ha.partition hb.partition (disjoint_restrict n dis),product_nat]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [row_nat,raw_nat]

theorem row_product (ha : Eligible n A) (hb : Eligible n B) (dis : Disjoint A B) (eq : S=A∪B) :
    row n S = Split.product (row n A) (fun i => row n B i + row n B (i-1)) :=
  Live.product ha.live hb.live dis eq

/-- Replace the moving summation window by the fixed support of the
second factor. This also handles negative output indices. -/
theorem fixed_window {f g : ZSeq} {b : ℤ} (neg : ∀ i, i<0 → f i=0)
    (top : ∀ i, b<i → g i=0) :
    Split.product f g = conv (window (-1) b) f g := by
  funext x
  unfold Split.product conv
  rcases le_total x b with l|l
  · apply sum_subset
    · intro j hj
      rw [mem_window] at hj ⊢
      omega
    intro j hj out
    rw [mem_window] at hj out
    rw [neg _ (by omega),zero_mul]
  symm
  apply sum_subset
  · intro j hj
    rw [mem_window] at hj ⊢
    omega
  intro j hj out
  rw [mem_window] at hj out
  rw [top _ (by omega),mul_zero]

theorem product_comm (f g : ZSeq) : Split.product f g=Split.product g f := by
  funext x
  unfold Split.product conv
  refine sum_bij' (fun j _ => x-j) (fun j _ => x-j) ?_ ?_ ?_ ?_ ?_
  · intro j hj;rw [mem_window] at hj ⊢;dsimp only;omega
  · intro j hj;rw [mem_window] at hj ⊢;dsimp only;omega
  · intro j _;dsimp only;omega
  · intro j _;dsimp only;omega
  intro j _
  dsimp only
  rw [show x-(x-j)=j by omega,mul_comm]

theorem rev_product {f g : ZSeq} {a b : ℤ}
    (nf : ∀ i, i<0 → f i=0) (tf : ∀ i, a<i → f i=0)
    (ng : ∀ i, i<0 → g i=0) (tg : ∀ i, b<i → g i=0) :
    rev (a+b) (Split.product f g) = Split.product (rev a f) (rev b g) := by
  have u : ∀ i, i<0 → rev a f i=0 := fun i hi => tf _ (show a<a-i by omega)
  have v : ∀ i, b<i → rev b g i=0 := fun i hi => ng _ (show b-i<0 by omega)
  rw [fixed_window nf tg,fixed_window u v]
  funext x
  unfold rev conv
  refine sum_bij' (fun j _ => b-j) (fun j _ => b-j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_window] at hj ⊢;dsimp only;omega
  · intro j hj; rw [mem_window] at hj ⊢;dsimp only;omega
  · intro j _;dsimp only;omega
  · intro j _;dsimp only;omega
  intro j _
  dsimp only
  rw [show a-(x-(b-j))=a+b-x-j by omega,show b-(b-j)=j by omega]

theorem rev_smooth (d : ℤ) (f : ZSeq) :
    rev d (fun i => f i + f (i-1)) =
      (fun i => rev (d-1) f i + rev (d-1) f (i-1)) := by
  funext i
  unfold rev
  rw [show d-1-(i-1)=d-i by omega,show d-1-i=d-i-1 by omega,add_comm]

theorem raw_neg (n : ℕ → ℕ) (B : Finset ℕ) (i : ℤ) (l : i<0) :
    row n B i+row n B (i-1)=0 := by
  rw [row_neg _ _ _ l,row_neg _ _ _ (by omega),add_zero]

theorem raw_top (h : Live n B) (i : ℤ) (l : (mass n B:ℤ)<i) :
    row n B i+row n B (i-1)=0 := by
  rw [row_top h _ (by omega),row_top h _ (by omega),add_zero]

theorem Live.rev_product (ha : Live n A) (hb : Live n B) (dis : Disjoint A B) (eq : S=A∪B) :
    rev ((mass n S:ℤ)-1) (row n S) =
      Split.product (rev ((mass n A:ℤ)-1) (row n A))
        (rev (mass n B:ℤ) (fun i => row n B i + row n B (i-1))) := by
  have e : (mass n S:ℤ)-1 = (mass n A:ℤ)-1+(mass n B:ℤ) := by
    rw [eq,mass_union n dis,Nat.cast_add]
    omega
  rw [e,ha.product hb dis eq]
  exact CoreStep.rev_product (row_neg _ _) (row_top ha) (raw_neg _ _) (raw_top hb)

theorem rev_row_raw_product (ha : Eligible n A) (hb : Eligible n B) (dis : Disjoint A B)
    (eq : S=A∪B) :
    rev ((mass n S:ℤ)-1) (row n S) =
      Split.product (rev ((mass n A:ℤ)-1) (row n A))
        (rev (mass n B:ℤ) (fun i => row n B i + row n B (i-1))) :=
  ha.live.rev_product hb.live dis eq

theorem rev_row_product (ha : Eligible n A) (hb : Eligible n B) (dis : Disjoint A B)
    (eq : S=A∪B) :
    rev ((mass n S:ℤ)-1) (row n S) =
      Split.product (rev ((mass n A:ℤ)-1) (row n A))
        (fun i => rev ((mass n B:ℤ)-1) (row n B) i + rev ((mass n B:ℤ)-1) (row n B) (i-1)) := by
  rw [rev_row_raw_product ha hb dis eq,rev_smooth]

theorem diff_window (s : Finset ℤ) (f g : ZSeq) : diff (conv s f g) = conv s (diff f) g := by
  funext i
  unfold diff conv
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [sub_mul,show i-j-1=i-1-j by omega]

theorem diff_neg (n : ℕ → ℕ) (A : Finset ℕ) (i : ℤ) (l : i<0) :
    diff (row n A) i=0 := by
  rw [diff,row_neg _ _ _ l,row_neg _ _ _ (by omega),sub_zero]

theorem diff_top (h : Live n A) (i : ℤ) (l : (mass n A:ℤ)<i) : diff (row n A) i=0 := by
  rw [diff,row_top h _ (by omega),row_top h _ (by omega),sub_zero]

theorem Live.full (h : Live n A) (i : ℤ) (e : diff (row n A) i≠0) :
    i ∈ window (-1) (mass n A:ℤ) := by
  rw [mem_window]
  have a : ¬i<0 := fun t => e (diff_neg n A i t)
  have b : ¬(mass n A:ℤ)<i := fun t => e (diff_top h i t)
  omega

/-- The fixed window contains every nonzero coefficient of the differentiated
factor, with the newly attached raw row in the kernel position. -/
theorem Live.diff_product (ha : Live n A) (hb : Live n B) (dis : Disjoint A B)
    (eq : S=A∪B) :
    diff (row n S) = conv (window (-1) (mass n A:ℤ))
      (fun i => row n B i + row n B (i-1)) (diff (row n A)) := by
  let g := fun i => row n B i + row n B (i-1)
  have hi : ∀ i, (mass n B:ℤ)<i → g i=0 := raw_top hb
  have lo : ∀ i, i<0 → g i=0 := raw_neg n B
  rw [ha.product hb dis eq,fixed_window (row_neg n A) hi,diff_window,
    ←fixed_window (diff_neg n A) hi,product_comm,fixed_window lo (diff_top ha)]

theorem Live.raw_product (ha : Live n A) (hb : Live n B) (dis : Disjoint A B)
    (eq : S=A∪B) :
    (fun i => row n S i + row n S (i-1)) =
      Split.product (fun i => row n A i + row n A (i-1))
        (fun i => row n B i + row n B (i-1)) := by
  let g := fun i => row n B i + row n B (i-1)
  let f := fun i => row n A i + row n A (i-1)
  have hi : ∀ i, (mass n B:ℤ)<i → g i=0 := raw_top hb
  have lo : ∀ i, i<0 → f i=0 := raw_neg n A
  rw [ha.product hb dis eq,fixed_window (row_neg n A) hi,fixed_window lo hi]
  funext i
  unfold conv
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [f,g]
  rw [add_mul,show i-j-1=i-1-j by omega]

#print axioms Live.partition
#print axioms Live.product
#print axioms row_product
#print axioms rev_product
#print axioms rev_row_raw_product
#print axioms rev_row_product
#print axioms Live.full
#print axioms Live.diff_product
#print axioms Live.raw_product
end
end CoreStep
