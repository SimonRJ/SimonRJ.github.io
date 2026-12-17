import RowProduct
import Conclusion

/-!
Assembly without convolution hypotheses. It suffices to classify the
actual raw rows of the disjoint pieces as translated kernels of the
required type. The derivative identities and shifts then follow here.
-/
namespace CoreStep
open Finset OPAC016 FinalCut
noncomputable section
set_option maxHeartbeats 2000000

variable {n : ℕ → ℕ} {S A B C : Finset ℕ}

def raw (n : ℕ → ℕ) (B : Finset ℕ) : ZSeq := fun i => row n B i + row n B (i-1)
def move (a : ℤ) (f : ZSeq) : ZSeq := fun i => f (i+a)
def moved (a : ℤ) (s : Finset ℤ) : Finset ℤ := s.image (fun i => i-a)

theorem Live.union (ha : Live n A) (hb : Live n B) : Live n (A∪B) := by
  refine ⟨ha.1.mono subset_union_left,?_⟩
  intro r hr
  rcases mem_union.mp hr with h|h
  · exact ha.2 _ h
  exact hb.2 _ h

theorem move_diff (a : ℤ) (f : ZSeq) (i : ℤ) : diff (move a f) i = diff f (i+a) := by
  simp only [move,diff]
  rw [show i-1+a=i+a-1 by omega]

theorem move_zero (f : ZSeq) : move 0 f=f := by funext i;simp [move]

theorem move_full {s : Finset ℤ} {f : ZSeq} (h : ∀ i, diff f i≠0 → i∈s) (a : ℤ) :
    ∀ i, diff (move a f) i≠0 → i∈moved a s := by
  intro i hi
  rw [move_diff] at hi
  exact mem_image.mpr ⟨_,h _ hi,by omega⟩

theorem move_conv {F g h K : ZSeq} {s : Finset ℤ} {b : ℤ}
    (id : diff h=conv s F (diff g)) (e : move b F=K) (a : ℤ) :
    diff (move (a+b) h)=conv (moved a s) K (diff (move a g)) := by
  funext i
  rw [move_diff,id,←e,conv,conv,moved,sum_image]
  · apply sum_congr rfl
    intro j _
    rw [move_diff,move,show i-(j-a)+b=i+(a+b)-j by omega,show j-a+a=j by omega]
  intro j _ k _ eq
  omega

theorem move_first {F g h K : ZSeq} {s : Finset ℤ} {b : ℤ}
    (id : diff h=conv s F (diff g)) (e : move b F=K) :
    diff (move b h)=conv s K (diff g) := by
  have v:=move_conv id e 0
  have z : moved 0 s=s := by simp [moved]
  rwa [zero_add,z,move_zero] at v

theorem Built.back {f : ZSeq} {a : ℤ} (h : Built n (move a f)) : Built n f := by
  have u:=Built.shift _ a h
  have e : (fun i => move a f (i-a))=f := by funext i;simp [move]
  rwa [e] at u

theorem Built.attachTP (ha : Live n A) (hb : Live n B) (dis : Disjoint A B)
    (prev : Built n (row n A)) (pos : TP (raw n B)) :
    Built n (row n (A∪B)) :=
  Built.append _ _ _ _ prev pos (ha.diff_product hb dis rfl)

theorem Built.attachFive (ha : Eligible n A) (hb : Live n B) (dis : Disjoint A B)
    {t b : ℤ} (ht : 2≤t) (e : move b (raw n B)=FiveLocal.kernel t) :
    Built n (row n (A∪B)) := by
  have v:=move_first (ha.live.diff_product hb dis rfl) e
  exact Built.back (Built.start A ha _ (.five _ _ t ht ha.live.full v))

theorem Built.attachOdd (ha : Eligible n A) (hb : Live n B) (dis : Disjoint A B)
    {b d a : ℤ} {u : ZSeq} (prod : CauchyProduct.Ordered u d a) (size : 3≤d)
    (e : move b (raw n B)=CauchyProduct.forward u d) :
    Built n (row n (A∪B)) := by
  have v:=move_first (ha.live.diff_product hb dis rfl) e
  exact Built.back (Built.start A ha _ (.odds _ u _ d a prod size ha.live.full v))

theorem Built.attachBoth (ha : Eligible n A) (hb : Live n B) (hc : Live n C)
    (dis : Disjoint A B) (dis' : Disjoint (A∪B) C)
    {t b c d a : ℤ} {u : ZSeq} (ht : 2≤t)
    (five : move b (raw n B)=FiveLocal.kernel t)
    (prod : CauchyProduct.Ordered u d a) (size : 3≤d)
    (odd : move c (raw n C)=CauchyProduct.forward u d) :
    Built n (row n (A∪B∪C)) := by
  have v:=move_first (ha.live.diff_product hb dis rfl) five
  have hab:=ha.live.union hb
  have w:=move_conv (hab.diff_product hc dis' rfl) odd b
  exact Built.back (Built.start A ha _ (.both _ _ u _ _ d a prod size
    ha.live.full (move_full hab.full b) t ht v w))

theorem Live.sub (hs : Live n S) (sub : A⊆S) (ne : A.Nonempty) : Live n A :=
  ⟨ne,fun _ h => hs.2 _ (sub h)⟩

theorem Built.attachAll (hs : Live n S) (sub : A⊆S) (ne : A.Nonempty)
    (prev : Built n (row n A)) (tp : ∀ r∈S, r∉A → TP (raw n {r})) :
    Built n (row n S) := by
  have extend : ∀ B : Finset ℕ, B⊆S → Disjoint A B → Built n (row n (A∪B)) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simpa using prev
    | @insert r B out ih =>
      intro hb dis
      have t : B⊆S := (subset_insert r B).trans hb
      have rm := hb (mem_insert_self r B)
      have ra : r∉A := fun h => disjoint_left.mp dis h (mem_insert_self r B)
      have z:=ih t (disjoint_of_subset_right (subset_insert r B) dis)
      have hAB := hs.sub (union_subset sub t) (ne.mono subset_union_left)
      have hr := hs.sub (singleton_subset_iff.mpr rm) (singleton_nonempty r)
      have d : Disjoint (A∪B) {r} := by simp [ra,out]
      have v:=Built.attachTP hAB hr d z (tp _ rm ra)
      have e : A∪B∪{r}=A∪insert r B := by ext i;simp;tauto
      rwa [e] at v
  have w:=extend (S\A) sdiff_subset disjoint_sdiff
  rwa [union_sdiff_of_subset sub] at w

theorem active_live {N : ℕ} {m : ℕ → ℕ} (p : Valley.Partition N m) :
    Live m (Valley.active N m) := by
  constructor
  · by_contra e
    have z := not_nonempty_iff_eq_empty.mp e
    have w:=Valley.active_weight p
    simp [z,mass] at w
  intro r hr
  have t := (mem_filter.mp hr).2
  refine ⟨?_,t⟩
  by_contra! z
  rw [show r=0 by omega,p.1] at t
  omega

theorem actual_active {N : ℕ} {m : ℕ → ℕ} (p : Valley.Partition N m) :
    actual N m=row m (Valley.active N m) := by
  unfold actual row
  rw [Valley.active_weight p,Valley.active_support p,Nat.add_sub_cancel]

/-- Conditions classifying the raw factors of an arbitrary supported type.
The repeated odd lengths outside the core are grouped together. -/
def isCore (n : ℕ → ℕ) (r : ℕ) := 17≤r ∧ 41≤n r ∧ 6144<r*n r
def isFive (n : ℕ → ℕ) (r : ℕ) := r=5 ∧ 2≤n r
def isOddExtra (n : ℕ → ℕ) (r : ℕ) := ¬isCore n r ∧ 13≤r ∧ r%2=1 ∧ 2≤n r

structure Factors (n : ℕ → ℕ) (S : Finset ℕ) : Prop where
  tp : ∀ r∈S, ¬isCore n r → ¬isFive n r → ¬isOddExtra n r → TP (raw n {r})
  five : 5∈S → 2≤n 5 →
    ∃ t b : ℤ, 2≤t ∧ move b (raw n {5})=FiveLocal.kernel t
  odd : ∀ D ⊆ S, D.Nonempty → (∀ r∈D, isOddExtra n r) →
    ∃ (u : ZSeq) (d a b : ℤ), CauchyProduct.Ordered u d a ∧ 3≤d ∧
      move b (raw n D)=CauchyProduct.forward u d

theorem Factors.extras (h : Factors n S) (hs : Live n S) (ha : Eligible n A)
    (hb : B⊆S) (fb : ∀ r∈B, isFive n r)
    (hc : C⊆S) (fc : ∀ r∈C, isOddExtra n r)
    (ab : Disjoint A B) (abc : Disjoint (A∪B) C) :
    Built n (row n (A∪B∪C)) := by
  rcases B.eq_empty_or_nonempty with e|b
  · subst B
    rw [union_empty] at abc ⊢
    rcases C.eq_empty_or_nonempty with e|c
    · rw [e,union_empty]
      exact Built.start A ha _ .none
    obtain ⟨u,d,a,x,ord,sz,eq⟩ := h.odd C hc c fc
    exact Built.attachOdd ha (hs.sub hc c) abc ord sz eq
  have m : 5∈B := by
    obtain ⟨r,rh⟩ := b
    exact (fb r rh).1 ▸ rh
  have eqB : B={5} := by
    ext r
    rw [mem_singleton]
    exact ⟨fun r' => (fb _ r').1,fun eq => eq.symm ▸ m⟩
  obtain ⟨t,y,ht,eq⟩ := h.five (hb m) (fb _ m).2
  rw [←eqB] at eq
  rcases C.eq_empty_or_nonempty with e|c
  · rw [e,union_empty]
    exact Built.attachFive ha (hs.sub hb b) ab ht eq
  obtain ⟨u,d,a,x,ord,sz,eq'⟩ := h.odd C hc c fc
  exact Built.attachBoth ha (hs.sub hb b) (hs.sub hc c) ab abc ht eq ord sz eq'

theorem Factors.build (h : Factors n S) (hs : Live n S) (ne : ∃ r∈S,isCore n r) :
    Built n (row n S) := by
  classical
  let A:=S.filter (isCore n)
  let B:=S.filter (isFive n)
  let C:=S.filter (isOddExtra n)
  have ha : Eligible n A := by
    obtain ⟨r,m,l⟩ := ne
    exact ⟨⟨r,mem_filter.mpr ⟨m,l⟩⟩,fun _ t => (mem_filter.mp t).2⟩
  have fb (r) (m : r∈B) : isFive n r := (mem_filter.mp m).2
  have fc (r) (m : r∈C) : isOddExtra n r := (mem_filter.mp m).2
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro r ra rb
    have e:=(ha.2 _ ra).1
    have f:=(fb r rb).1
    omega
  have abc : Disjoint (A∪B) C := by
    apply disjoint_left.mpr
    intro r rh rc
    rcases mem_union.mp rh with ra|rb
    · exact (fc r rc).1 (ha.2 _ ra)
    have e:=(fb r rb).1
    have f:=(fc r rc).2.1
    omega
  have z:=h.extras hs ha (filter_subset _ _) fb (filter_subset _ _) fc ab abc
  have sub : A∪B∪C ⊆ S :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have inner : A ⊆ A∪B∪C := subset_union_left.trans subset_union_left
  apply Built.attachAll hs sub (ha.1.mono inner) z
  intro r hr out
  simp only [A,B,C,mem_union,mem_filter,hr,true_and,not_or] at out
  exact h.tp r hr out.1.1 out.1.2 out.2

theorem Factors.actual {N : ℕ} {m : ℕ → ℕ}
    (h : Factors m (Valley.active N m)) (p : Valley.Partition N m)
    (ne : ∃ T, Eligible m T) : Built m (actual N m) := by
  obtain ⟨T,t⟩ := ne
  obtain ⟨r,rh⟩ := t.1
  have l := t.2 r rh
  have inS : r∈Valley.active N m := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,by omega⟩
    by_contra! bad
    have e := p.2.1 r (by omega)
    omega
  rw [actual_active p]
  exact h.build (active_live p) ⟨r,inS,l⟩

/-- A reduction at the level of the original raw polynomials. No shift
or convolution identity is required as a separate hypothesis. -/
theorem classified
    (inputs : ∀ m, ∃ a l u b, Inputs m a l u b)
    (small : ∀ n m, Valley.Partition n m →
      (¬∃ S, Eligible m S) → Turn (diff (actual n m)))
    (pieces : ∀ n m, Valley.Partition n m →
      (∃ S, Eligible m S) → Factors m (Valley.active n m)) : Valley.Problem :=
  conditional_result ⟨inputs,small,fun n m p e => (pieces n m p e).actual p e⟩

#print axioms Built.attachTP
#print axioms Built.attachFive
#print axioms Built.attachOdd
#print axioms Built.attachBoth
#print axioms Built.attachAll
#print axioms Factors.extras
#print axioms Factors.build
#print axioms Factors.actual
#print axioms classified
end
end CoreStep
