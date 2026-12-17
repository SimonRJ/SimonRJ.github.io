import Split
import FromCore
import OriginalCut

/-! The structural part of the central proof. The analytic and inventory
applications are hypotheses, listed in CentralData, SplitAt and Inputs.
All sequence indices are integers. Reflections may use either endpoint. -/
namespace CoreStep
open OPAC016 FromCore Finset
set_option maxHeartbeats 1400000
noncomputable section

def rev (d : ℤ) (f : ZSeq) : ZSeq := fun i => f (d-i)

theorem reflectDiff (d : ℤ) (f : ZSeq) (i : ℤ) :
    diff (rev d f) (d+1-i) = -diff f i := by
  unfold diff rev
  rw [show d-(d+1-i)=i-1 by omega,show d-(d+1-i-1)=i by omega]
  omega

def bandCore (f : ZSeq) (l u : ℤ) : Prop := ∃ p, l ≤ p ∧ p ≤ u ∧ Core f p

/-- L and U bracket the possible modes. The larger interval [A,B] is where
the central Fourier comparison is available for first differences. -/
structure CentralData (f : ZSeq) (A L U B : ℤ) : Prop where
  nn : ∀ i, 0 ≤ f i
  ordered : A ≤ L ∧ L ≤ U ∧ U < B
  pos : ∀ i, A ≤ i → i ≤ L → 0 < diff f i
  neg : ∀ i, U < i → i ≤ B → diff f i < 0
  concave : ∀ i, L-2 ≤ i → i ≤ U+3 → f (i-1)+f (i+1) ≤ 2*f i

variable {A L U B : ℤ} {f : ZSeq}

theorem CentralData.withTails (h : CentralData f A L U B)
    (left : ∀ i, i < A → 0 ≤ diff f i)
    (right : ∀ i, B < i → diff f i ≤ 0) : bandCore f L U := by
  obtain ⟨al,lu,ub⟩ := h.ordered
  let I := (window (L-1) U).filter (fun i => 0 ≤ diff f i)
  have nonempty : I.Nonempty :=
    ⟨L,mem_filter.mpr ⟨(mem_window _ _ _).mpr ⟨by omega,lu⟩,(h.pos L al le_rfl).le⟩⟩
  let p := I.max' nonempty
  obtain ⟨hp,p0⟩ := mem_filter.mp (I.max'_mem nonempty)
  have hp' : L-1 < p ∧ p ≤ U := (mem_window _ _ _).mp hp
  have pn : 0 ≤ diff f p := p0
  have monotone : ∀ i, L ≤ i → i ≤ p → 0 ≤ diff f i := by
    have step : ∀ k : ℕ, L ≤ p-k → 0 ≤ diff f (p-k) := by
      intro k
      induction k with
      | zero => simpa using (fun _ : L ≤ p => pn)
      | succ k ih =>
        intro hk
        have rec := ih (by omega)
        have t := h.concave (p-k-1) (by omega) (by omega)
        rw [show p-(↑(k+1) : ℤ)=p-k-1 by omega]
        rw [show p-k-1+1=p-k by omega] at t
        unfold diff at rec ⊢
        omega
    intro i lo hi
    have e : p-((p-i).toNat:ℤ) = i := by omega
    simpa only [e] using step (p-i).toNat (by omega)
  refine ⟨p,by omega,hp'.2,h.nn,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_ge i A with t|t
    · exact left i t
    rcases le_or_gt i L with z|z
    · exact (h.pos i t z).le
    exact monotone i z.le hi
  · intro i pi
    rcases lt_or_ge B i with t|t
    · exact right i t
    rcases lt_or_ge U i with z|z
    · exact (h.neg i z t).le
    by_contra! hiPos
    have mem : i ∈ I := mem_filter.mpr ⟨(mem_window _ _ _).mpr ⟨by omega,z⟩,by omega⟩
    have w : i ≤ p := I.le_max' _ mem
    omega
  · intro i l u
    exact h.concave i (by omega) (by omega)

theorem CentralData.fromTurn (h : CentralData f A L U B) (one : Turn (diff f)) :
    bandCore f L U := by
  obtain ⟨a,b,c⟩ := h.ordered
  apply h.withTails
  · intro i hi
    by_contra! bad
    exact (not_lt_of_ge (one i L (by omega) bad)) (h.pos L a le_rfl)
  · intro i hi
    exact one B i hi (h.neg B c le_rfl)

/-- At an exterior index the two factors have one-sided drops relative
to their peaks. Their mean and scale estimates enter through these two tests. -/
def SplitAt (f : ZSeq) (x : ℤ) : Prop :=
  ∃ g h : ZSeq, ∃ p q : ℤ, f = Split.product g h ∧ 0 ≤ p ∧ 0 ≤ q ∧
    p+q < x ∧ (∀ i, 0 ≤ g i) ∧ (∀ i, 0 ≤ h i) ∧
    Split.Falls g p ∧ Split.Falls h q ∧
    2*g (x-q) ≤ g (p+(x-p-q)/2) ∧
    2*h (x-p) ≤ h (q+(x-p-q)/2)

theorem SplitAt.nonpos {x : ℤ} (h : SplitAt f x) : diff f x ≤ 0 := by
  obtain ⟨g,k,p,q,eq,hp,hq,lt,ng,nk,gp,kq,one,two⟩ := h
  rw [eq]
  apply Split.no_rise g k x (p+(x-p-q-1)/2) (q+(x-p-q)/2) p q
    hp hq (by omega) (by omega) (by omega) ng nk gp kq two
  exact one.trans (gp _ _ (by omega) (by omega))

theorem CentralData.split (h : CentralData f A L U B) (D : ℤ)
    (left : ∀ i, i < A → SplitAt (rev D f) (D+1-i))
    (right : ∀ i, B < i → SplitAt f i) : bandCore f L U := by
  apply h.withTails
  · intro i hi
    have q := (left i hi).nonpos
    rw [reflectDiff] at q
    omega
  exact fun i hi => (right i hi).nonpos

def Eligible (n : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ ∀ r ∈ S, 17 ≤ r ∧ 41 ≤ n r ∧ 6144 < r*n r

/-- The core row here is the initial-descent count on the actual cycle type. -/
def row (n : ℕ → ℕ) (S : Finset ℕ) : ZSeq := fun k =>
  if k<0 then 0 else
  Valley.hookRow (FinalCut.mass n S-1) (Valley.restrict n S) k.toNat

structure Inputs (n : ℕ → ℕ) (a l u b : Finset ℕ → ℤ) : Prop where
  center : ∀ S, Eligible n S → CentralData (row n S) (a S) (l S) (u S) (b S)
  single : ∀ S, Eligible n S → S.card ≤ 1 → Turn (diff (row n S))
  split : ∀ S, Eligible n S → 1 < S.card →
    (∀ T, T ⊂ S → Eligible n T → bandCore (row n T) (l T) (u T)) →
    (∀ i, i < a S → SplitAt (rev ((FinalCut.mass n S:ℤ)-1) (row n S))
      ((FinalCut.mass n S:ℤ)-i)) ∧
    (∀ i, b S < i → SplitAt (row n S) i)

theorem inductionCore {n : ℕ → ℕ} {a l u b : Finset ℕ → ℤ} (h : Inputs n a l u b)
    (S : Finset ℕ) (el : Eligible n S) : bandCore (row n S) (l S) (u S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have c := h.center S el
    rcases le_or_gt S.card 1 with one|more
    · exact c.fromTurn (h.single S el one)
    obtain ⟨left,right⟩ := h.split S el more ih
    apply c.split ((FinalCut.mass n S:ℤ)-1) _ right
    intro i hi
    rw [show (FinalCut.mass n S:ℤ)-1+1-i=(FinalCut.mass n S:ℤ)-i by omega]
    exact left i hi

#print axioms reflectDiff
#print axioms CentralData.withTails
#print axioms CentralData.fromTurn
#print axioms SplitAt.nonpos
#print axioms CentralData.split
#print axioms inductionCore
end
end CoreStep
