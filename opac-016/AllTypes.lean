import Combined
import Bands16

/-! Part XVI. Final conditional implication on the original permutation counts.
In particular no comparison at an arbitrary exterior index is assumed. -/
namespace CoreStep
open OPAC016 FromCore FinalCut Finset
noncomputable section
set_option maxHeartbeats 2200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ → ℕ} {S A B : Finset ℕ} {μ σ : Finset ℕ → F}

structure Estimates16 (n : ℕ → ℕ) (μ σ : Finset ℕ → F) : Prop where
  add : ∀ A B, Eligible n A → Eligible n B → Disjoint A B →
    μ (A∪B) = μ A + μ B ∧ σ (A∪B)^2 = σ A^2 + σ B^2
  law : ∀ S, Eligible n S → ∀ flip, Law16 (ScaleBridge.raw (turnRow n S flip))
    (mass n S+1) (loc n S flip (μ S)) (σ S)
  neg : ∀ S, Eligible n S → ∀ i : ℤ, 6/100*σ S ≤ (i:F)-μ S →
    (i:F)-μ S ≤ 26/10*σ S → diff (row n S) i < 0
  pos : ∀ S, Eligible n S → ∀ i : ℤ, 6/100*σ S ≤ μ S-(i:F) →
    μ S-(i:F) ≤ 26/10*σ S → 0 < diff (row n S) i
  cc : ∀ S, Eligible n S → ∀ i : ℤ, |(i:F)+1/2-μ S| ≤ 2/10*σ S →
    row n S (i-1)+row n S (i+1) ≤ 2*row n S i

variable {a l u b : Finset ℕ → ℤ}

def Windows16 (n : ℕ → ℕ) (μ σ : Finset ℕ → F) (a l u b : Finset ℕ → ℤ) :=
  ∀ S, Eligible n S → CentralData (row n S) (a S) (l S) (u S) (b S) ∧
    Bounds16 (μ S) (σ S) (a S) (l S) (u S) (b S)

theorem Estimates16.windows (e : Estimates16 n μ σ)
    (fl : ∀ x : F, ∃ k : ℤ, (k:F) ≤ x ∧ x < (k:F)+1) :
    ∃ a l u b, Windows16 n μ σ a l u b := by
  classical
  have t : ∀ S, ∃ a l u b, Eligible n S → CentralData (row n S) a l u b ∧
      Bounds16 (μ S) (σ S) a l u b := by
    intro S
    by_cases v : Eligible n S
    · obtain ⟨a,l,u,b,w⟩ := choose16 fl _ _ _ (e.law S v false).wide (row_nonneg n S)
        (e.neg S v) (e.pos S v) (e.cc S v)
      exact ⟨a,l,u,b,fun _ => w⟩
    exact ⟨0,0,0,0,fun k => (v k).elim⟩
  choose a l u b h using t
  exact ⟨a,l,u,b,h⟩

theorem Estimates16.division (e : Estimates16 n μ σ) (w : Windows16 n μ σ a l u b)
    (v : Eligible n S) (x : Eligible n A) (y : Eligible n B) (h : Disjoint A B)
    (eq : S=A∪B) (ha : bandCore (row n A) (l A) (u A)) (hb : bandCore (row n B) (l B) (u B))
    (flip : Bool) (i : ℤ) (far : 26*σ S ≤ 10*((i:F)-loc n S flip (μ S))) :
    SplitAt (turnRow n S flip) i := by
  obtain ⟨f,af⟩ := w A x
  obtain ⟨g,bg⟩ := w B y
  obtain ⟨p,p0,pf,cp⟩ := locate x f af.lower af.upper ha flip
  obtain ⟨q,q0,qg,cq⟩ := locate y g bg.lower bg.upper hb flip
  obtain ⟨m,z⟩ := e.add A B x y h
  have wide := (e.law S v flip).wide
  rw [turnProduct x y h eq]
  apply ScaleBridge.split _ _ p q i (σ A) (σ B) (σ S) _ _ p0 q0 pf qg cp cq
    ((e.law A x flip).shape x) ((e.law B y flip).shape y) (by linarith only [wide])
    (by rw [eq,z])
  have id : loc n S flip (μ S) = loc n A flip (μ A)+loc n B flip (μ B) := by
    rw [eq,m]
    cases flip
    · rfl
    simp only [loc,if_true,mass_union n h,Nat.cast_add]
    ring
  rw [id] at far
  linarith only [far]

def Singles16 (n : ℕ → ℕ) := ∀ S, Eligible n S → S.card ≤ 1 → Turn (diff (row n S))

theorem Estimates16.inputs (e : Estimates16 n μ σ)
    (w : Windows16 n μ σ a l u b) (one : Singles16 n) : Inputs n a l u b := by
  refine ⟨fun S v => (w S v).1,one,?_⟩
  intro S v more ih
  obtain ⟨A,B,sa,sb,x,y,h,eq⟩ := breakSet v more
  have useSplit := e.division w v x y h eq (ih A sa x) (ih B sb y)
  constructor
  · intro i hi
    apply useSplit true ((mass n S:ℤ)-i)
    simp only [loc,if_true,Int.cast_sub,Int.cast_natCast]
    linarith only [(w S v).2.left i hi]
  exact fun i hi => useSplit false i ((w S v).2.right i hi)

/-- The remaining hypotheses are explicit statements about coefficients
and scales. The statement on the right is the actual descent-set problem. -/
theorem allTypes16 (fl : ∀ x : F, ∃ k : ℤ, (k:F) ≤ x ∧ x < (k:F)+1)
    (est : ∀ m, ∃ μ σ : Finset ℕ → F, Estimates16 m μ σ)
    (one : ∀ m, Singles16 m)
    (small : ∀ n m, Valley.Partition n m → (¬∃ S, Eligible m S) → Turn (diff (actual n m)))
    (pieces : ∀ n m, Valley.Partition n m → (∃ S, Eligible m S) →
      Factors m (Valley.active n m)) : Valley.Problem := by
  apply classified _ small pieces
  intro m
  obtain ⟨μ,σ,e⟩ := est m
  obtain ⟨a,l,u,b,w⟩ := e.windows fl
  exact ⟨a,l,u,b,e.inputs w (one m)⟩

#print axioms Estimates16.windows
#print axioms Estimates16.division
#print axioms Estimates16.inputs
#print axioms allTypes16
end
end CoreStep
