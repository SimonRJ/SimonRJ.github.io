import LocalAugment
/-! Every full run of the augmenting-path extension test gives the
    correct answer. At most one successful augmentation per distinct
    left vertex is followed by one terminal test. -/
namespace OPAC.Local.Residual
open Pick Lift
variable {A B : Type}
set_option maxHeartbeats 1300000

inductive Trial (l : Edges A B) (p q : PredE A B) :
    (B → Option A) → Nat → Bool → Prop where
  | covered {M} (h : complete l p M) : Trial l p q M 0 true
  | blocked {M} (a : A) (u : left l p a) (f : ¬occupied M a)
      (z : ¬canGrow l p q M a) : Trial l p q M 0 false
  | isolated {M} (u : ∀ a, left l p a → occupied M a)
      (f : ¬complete l p M) : Trial l p q M 0 false
  | next {M N k b} (a : A) (u : left l p a) (f : ¬occupied M a)
      (h : canGrow l p q M a) (g : Partial l p q N)
      (kept : ∀ x, occupied M x ∨ x=a → occupied N x) (t : Trial l p q N k b) :
      Trial l p q M (k+1) b

variable {l : Edges A B} {p q : PredE A B} {M N : B → Option A}
variable [DecidableEq A] [DecidableEq B]

def sources (l : Edges A B) := Pick.unique (l.map Prod.fst)
noncomputable def filled (l : Edges A B) (M : B → Option A) := by
  classical
  exact (sources l).filter fun a => decide (occupied M a)

omit [DecidableEq B] in
theorem filledMem (x : A) : x∈filled l M ↔ x∈sources l ∧ occupied M x := by
  classical
  simp [filled]

omit [DecidableEq B] in
theorem filledND (l : Edges A B) (M : B → Option A) : (filled l M).Nodup :=
  List.Pairwise.filter _ (noRepeat _)

omit [DecidableEq B] in
theorem sizeBound (l : Edges A B) (M : B → Option A) :
    (filled l M).length ≤ (sources l).length ∧ (sources l).length≤l.length := by
  constructor
  · exact (filledND l M).length_le_of_subset (fun {_} t => (filledMem _).mp t |>.1)
  · have a : (sources l).length≤(l.map Prod.fst).length :=
      (show (sources l).Nodup from noRepeat _).length_le_of_subset
        (fun {_} t => (memUnique _ _).mp t)
    simpa using a

omit [DecidableEq B] in
theorem progress (a : A) (u : left l p a) (f : ¬occupied M a)
    (kept : ∀ x, occupied M x ∨ x=a → occupied N x) :
    (filled l M).length+1 ≤ (filled l N).length := by
  have nd : (a::filled l M).Nodup := List.nodup_cons.mpr
    ⟨fun v => f ((filledMem _).mp v).2,filledND _ _⟩
  apply nd.length_le_of_subset
  intro x t
  rcases List.mem_cons.mp t with rfl|t
  · obtain ⟨y,e⟩ := u.1
    exact (filledMem _).mpr ⟨(memUnique _ _).mpr (List.mem_map.mpr ⟨(_,y),e,rfl⟩),
      kept _ (.inr rfl)⟩
  · obtain ⟨a,b⟩ := (filledMem _).mp t
    exact (filledMem _).mpr ⟨a,kept _ (.inl b)⟩

theorem availableRun (g : Partial l p q M) : ∃ k b, Trial l p q M k b := by
  classical
  suffices aux : ∀ t : Nat, ∀ W, Partial l p q W →
      (sources l).length < (filled l W).length+t → ∃ k b, Trial l p q W k b from
    aux ((sources l).length+1) M g (by omega)
  intro t
  induction t with
  | zero =>
    intro W _ h;have := (sizeBound l W).1;omega
  | succ t ih =>
    intro W w h
    by_cases u : ∀ a, left l p a → occupied W a
    · by_cases e : complete l p W
      · exact ⟨_,_,.covered e⟩
      exact ⟨_,_,.isolated u e⟩
    obtain ⟨a,d⟩ := Classical.not_forall.mp u
    have z : left l p a := Classical.byContradiction (fun v => d (fun e => (v e).elim))
    have f : ¬occupied W a := fun v => d (fun _ => v)
    by_cases e : canGrow l p q W a
    · obtain ⟨N,g,k⟩ := grow w a f e
      have := progress a z f k
      obtain ⟨j,b,r⟩ := ih N g (by omega)
      exact ⟨_,_,.next a z f e g k r⟩
    exact ⟨_,_,.blocked a z f e⟩

omit [DecidableEq B] in
theorem Trial.bound {k b} (t : Trial l p q M k b) :
    (filled l M).length+k ≤ (sources l).length := by
  induction t with
  | covered | blocked | isolated => exact (sizeBound _ _).1
  | next a u f h g kept _ ih =>
    have := progress a u f kept
    omega

theorem Trial.correct {k b} (t : Trial l p q M k b)
    (u : Legal l p q) (g : Partial l p q M) :
    b=true ↔ possible l p q := by
  induction t with
  | covered h => exact ⟨fun _ => (criterion _ _ _ u).mpr ⟨_,g,h⟩,fun _ => rfl⟩
  | blocked a x f z =>
    refine ⟨by simp,fun w => ?_⟩
    obtain ⟨N,e,h⟩ := (criterion _ _ _ u).mp w
    exact False.elim (z (reachFree g e h a x f))
  | isolated v t =>
    refine ⟨by simp,fun w => ?_⟩
    obtain ⟨N,e,h⟩ := (criterion _ _ _ u).mp w
    exact False.elim (t (rightCovered g e h v))
  | next _ _ _ _ ng _ _ ih => exact ih ng

theorem extensionTest (u : Legal l p q) :
    (∃ k b, Trial l p q (fun _ => none) k b) ∧
    ∀ k b, Trial l p q (fun _ => none) k b →
      (b=true ↔ possible l p q) ∧ k+1≤(sources l).length+1 ∧ k+1≤l.length+1 := by
  have z : Partial l p q (fun _ => none) := ⟨by simp,by simp⟩
  refine ⟨availableRun z,fun k b t => ⟨t.correct u z,?_⟩⟩
  have := t.bound
  have w := (sizeBound l (fun _ => none)).2
  omega

#print axioms extensionTest
end OPAC.Local.Residual
