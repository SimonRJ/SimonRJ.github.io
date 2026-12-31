import DissectLift
import Lateral
import Select

/-! Apply the pointwise Laurent computations to the full lattice
    coefficients at arbitrary energy, using the verified signed bridge.
    No hypotheses about lattice counts or finite truncations. -/
namespace OPAC.Dissect
open Slot
open Port (G geo geoSmall)
set_option maxHeartbeats 0
set_option maxRecDepth 50000
noncomputable section
variable {X : Type}

def sigma (i : Int) : Int := if i%2=0 then 1 else -1

def enum {P : X → Prop} [DecidableEq X] [DecidablePred P] (s : Small P) :=
  Pick.unique (s.choose.filter (fun x => decide (P x)))

theorem enumMem {P : X → Prop} [DecidableEq X] [DecidablePred P]
    (s : Small P) (x : X) : x ∈ enum s ↔ P x := by
  simp [enum];exact s.choose_spec x

theorem permute {l : List X} (nd : l.Nodup) (f : X → X)
    (h : ∀ x ∈ l, f x ∈ l ∧ f (f x)=x) :
    List.Perm (l.map f) l := by
  have d : (l.map f).Nodup := by
    refine List.Pairwise.map _ (R:=fun a b => f a ≠ f b) (fun _ _ t => t) ?_
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb hn e
    apply hn
    rw [←(h a ha).2, ←(h b hb).2,e]
  rw [List.perm_ext_iff_of_nodup d nd]
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (h y hy).1
  · intro hx
    exact List.mem_map.mpr ⟨_,(h x hx).1,(h x hx).2⟩

theorem totalPerm {l k : List X} (h : List.Perm l k) (w : X → Int) :
    (l.map w).sum = (k.map w).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih ig => exact ih.trans ig

theorem cancel {P : X → Prop} [DecidableEq X] [DecidablePred P]
    (s : Small P) (f : X → X) (w : X → Int)
    (h : ∀ x, P x → P (f x) ∧ f (f x)=x ∧ w (f x) = -w x) :
    ((enum s).map w).sum = 0 := by
  have perm := permute (show (enum s).Nodup from Pick.noRepeat _) f
    (fun x hx => by
      obtain ⟨a,b,_⟩ := h x ((enumMem s x).mp hx)
      exact ⟨(enumMem s _).mpr a,b⟩)
  have e := totalPerm perm w
  have change : ((enum s).map f).map w = (enum s).map (fun x => -w x) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => (h x ((enumMem s x).mp hx)).2.2)
  have neg (l : List X) : (l.map (fun x => -w x)).sum = -(l.map w).sum := by
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih];omega
  rw [change, neg] at e
  omega

def pt (x : G) : Point :=
  ⟨!x.1,x.2.1,x.2.2, -sigma (Port.sign x)⟩

def rowsAt (N : Int) : List Point := (enum (geoSmall N)).map pt

theorem unmarked (N : Int) : coeff (rowsAt N) sign = 0 := by
  unfold coeff rowsAt
  rw [List.map_map]
  apply cancel _ (Port.crossMate N).run
  intro x h
  obtain ⟨a,b,c⟩ := (Port.crossMate N).spec x h
  refine ⟨a,b,?_⟩
  simp only [Port.crossColor,Port.flip] at c
  simp only [Function.comp_apply,pt,sigma,sign]
  generalize (Port.crossMate N).run x = y at c ⊢
  rcases x with ⟨f,a,b⟩; rcases y with ⟨g,e,l⟩
  cases f <;> cases g <;> simp at c ⊢ <;> split <;> split <;> omega

theorem member {N : Int} {l : Point} (hl : l ∈ rowsAt N) :
    height l.isD l.a l.b = N := by
  obtain ⟨⟨f,a,b⟩,h,rfl⟩ := List.mem_map.mp hl
  rw [enumMem] at h
  cases f <;> simp [geo,Cell.rawP,height,pt] at * <;> grind

-- coeff(...full...) is the actual transposition-averaged cyclic
-- Fourier projection multiplied by 4p. Both sums range over the full
-- coefficient at doubled energy N.  slot chooses the residue pattern.
theorem project (n : Nat) (g r : Int) (slot : Slot) (h : All n g r slot)
    (hn : n=5 ∨ n=7) (N : Int)
    (he : N%n=energy n r slot%n) (i : Fin n) :
    coeff (rowsAt N) (full n g r i.val) =
    coeff (rowsAt N) (simple n r slot i.val) := by
  have h' : ∀ l ∈ rowsAt N, inSlot n r slot l := fun l hl => by
    unfold inSlot;rw [member hl,he]
  rw [superpose n g r slot h hn _ h' i,unmarked,Int.zero_mul,Int.add_zero]
