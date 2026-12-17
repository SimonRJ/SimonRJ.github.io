import TailMargins
import Mixture

namespace TailData
open Finset TailDrop
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem record_shape (r : Record) (hr : r ∈ table) :
    190 ≤ r.lo ∧ r.lo ≤ r.hi ∧ (r.lo = 300 → r.gNum = 0) := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  have h := layout i hi
  rw [e] at h
  have bound := count
  obtain ⟨a,b,_,c⟩ := h
  split at b <;> omega

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Contains (r : Record) (t : F) : Prop :=
  r.left ≤ t ∧ (t ≤ r.right ∨ r.lo = 300)

theorem row_bounds (r : Record) (hr : r ∈ table) :
    (19/10:F) ≤ r.left ∧ (r.left:F) ≤ r.right := by
  obtain ⟨p,q,_⟩ := record_shape r hr
  have a : (190:F) ≤ (r.lo:F) := by exact_mod_cast p
  have b : (r.lo:F) ≤ (r.hi:F) := by exact_mod_cast q
  unfold Record.left Record.right
  constructor <;> linarith only [a,b]

theorem cover (t : F) (ht : 19/10 ≤ t) :
    ∃ r ∈ table, Contains r t := by
  have hcount := count
  have advance : ∀ j i : ℕ, i+j = 55 → ((190+2*(i:F))/100) ≤ t →
      ∃ r ∈ table, Contains r t := by
    intro j
    induction j with
    | zero =>
      intro i eq lo
      have hi : i < table.length := by omega
      obtain ⟨s,_,_,_⟩ := layout i hi
      refine ⟨table[i],List.getElem_mem hi,?_,Or.inr (by omega)⟩
      unfold Record.left
      rw [s]
      push_cast
      exact lo
    | succ j ih =>
      intro i eq lo
      have hi : i < table.length := by omega
      obtain ⟨s,u,_,_⟩ := layout i hi
      rw [if_pos (show i < 55 by omega),s] at u
      by_cases h : t ≤ table[i].right
      · refine ⟨table[i],List.getElem_mem hi,?_,Or.inl h⟩
        unfold Record.left
        rw [s]
        push_cast
        exact lo
      · apply ih (i+1) (by omega)
        unfold Record.right at h
        rw [u] at h
        push_cast at h ⊢
        linarith only [h]
  exact advance 55 0 rfl (by rw [Nat.cast_zero]; linarith only [ht])

theorem uniformMargin (r : Record) (hr : r ∈ table) (m : F) (hm : |m| ≤ 11/100) :
    (r.e:F)*(1/2000)+776/1000000 < lowerValue 8 r.cs ref eps m (11/100) := by
  obtain ⟨l,u⟩ := bothMargins (F:=F) r hr
  exact affineMargin 8 r.cs ref eps m (11/100) _ (by norm_num) hm l u

theorem actualMargin {ι : Type*} (r : Record) (hr : r ∈ table)
    (S : Finset ι) (mass Z : ι → F) (m : F) (hm : |m| ≤ 11/100)
    (errors : ∀ j ≤ 8, |moments S mass Z m j - ref j| ≤ eps j) :
    (r.e:F)*(1/2000)+776/1000000 < avg S mass (fun i => poly 8 r.cs (Z i)) := by
  obtain ⟨l,u⟩ := bothMargins (F:=F) r hr
  exact margin S mass Z 8 r.cs ref eps m (11/100) _ (by norm_num) hm errors l u

#print axioms record_shape
#print axioms row_bounds
#print axioms cover
#print axioms uniformMargin
#print axioms actualMargin

theorem intervals (r : Record) (hr : r ∈ table) :
    190 ≤ r.lo ∧ r.lo ≤ 300 ∧
      ((r.hi = r.lo + 2 ∧ r.lo < 300) ∨ (r.lo = 300 ∧ r.hi = 10000 ∧ r.gNum = 0)) := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  have h := layout i hi
  rw [e] at h
  have bound := count
  obtain ⟨a,b,_,c⟩ := h
  split at b <;> omega

def threshold : F := 4292/3000

def boundPenalty (r : Record) (v : F) : F :=
  if v < r.left then 0
  else if v < 2*r.left+137/1000-3/10 then (2*(r.left+137/1000)/(3/5)-1)*(v-r.left)
  else if v < 2*r.right+137/1000-3/10 ∨ r.lo = 300 then
    (v+137/1000-3/10)^2/(2*(3/5))
  else (2*(r.right+137/1000)/(3/5)-1)*(v-r.right)

def leftJump (r : Record) (v : F) : F := if (r.right:F)+27/1000 < v then (1:F) else 0
def rightJump (r : Record) (v : F) : F := if 2*(r.left:F)-137/1000 ≤ v then (1:F) else 0
def jump (r : Record) (v : F) : F := leftJump r v - 2*rightJump r v

/-- The pointwise tests required of one integer record. -/
def Valid (r : Record) (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  (∀ v : F, v ≤ threshold → poly 8 r.cs v ≤ 0) ∧
  (∀ v m : F, threshold ≤ v → (m = -(11/100) ∨ m = 11/100) →
    (v-m)*poly 8 r.cs v ≤ r.g*jump r v + r.e*(v-threshold-boundPenalty r v))

#print axioms intervals
end TailData
