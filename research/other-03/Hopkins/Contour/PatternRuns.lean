import Hopkins.Contour.PatternStatement
import Contour.ShiftAverage

/-! Consecutive blocks of a fitted row have different heights, so the block
sizes are the exact multiplicities of the parts. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Finset
namespace Contour
open Tilt Tilt.Growth Tilt.Layout Tilt.Sweep Tilt.Saddle

theorem ladder_runs {M L R b l : ℕ} {t : List ℕ} (p : 0 < step M) (s : step M ≤ thin)
    (room : spread*((L:ℝ)+1) ≤ T M) (wide : 2 ≤ step M*R)
    (st : ValidStep M R b) (lo : 1 ≤ l) (top : l+t.length ≤ L) (g : Tail M (R+b) t) :
    Runs t (expand (heights M L (l+1) (R+b) t)) := by
  induction t generalizing R b l with
  | nil => exact Runs.nil
  | cons c t ih =>
    cases g with
    | more _ _ before next =>
      rw [List.length_cons] at top
      have wide' : 2 ≤ step M*(↑(R+b):ℝ) := wide.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right R b) p.le)
      have new := following p s (by have := st.wide;omega : 400 ≤ R+b) wide' before
      obtain ⟨_,d⟩ := ladder p s room wide' new (by omega : 1 ≤ l+1) (by omega) next
      rw [heights,expand]
      exact Runs.cons _ _ _ _ (fun h => lt_irrefl _ (d _ h).2)
        (ih wide' new (by omega : 1 ≤ l+1) (by omega) next)

theorem Shift.Sample.runs (a : Shift.Sample) : Runs a.ks a.row.dropLast := by
  have v := step_fine (initial a.h) a.S
  have start := initial_step a.h a.S
  have g := a.g.follows
  have wide := start_wide a.h a.S
  have rm := room_wide a.h a.S a.g
  have top : 1+a.L.length ≤ a.L.length+1 := by omega
  have r := ladder_runs v.1 v.2 rm wide start (l:=1) le_rfl top g
  obtain ⟨_,d⟩ := ladder v.1 v.2 rm wide start (l:=1) le_rfl top g
  have ks : a.ks = startBlock a.M :: second a.M :: a.L := by
    simp [Shift.Sample.ks,Shift.Sample.tail,Shift.Sample.fittedPlan,plan,Heights.shape,startBlock]
  have row : a.row.dropLast = List.replicate (startBlock a.M) a.x ++
      (List.replicate (second a.M) a.y ++
        expand (heights a.M (a.L.length+1) 2 (startBlock a.M+second a.M) a.L)) := by
    change (OPAC038.Fit.shape _ _ _ _ _).dropLast = _
    rw [OPAC038.Fit.shape,List.dropLast_concat]
    rfl
  have hy := a.fit.adjustment.1
  have hx := a.fit.order
  have low : ∀ i ∈ expand (heights a.M (a.L.length+1) 2 (startBlock a.M+second a.M) a.L),
      i < a.y := fun i hi => (d i hi).2.trans_le hy
  rw [ks,row]
  refine Runs.cons _ _ _ _ ?_ (Runs.cons _ _ _ _ (fun h => lt_irrefl _ (low _ h)) r)
  intro h
  rcases List.mem_append.mp h with h|h
  · exact absurd (List.eq_of_mem_replicate h) (ne_of_gt hx)
  · exact lt_irrefl _ (hx.trans (low _ h))

end Contour
