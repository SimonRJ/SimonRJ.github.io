import TraceMap
import AccessSummary
/-! The recorded access counts are the counts of the traced runs, entry by entry.
Convention: a count is the number of distinct shapes of the input class met by the run, the input, the ends of every
wire read, and every conjugate taken. Block r of the inverse log holds the inputs of side r+1. -/
namespace Logged
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Counts in log order: i=0 forward transfer, i=1 inverse transfer, i=2 full turn. -/
def samples (t : Table) (i : Nat) : List Nat :=
  (List.range t.p).flatMap fun r => (List.range t.k).map fun x => sample t r i x
def replayed (t : Table) (data i : Nat) : Bool :=
  (List.range t.p).all fun r => (List.range t.k).all fun x => sample t r i x==at16 data (r*t.k+x)
theorem rangeBlocks (p k : Nat) (f : Nat → Nat) :
    (List.range (p*k)).map f=(List.range p).flatMap fun r => (List.range k).map fun x => f (r*k+x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul,List.range_add,List.map_append,ih,List.range_succ,List.flatMap_append,List.map_map]
    simp [Function.comp_def]
theorem replayedList {t : Table} {data i : Nat} (e : replayed t data i=true) :
    (List.range (t.p*t.k)).map (at16 data)=samples t i := by
  rw [rangeBlocks]
  unfold samples
  simp only [replayed,List.all_eq_true,List.mem_range,beq_iff_eq] at e
  have key : ∀ l : List Nat, (∀ r ∈ l, r<t.p) →
      l.flatMap (fun r => (List.range t.k).map fun x => at16 data (r*t.k+x))=
      l.flatMap (fun r => (List.range t.k).map fun x => sample t r i x) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,ih (fun q m => hl q (List.mem_cons_of_mem _ m))]
      congr 1
      exact List.map_congr_left (fun x m => (e r (hl r List.mem_cons_self) x (List.mem_range.mp m)).symm)
  exact key _ (fun r m => List.mem_range.mp m)
/-- Median m, maximum k, and the median as a share of the class in hundredths of a percent, for the traced counts.
Fewer than half of the entries lie below m and fewer than half above, so ties at m do not matter. -/
def Access (t : Table) (i m z : Nat) : Prop :=
  ((samples t i).filter (· < m)).length*2<t.p*t.k ∧ ((samples t i).filter (m < ·)).length*2<t.p*t.k ∧
  (∀ a ∈ samples t i, 0<a ∧ a≤t.k) ∧ t.k ∈ samples t i ∧ (20000*m+t.k)/(2*t.k)=z
theorem access {t : Table} {data i m z : Nat} (e : replayed t data i=true)
    (r : reports t.p t.k data m z=true) : Access t i m z := by
  have q := replayedList e
  unfold reports at r
  rw [q] at r
  simpa [Access,and_assoc] using r
theorem run4 : replayed tab4 log4_0 0=true ∧ replayed tab4 log4_1 1=true ∧ replayed tab4 log4_2 2=true := by decide +kernel
theorem run5 : replayed tab5 log5_0 0=true ∧ replayed tab5 log5_1 1=true ∧ replayed tab5 log5_2 2=true := by decide +kernel
theorem run9 : replayed tab9 log9_0 0=true ∧ replayed tab9 log9_1 1=true ∧ replayed tab9 log9_2 2=true := by decide +kernel
theorem run14 : replayed tab14 log14_0 0=true ∧ replayed tab14 log14_1 1=true ∧ replayed tab14 log14_2 2=true := by decide +kernel
theorem traced4 : Access tab4 0 1 10000 ∧ Access tab4 1 1 10000 ∧ Access tab4 2 1 10000 :=
  ⟨access run4.1 access4_0,access run4.2.1 access4_1,access run4.2.2 access4_2⟩
theorem traced5 : Access tab5 0 1 10000 ∧ Access tab5 1 1 10000 ∧ Access tab5 2 1 10000 :=
  ⟨access run5.1 access5_0,access run5.2.1 access5_1,access run5.2.2 access5_2⟩
theorem traced9 : Access tab9 0 2 3333 ∧ Access tab9 1 1 1667 ∧ Access tab9 2 1 1667 :=
  ⟨access run9.1 access9_0,access run9.2.1 access9_1,access run9.2.2 access9_2⟩
theorem traced14 : Access tab14 0 3 1111 ∧ Access tab14 1 1 370 ∧ Access tab14 2 2 741 :=
  ⟨access run14.1 access14_0,access run14.2.1 access14_1,access run14.2.2 access14_2⟩
#print axioms access
#print axioms traced4
#print axioms traced5
#print axioms traced9
#print axioms traced14
end Logged
