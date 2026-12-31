import CoreBound
namespace OPAC.Core
open List
variable {F G : Type}

def kept (keep : F → G) (r : Run F) :=
  keep r.a = keep r.b ∧ keep r.a = keep r.c ∧ keep r.a = keep r.d ∧ keep r.a = keep r.e

def patch (x y : F) : List (Run F) :=
  (List.replicate 4 [⟨0,-1,x,y,y,y,y⟩,⟨0,1,x,x,x,y,x⟩]).flatten

def pureRun (x : F) (z : Key) : Run F := ⟨z.1,z.2,x,x,x,x,x⟩

def pureRows (x : F) (zs : List Key) := zs.map (pureRun x)

theorem pureSlots (x : F) (zs : List Key) :
    (pureRows x zs).flatMap positions = tag x (intervals zs) := by
  unfold pureRows tag intervals
  rw [List.flatMap_map,List.map_flatMap]
  rfl

theorem patchSlots (x y : F) :
    ((patch x y).flatMap positions).Perm (tag x exceptional ++ tag y unitSlots) := by
  have p : ((patch false true).flatMap positions).Perm
    (tag false exceptional ++ tag true unitSlots) := by decide +kernel
  exact p.map (fun z => (if z.1 then y else x,z.2))

theorem permuteFour {α : Type} (a b c d : List α) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  rw [List.append_assoc,List.append_assoc,← List.append_assoc b,← List.append_assoc c b]
  exact (List.perm_append_comm.append_right d).append_left a

theorem tagPerm (x : F) {l r : List Key} (p : l.Perm r) :
    (tag x l).Perm (tag x r) := p.map _

theorem tagAppend (x : F) (l r : List Key) : tag x (l++r) = tag x l ++ tag x r :=
  List.map_append

def repaired (x y : F) :=
  pureRows x starts34 ++ pureRows y starts24 ++ patch x y

theorem repairedSlots (x y : F) :
    ((repaired x y).flatMap positions).Perm (tag x (keys 34) ++ tag y (keys 24)) := by
  unfold repaired
  rw [List.flatMap_append,List.flatMap_append,pureSlots,pureSlots]
  apply List.Perm.trans ((patchSlots x y).append_left _)
  apply List.Perm.trans (permuteFour _ _ _ _)
  rw [←tagAppend,←tagAppend]
  exact (tagPerm x tiles34.symm).append (tagPerm y tiles24.symm)

def lowSizes := [4,9,14,19,24,29]
theorem validSmall (n : Nat) (h : n ∈ lowSizes) :
    (keys n).Perm (intervals (positive n)) := by
  have b : n≠34 := by simp [lowSizes] at h;omega
  have e : n∈sizes := by simp [sizes,lowSizes] at *;omega
  simpa [negative,b,intervals] using signed n e

def tailEntries (z : List (F × Nat)) := z.flatMap (fun u => tag u.1 (keys u.2))
def tailRows (z : List (F × Nat)) := z.flatMap (fun u => pureRows u.1 (positive u.2))

theorem tailSlots (l : List (F × Nat)) (h : ∀ z ∈ l, z.2 ∈ lowSizes) :
    ((tailRows l).flatMap positions).Perm (tailEntries l) := by
  induction l with
  | nil => exact .nil
  | cons u l ih =>
    rw [show tailRows (u::l) = pureRows u.1 (positive u.2) ++ tailRows l from List.flatMap_cons,
        List.flatMap_append,pureSlots]
    exact (tagPerm u.1 (validSmall _ (h u (by simp))).symm).append
      (ih (fun z m => h z (List.mem_cons_of_mem _ m)))

theorem patchKept (x y : F) (keep : F → G) (e : keep x=keep y) :
    ∀ r ∈ patch x y, kept keep r := by
  simp [patch, List.replicate_succ,kept,e]

theorem repairedKept (x y : F) (keep : F → G) (e : keep x=keep y) :
    ∀ r ∈ repaired x y, kept keep r := by
  intro r h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h <;>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp h <;> simp [pureRun,kept]
  · exact patchKept _ _ _ e _ h

theorem tailKept (l : List (F × Nat)) (keep : F → G) :
    ∀ r ∈ tailRows l, kept keep r := by
  intro r h
  obtain ⟨z,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  simp [pureRun,kept]

variable [DecidableEq F]
theorem patchCost (x y : F) (h : x≠y) :
    total mixed (patch x y)=8 ∧ total moves (patch x y)=16 := by
  simp [patch,total,List.replicate_succ,mixed,moves,step,h,Ne.symm h]
theorem pureCost (x : F) (l : List Key) :
    total mixed (pureRows x l)=0 ∧ total moves (pureRows x l)=0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [show pureRows x (a::l) = pureRun x a::pureRows x l from List.map_cons,
      total_cons,total_cons,ih.1,ih.2]
    simp [pureRun,mixed,moves,step]
theorem tailCost (l : List (F × Nat)) :
    total mixed (tailRows l)=0 ∧ total moves (tailRows l)=0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons u l ih =>
    rw [show tailRows (u::l) = pureRows u.1 (positive u.2) ++ tailRows l from List.flatMap_cons,
        total_append,total_append,(pureCost _ _).1,(pureCost _ _).2,ih.1,ih.2]
    decide

/-- X and Y are the empty quotient and a one-box quotient on any free
runner. The other fibres can carry any smaller admissible core size.
The function keep reads the quotient components required to stay fixed. -/
theorem sharp (x y : F) (xy : x≠y) (l : List (F × Nat))
    (rest : ∀ z ∈ l, z.1 ≠ x ∧ z.2 ∈ lowSizes)
    (keep : F → G) (same : keep x=keep y) :
    let all := tag x (keys 34) ++ tag y (keys 24) ++ tailEntries l
    (∀ rs : List (Run F), (rs.flatMap positions).Perm all →
      8 ≤ total mixed rs ∧ 16 ≤ total moves rs) ∧
    (∃ rs : List (Run F), (rs.flatMap positions).Perm all ∧
      total mixed rs=8 ∧ total moves rs=16 ∧ ∀ r ∈ rs, kept keep r) := by
  dsimp only
  constructor
  · intro rs h
    rw [List.append_assoc] at h
    apply unavoidable x rs _ _ h
    intro z m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      exact Ne.symm xy
    · obtain ⟨u,hu,mu⟩ := List.mem_flatMap.mp m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mu
      exact (rest u hu).1
  · refine ⟨repaired x y ++ tailRows l, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append]
      exact (repairedSlots x y).append (tailSlots l (fun z m => (rest z m).2))
    · unfold repaired
      simp only [total_append,(pureCost _ _).1,(tailCost _).1,(patchCost _ _ xy).1]
      decide
    · unfold repaired
      simp only [total_append,(pureCost _ _).2,(tailCost _).2,(patchCost _ _ xy).2]
      decide
    · intro r m
      exact (List.mem_append.mp m).elim (repairedKept _ _ _ same r) (tailKept _ _ r)

#print axioms sharp
end OPAC.Core
