import CoreRealise
namespace OPAC.Core
open List

abbrev Runners := List Shape
def weight (q : Runners) := (q.map List.sum).sum
def Good (q : Runners) := ∀ s ∈ q, IsPart s

/-- Ordered runner partitions of total size at most b. -/
def vectors : Nat → Nat → List Runners
| 0,_ => [[]]
| d+1,b => (List.range (b+1)).flatMap fun k =>
    (parts k).flatMap fun s => (vectors d (b-k)).map (s::·)

theorem vectors_iff (q : Runners) (d b : Nat) :
    q ∈ vectors d b ↔ q.length=d ∧ Good q ∧ weight q ≤ b := by
  induction d generalizing q b with
  | zero =>
    cases q <;> simp [vectors,Good,weight]
  | succ d ih =>
    cases q with
    | nil => simp [vectors]
    | cons a l =>
      constructor
      · intro m
        obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp m
        obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp m
        obtain ⟨q,hq,e⟩ := List.mem_map.mp m
        cases e
        obtain ⟨v,rfl⟩ := (Port.partsEq ..).mp hs
        obtain ⟨len,g,w⟩ := (ih ..).mp hq
        refine ⟨by simp [len], by simp [Good,v];exact g, ?_⟩
        have := List.mem_range.mp hk
        change a.sum + weight l ≤ b
        omega
      · rintro ⟨hl,g,w⟩
        change a.sum + weight l ≤ b at w
        refine List.mem_flatMap.mpr ⟨a.sum,List.mem_range.mpr (by omega),?_⟩
        refine List.mem_flatMap.mpr ⟨a,(Port.partsEq ..).mpr ⟨g a (by simp),rfl⟩,?_⟩
        apply List.mem_map_of_mem
        exact (ih ..).mpr ⟨by simpa using hl,fun s m => g s (by simp [m]),by omega⟩

def distinct {A : Type} [DecidableEq A] : List A → List A
| [] => []
| x::l => if x∈l then distinct l else x::distinct l

theorem distinct_iff {A : Type} [DecidableEq A] (x : A) (l : List A) :
    x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    rw [distinct];split
    · rename_i h
      simp only [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem distinct_unique {A : Type} [DecidableEq A] (l : List A) : (distinct l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [distinct];split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by rw [distinct_iff];assumption,ih⟩

def labels (n : Nat) :=
  (distinct (vectors 10 (n/10))).map fun q => (q,n-10*weight q)

theorem labels_iff (n : Nat) (q : Runners) (k : Nat) :
    (q,k) ∈ labels n ↔ q.length=10 ∧ Good q ∧ k+10*weight q=n := by
  simp only [labels,List.mem_map,distinct_iff,vectors_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨u,v,w⟩,rfl,rfl⟩
    exact ⟨u,v,by omega⟩
  · rintro ⟨u,v,w⟩
    exact ⟨q,⟨u,v,by omega⟩,rfl,by omega⟩

theorem labels_unique (n : Nat) : ((labels n).map Prod.fst).Nodup := by
  simpa only [labels,List.map_map,show (Prod.fst ∘ (fun q : Runners => (q,n-10*weight q))) =
    id from rfl,List.map_id] using distinct_unique (vectors 10 (n/10))

def objects (n : Nat) := family (labels n)

theorem objects_iff (n : Nat) (q : Runners) (c : Shape) :
    (q,c) ∈ objects n ↔ q.length=10 ∧ Good q ∧ c.sum+10*weight q=n ∧
      IsPart c ∧ ∀ b ∈ beads c, 10 ≤ b → b-10 ∈ beads c := by
  constructor
  · intro h
    obtain ⟨⟨q',k⟩,m,u⟩ := List.mem_flatMap.mp h
    obtain ⟨a,v,e⟩ := List.mem_map.mp u
    cases e
    obtain ⟨l,g,w⟩ := (labels_iff ..).mp m
    obtain ⟨⟨i,rfl⟩,b⟩ := (coreSpec ..).mp v
    exact ⟨l,g,w,i,b⟩
  · rintro ⟨l,g,w,i,b⟩
    exact List.mem_flatMap.mpr ⟨(q,c.sum),(labels_iff ..).mpr ⟨l,g,w⟩,
      List.mem_map.mpr ⟨c,(coreSpec ..).mpr ⟨⟨i,rfl⟩,b⟩,rfl⟩⟩

theorem family_unique (l : List (Runners × Nat)) (h : (l.map Prod.fst).Nodup) :
    (family l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons z l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    apply List.nodup_append.mpr
    refine ⟨?_,ih b,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun e f => e (congrArg Prod.snd f)) (coreUnique z.2)
    · intro x mx y my e
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp mx
      obtain ⟨u,mu,my⟩ := List.mem_flatMap.mp my
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp my
      exact a (List.mem_map.mpr ⟨u,mu,(congrArg Prod.fst e).symm⟩)

theorem objects_unique (n : Nat) : (objects n).Nodup := family_unique _ (labels_unique n)

#print axioms objects_iff
#print axioms objects_unique
end OPAC.Core
