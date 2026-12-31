import Codings
import Rounding
/-! The two numberings of the ordered paths and the two block orders of the Python file.
`variant` with `rounded := false` and the serial block order is the ordered evaluator itself.
All four variants are conjugate to it by a relabelling which keeps the weight and commutes
with the reflection, so all are optimal at the progressions. The Python source itself
is not a Lean object: `variant` is a transcription of it. -/
namespace OPAC.Rounding
variable {α β : Type}
def Bin.map (f : α → β) : Bin α → Bin β
  | nil => nil
  | leaf a => leaf (f a)
  | fork l r => fork (l.map f) (r.map f)
theorem mapLeaves (f : α → β) (t : Bin α) : (t.map f).leaves=t.leaves.map f := by
  induction t <;> simp_all [Bin.map,Bin.leaves]
end OPAC.Rounding

namespace OPAC.PartitionDP
open OPAC.Rounding
/-- The binary prefix tree below a node: the ordered legal children are bisected and
a single child is not a branching. -/
def grow (r : Bool) (n : Nat) : Nat → Node → Bin Word
  | 0,z => if terminal r z then .leaf [] else .nil
  | d+1,z => if terminal r z then .leaf [] else
      bisect ((symbols n).filterMap fun x => (step r z x).map fun w => (grow r n d w).map (List.cons x))
def prefixTree (r : Bool) (n i : Nat) (m : Mode) : Bin Word :=
  bisect ((symbols n).filterMap fun x => (root r n i m x).map fun z => (grow r n n z).map (List.cons x))

theorem flatFilter {α β γ : Type} (l : List α) (f : α → Option β) (g : β → List γ) :
    (l.filterMap f).flatMap g=l.flatMap fun x => (f x).elim [] g := by
  induction l with
  | nil => rfl
  | cons x l ih => cases e : f x <;> simp [e,ih]
theorem noStep {r : Bool} {z : Node} (t : terminal r z=true) (x : Symbol) : step r z x=none := by
  rcases x with ⟨i,j⟩
  cases r <;> simp [terminal] at t <;> simp [step] <;> omega
theorem growLeaves (r : Bool) (n d : Nat) (z : Node) : (grow r n d z).leaves=allPaths r n d z := by
  induction d generalizing z with
  | zero => unfold grow allPaths start;split <;> rfl
  | succ d ih =>
    unfold grow allPaths start
    split
    · rename_i t
      have e : (symbols n).flatMap (block r z (allPaths r n d))=[] := by
        rw [List.flatMap_eq_nil_iff];intro x _;simp [block,noStep t]
      rw [e];rfl
    · rw [bisectLeaves,flatFilter,List.nil_append]
      apply congrArg (fun f => (symbols n).flatMap f)
      funext x
      unfold block
      cases step r z x with
      | none => rfl
      | some w => simp [mapLeaves,ih]
theorem treeLeaves (r : Bool) (n i : Nat) (m : Mode) : (prefixTree r n i m).leaves=fibre r n i m := by
  unfold prefixTree fibre
  rw [bisectLeaves,flatFilter]
  apply congrArg (fun f => (symbols n).flatMap f)
  funext x
  cases root r n i m x with
  | none => rfl
  | some w => simp [mapLeaves,growLeaves]
end OPAC.PartitionDP

namespace OPAC.Engine
open OPAC.PartitionDP OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation OPAC.Rounding
variable {r : Bool} {n h : Nat}

/-- Position in the ordered list of paths. -/
def ordered (r : Bool) (n : Nat) : Coding where
  num k p := (fibre r n k.w k.mode).idxOf p
  word k i := (fibre r n k.w k.mode)[i]?
/-- Two-tree rounding between the prefix tree and the bisected interval. -/
def rounded (r : Bool) (n : Nat) : Coding where
  num k p := let t := prefixTree r n k.w k.mode; (pair t (interval 0 t.size) p).getD 0
  word k i := let t := prefixTree r n k.w k.mode; pair (interval 0 t.size) t i

theorem orderedValid (r : Bool) (n : Nat) : (ordered r n).Valid r n := by
  intro k _
  constructor
  · intro p m
    have a := List.idxOf_lt_length_of_mem m
    exact ⟨a,by simp only [ordered];rw [List.getElem?_eq_getElem a,List.getElem_idxOf]⟩
  · intro i a
    refine ⟨_,List.getElem_mem a,by simp [ordered,a],?_⟩
    exact (uniquePaths r n k.w k.mode).idxOf_getElem i a

theorem roundedValid (r : Bool) (n : Nat) : (rounded r n).Valid r n := by
  intro k _
  have l := treeLeaves r n k.w k.mode
  have z := Bin.sizeLeaves (prefixTree r n k.w k.mode)
  rw [l] at z
  have i := intervalLeaves 0 (prefixTree r n k.w k.mode).size
  have j := Bin.sizeLeaves (interval 0 (prefixTree r n k.w k.mode).size)
  rw [i,List.length_range',Nat.sub_zero] at j
  constructor
  · intro p m
    obtain ⟨b,u,e,f⟩ := paired (S:=interval 0 (prefixTree r n k.w k.mode).size) j.symm
      (by rw [i];exact List.nodup_range') (by rw [l];exact m)
    rw [i,List.mem_range'_1] at u
    simp only [rounded,e,Option.getD_some]
    exact ⟨by omega,f⟩
  · intro a u
    obtain ⟨b,v,e,f⟩ := paired (T:=interval 0 (prefixTree r n k.w k.mode).size) (a:=a) j
      (by rw [l];exact uniquePaths _ _ _ _) (by rw [i,List.mem_range'_1];omega)
    rw [l] at v
    exact ⟨b,v,e,by simp only [rounded,f,Option.getD_some]⟩

/-- The blocks of a kind together: first all the straight ones, then all the bent ones. -/
def byKind (l : List Block) : List Block := l.filter (fun b => !b.bent)++l.filter Block.bent
theorem kindPerm (l : List Block) : (byKind l).Perm l := by
  unfold byKind
  have := List.filter_append_perm (fun b : Block => !b.bent) l
  simpa using this

def variant (round kind r f : Bool) (h n : Nat) (x : Shape) : Option Shape :=
  let l := (deck ((lists r n).map List.length) n h).1
  evaluate (if round then rounded r n else ordered r n) (if kind then byKind l else l) r f h n x

/-- The ordered evaluator is one of the variants. -/
theorem executeVariant (f : Bool) (h : Nat) (x : Shape) (v : IsPart x) (big : 2≤x.sum) :
    (execute r f h x).1=variant false false r f h x.sum x := by
  rw [executeReference r f h x v big]
  unfold reference variant evaluate place table
  simp only [picked,ordered]
  rfl

/-- The trees and lists of all keys, for sharing between inputs of one size. -/
def trees (r : Bool) (n : Nat) : List (Bin Word) := (keys n).map fun k => prefixTree r n k.1 k.2
def pickTree (t : List (Bin Word)) (k : Key) : Bin Word := t[slot k]?.getD .nil
theorem pickedTree (r : Bool) (n : Nat) (k : Key) :
    pickTree (trees r n) k=prefixTree r n k.w k.mode := by
  obtain ⟨w,p⟩ := k
  cases w with
  | zero => cases p <;> simp [pickTree,slot,trees,keys,Key.mode]
  | succ w =>
    by_cases u : w<n
    · simp [pickTree,slot,trees,keys,Key.mode,u]
    · have a : pickTree (trees r n) ⟨w+1,p⟩=.nil := by simp [pickTree,slot,trees,keys,u]
      have b : ∀ x∈symbols n, (root r n (w+1) Mode.free x).map
          (fun z => (grow r n n z).map (List.cons x))=none := by
        rintro ⟨i,j⟩ _
        cases r <;> simp [root] <;> omega
      rw [a]
      simp only [Key.mode,Nat.succ_ne_zero,ite_false,prefixTree]
      rw [List.filterMap_eq_nil_iff.mpr b,bisect]
def shared (round : Bool) (l : List (List Word)) (t : List (Bin Word)) : Coding where
  num k p := if round then let t := pickTree t k; (pair t (interval 0 t.size) p).getD 0
    else (pick l k).idxOf p
  word k i := if round then let t := pickTree t k; pair (interval 0 t.size) t i else (pick l k)[i]?
theorem sharedEq (r : Bool) (n : Nat) (round : Bool) :
    shared round (lists r n) (trees r n)=if round then rounded r n else ordered r n := by
  unfold shared rounded ordered
  simp only [picked,pickedTree]
  cases round <;> rfl
/-- What `VariantDriver` prints is `variant`. -/
theorem sharedVariant (round kind f : Bool) (h : Nat) (x : Shape) :
    evaluate (shared round (lists r n) (trees r n))
      (if kind then byKind (deck ((lists r n).map List.length) n h).1
        else (deck ((lists r n).map List.length) n h).1) r f h n x=variant round kind r f h n x := by
  rw [sharedEq];rfl

section
variable {X : Type} {A : World X} {S F : Bij X X}
/-- Being optimal passes to a conjugate by a symmetry of the weighted set. -/
theorem conjAttains (w : ∀ x, A.wt (S.f x)=A.wt x) (c : ∀ x, S.f (A.rev x)=A.rev (S.f x))
    (big : 2≤h) {e : Int} (l : Variation.Perm.Laws A h F) (a : Attains l e)
    (lo : Lower (conjLaws w c l) e) : Attains (conjLaws w c l) e := by
  have s := (conjSpread (F:=F) w _).mpr a.1
  have j := (conjJumps (F:=F) w _).mpr a.2.1
  have q := (conjCost (F:=F) w).trans a.2.2.2
  have k := charge big (conjLaws w c l)
  rw [q] at k
  have g : 0<2*(modulus h-1) := by unfold modulus Variation.Perm.period;omega
  have p := Int.le_of_mul_le_mul_left k g
  have b := lo.2.2.2 s
  exact ⟨s,j,by omega,q⟩
end

/-- Every numbering and every block order gives a conjugate of the ordered permutation. -/
theorem Setting.conjugated (s : Setting r n h) {c : Coding} (g : c.Valid r n) {l : List Block}
    (p : l.Perm (board r n h)) :
    ∃ S : Bij (Part n) (Part n),
      (∀ x, (world r s.big).wt (S.f x)=(world r s.big).wt x) ∧
      (∀ x, S.f ((world r s.big).rev x)=(world r s.big).rev (S.f x)) ∧
      ∀ f x, evaluate c l r f h n x.val=
        some (if f then (conjugate S s.perm).f x else (conjugate S s.perm).g x).val := by
  have v := s.reorderValid g p
  refine ⟨s.relabel v,s.relabelWeight v,s.relabelFlip v,?_⟩
  intro f x
  rw [s.evaluateOrder g p,s.evaluated v]
  cases f <;> rfl

theorem boardDeck (r : Bool) (n h : Nat) : board r n h=(deck ((lists r n).map List.length) n h).1 :=
  (tableEq r h n).symm

theorem Setting.variants (s : Setting r n h) (round kind : Bool) :
    ∃ S : Bij (Part n) (Part n),
      (∀ x, (world r s.big).wt (S.f x)=(world r s.big).wt x) ∧
      (∀ x, S.f ((world r s.big).rev x)=(world r s.big).rev (S.f x)) ∧
      ∀ f x, variant round kind r f h n x.val=
        some (if f then (conjugate S s.perm).f x else (conjugate S s.perm).g x).val := by
  have v : (if round then rounded r n else ordered r n).Valid r n := by
    cases round
    · exact orderedValid r n
    · exact roundedValid r n
  have p : (if kind then byKind (board r n h) else board r n h).Perm (board r n h) := by
    cases kind
    · exact .refl _
    · exact kindPerm _
  unfold variant
  dsimp only
  rw [←boardDeck]
  exact s.conjugated v p

/-- The statement of `Realizes`, for a variant and without a count of operations, together
with the relabelling to the ordered evaluator. -/
def RealizesVariant (round kind : Bool) (n h : Nat) (r : Bool) (A : World (Part n)) (e : Int) : Prop :=
  ∃ (S F G : Bij (Part n) (Part n)) (l : Variation.Perm.Laws A h F) (m : Variation.Perm.Laws A h G),
    (∀ x, A.wt (S.f x)=A.wt x) ∧ (∀ x, S.f (A.rev x)=A.rev (S.f x)) ∧
    G=conjugate S F ∧ Attains l e ∧ Attains m e ∧
    (∀ x t, Fibre.run G.f x t=x ↔ t%(2*h+1)=0) ∧
    (∀ x : Part n, ∀ f : Bool,
      (execute r f h x.val).1=some (if f then F.f x else F.g x).val ∧
      variant round kind r f h n x.val=some (if f then G.f x else G.g x).val) ∧
    ∀ {H}, (u : Variation.Perm.Laws A h H) → Lower u e

theorem realizesVariant {e : Int} (v : 2≤n) (big : 2≤h) (c : Coefficients (world r v) h e)
    (lo : ∀ {G}, (u : Variation.Perm.Laws (world r v) h G) → Lower u e) (round kind : Bool) :
    RealizesVariant round kind n h r (world r v) e := by
  let s := setting v (by omega : 0<h) c
  obtain ⟨S,w,q,g⟩ := s.variants round kind
  refine ⟨S,s.perm,_,s.laws,conjLaws w q s.laws,w,q,rfl,s.optimal big c (lo _),
    conjAttains w q big s.laws (s.optimal big c (lo _)) (lo _),?_,?_,lo⟩
  · intro x t
    rw [conjPeriod]
    exact s.exactPeriod _ t
  · intro x f
    refine ⟨?_,g f x⟩
    cases f
    · exact (s.actual false x).1
    · exact (s.actual true x).1

variable {k : Nat}
theorem rankVariant (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) (round kind : Bool) :
    RealizesVariant round kind n h true (Crank.rankWorld n) (rankE (modulus h) n) :=
  realizesVariant (r:=true) (by omega : 2≤n) (by omega : 2≤h)
    (rankCoefficients prog (Tail.rankMonotone n)) (fun l => rankLower prog l) round kind

theorem crankVariant (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) (round kind : Bool) :
    RealizesVariant round kind n h false (Crank.ordinary (show 2≤n by omega)) (crankE k) := by
  have v : 2≤n := by omega
  exact realizesVariant (r:=false) v (by omega : 2≤h)
    (actualCrank v pos prog (Crank.Tail.decreasing v)) (fun l => crankLower v pos prog l) round kind
#print axioms executeVariant
#print axioms Setting.conjugated
#print axioms roundedValid
#print axioms rankVariant
#print axioms crankVariant
end OPAC.Engine
