import CrankJZ
import DissectRank

/-! A finite interpretation of the reciprocal factors 1/(q²;q)_{d-1}
    as partitions with every part in [2,d], with a residual series. -/
namespace OPAC.Crank.JZ
noncomputable section
open Fibre Classical
open Dissect (enum enumMem)
set_option maxHeartbeats 2000000

theorem bareSmall (d : Nat) (n : Int) : Small (fun x : Shape => Bare d x ∧ (x.sum:Int)≤n) := by
  refine ⟨shapes n.toNat,?_⟩
  intro x h;exact shapesSpec (cap h.1.1).1 (by omega)

def xs (d : Nat) (n : Int) := enum (bareSmall d n)
theorem xsMem {x : Shape} {d : Nat} {n : Int} :
    x∈xs d n ↔ Bare d x ∧ (x.sum:Int)≤n := enumMem _ _
theorem xsND (d : Nat) (n : Int) : (xs d n).Nodup := Pick.noRepeat _
theorem xsNeg (d : Nat) {n : Int} (h : n<0) : xs d n=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x v;have := (xsMem.mp v).2;omega

theorem xsSmall (d : Nat) (hd : d≤1) {n : Int} (h : 0≤n) : xs d n=[[]] := by
  have p : (xs d n).Perm [[]] := by
    apply (List.perm_ext_iff_of_nodup (xsND _ _) (by simp)).mpr
    intro x
    cases x with
    | nil => simp [xsMem,Bare,Valid,h]
    | cons a x => simp [xsMem,Bare,Valid];grind
  simpa using p

theorem xsStep (d : Nat) (n : Int) : (xs (d+2) n).Perm
    (xs (d+1) n ++ (xs (d+2) (n-↑(d+2:Nat))).map (List.cons (d+2))) := by
  have nd : (xs (d+1) n ++ (xs (d+2) (n-↑(d+2:Nat))).map (List.cons (d+2))).Nodup :=
    List.nodup_append.mpr ⟨xsND _ _,consUnique _ _ (xsND _ _),by
      intro x hx y h e
      subst y
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      have := (xsMem.mp hx).1.1.2.1;omega⟩
  apply (List.perm_ext_iff_of_nodup (xsND _ _) nd).mpr
  intro x
  cases x with
  | nil => simp [xsMem,Bare,Valid]
  | cons a x =>
    simp [xsMem,Bare,Valid]
    by_cases e : a=d+2
    · subst a;grind
    · grind

def calcBlock (d : Nat) (f : U) (n : Int) := total (xs d n) (fun x => f (n-x.sum))

theorem calcStep (d : Nat) (f : U) (n : Int) :
    calcBlock (d+2) f n=calcBlock (d+1) f n+calcBlock (d+2) f (n-↑(d+2:Nat)) := by
  have p := xsStep d n
  unfold calcBlock total
  rw [permSum (p.map _),List.map_append,List.sum_append,List.map_map]
  congr 2
  apply List.map_congr_left;intro x _
  simp only [Function.comp_apply,List.sum_cons,Int.natCast_add]
  congr 1;omega

theorem blockSpec (d : Nat) (f : U) (l : low f) : block d f=calcBlock d f := by
  have first (d : Nat) (h : d≤1) : f=calcBlock d f := by
    funext n
    by_cases e : n<0
    · rw [calcBlock,xsNeg d e,l n e];rfl
    rw [calcBlock,xsSmall d h (by omega)];simp
  induction d with
  | zero => exact first _ (by omega)
  | succ d ih =>
    cases d with
    | zero => exact first _ (by omega)
    | succ d =>
      rw [block,ih]
      funext n
      suffices h : ∀ k : Nat, ∀ n : Int, n<k →
          G (d+2) (calcBlock (d+1) f) n=calcBlock (d+2) f n from h (n.toNat+1) n (by omega)
      intro k
      induction k with
      | zero =>
        intro m t
        rw [Gneg _ _ (by omega),calcBlock,xsNeg _ (by omega)];rfl
      | succ k hyp =>
        intro m t
        by_cases h : m<0
        · rw [Gneg _ _ h,calcBlock,xsNeg _ h];rfl
        rw [Gstep _ _ (by omega) m (by omega),calcStep d f m,hyp _ (by omega)]

theorem lenFlat {α β : Type} (l : List α) (f : α → List β) :
    ((l.flatMap f).length:Int)=total l (fun x => (f x).length) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.length_append,Int.natCast_add,ih,step]

#print axioms blockSpec
