import Complete
import Board
namespace OPAC.Engine
open PartitionDP

def pairs (h : Nat) (b : Block) := capacity h ⟨0,true⟩ b

theorem zeroSplit (h : Nat) (hp : 0<h) (b : Block) (v : proper b) :
    allAt h 0 b=zero h b+pairs h b+pairs h (mirror b) := by
  have j : atWeight h b 0=0 ↔ atWeight h (mirror b) 0=0 := by
    constructor
    · intro e
      have z := hits h b 0
      rw [e] at z
      simpa using unchanged h hp _ _ (reflected h b 0 z)
    · intro e
      have z := hits h (mirror b) 0
      rw [e] at z
      simpa [mirror] using unchanged h hp _ _ (reflected h (mirror b) 0 z)
  by_cases e : atWeight h b 0=0
  · simp [allAt,zero,pairs,capacity,e,j.mp e]
    simp only [mirror]
    unfold proper at v
    by_cases p : 0<b.i
    · simp [p,show b.i≠0 by omega,v.2.1 (by omega)];omega
    by_cases q : b.i=0
    · simp [q];omega
    simp [p,q,v.2.1 q];omega
  · simp [allAt,zero,pairs,capacity,e,mt j.mpr e]

theorem splitTotal (h : Nat) (hp : 0<h) (l : List Block) (u : ∀ b∈l, proper b) :
    (l.map (allAt h 0)).sum=volume h ⟨0,false⟩ l+volume h ⟨0,true⟩ l+
      volume h ⟨0,true⟩ (l.map mirror) := by
  induction l with
  | nil => simp [volume]
  | cons b l ih =>
    obtain ⟨a,c⟩ := List.forall_mem_cons.mp u
    specialize ih c
    simp only [List.map_cons,List.sum_cons,zeroSplit h hp b a,volume,zero,pairs] at *
    omega

theorem permSum {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp [ih]
  | swap i j l => simp;omega
  | trans _ _ a b => exact a.trans b

structure Inventory (r : Bool) (n h : Nat) (l : List Block) : Prop where
  properBlocks : ∀ b∈l, proper b
  symmetry : (l.map mirror).Perm l
  fixed : (l.map (zero h)).sum=(fibre r n 0 .fixed).length
  massZero : (l.map (allAt h 0)).sum=(fibre r n 0 .fixed).length+2*(fibre r n 0 .first).length
  positive : ∀ w, 0<w → (l.map (allAt h w)).sum=(fibre r n w .free).length

theorem Inventory.balance {r : Bool} {n h : Nat} (hp : 0<h) {l : List Block} (a : Inventory r n h l) :
    balanced r n h l := by
  refine ⟨fun b m => ⟨a.properBlocks b m,a.symmetry.mem_iff.mp (List.mem_map.mpr ⟨b,m,rfl⟩)⟩,?_⟩
  rintro ⟨w,q⟩ _
  by_cases e : w=0
  · subst w;cases q
    · exact a.fixed
    · have u := splitTotal h hp l a.properBlocks
      have j : volume h ⟨0,true⟩ (l.map mirror)=volume h ⟨0,true⟩ l :=
        permSum (a.symmetry.map (capacity h ⟨0,true⟩))
      have f : volume h ⟨0,false⟩ l=(fibre r n 0 .fixed).length := a.fixed
      rw [j,f,a.massZero] at u
      change volume h ⟨0,true⟩ l=(fibre r n 0 .first).length;omega
  · have z : capacity h ⟨w,q⟩=allAt h w := by funext b;simp [capacity,e,allAt]
    simpa [volume,z,Key.mode,e] using a.positive w (by omega)

theorem realized (r f : Bool) (h : Nat) (hp : 0<h) (x : Shape) (v : IsPart x)
    (big : 2≤x.sum)
    (a : Inventory r x.sum h (deck (preload r x.sum).1 x.sum h).1) :
    ∃ y : Shape, (execute r f h x).1=some y ∧ IsPart y ∧ y.sum=x.sum ∧
      (execute r f h x).2≤total x.sum :=
  complete r f h hp x v big (a.balance hp)
#print axioms realized
end OPAC.Engine
