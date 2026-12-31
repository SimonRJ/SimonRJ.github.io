import Convolution
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm

def rowsFor (B : Int → Int) (s : Nat) (i : Int) := plan i (rest B s i).toNat (defect B s i).toNat s

theorem listed {a : List Nat} {n h : Nat} {B : Int → Int} (f : limit B n)
    (e : mass a=expand h 1 B) :
    (deck a n h).1=(span (n+1)).flatMap (rowsFor B (get a 0)) := by
  simp only [deck,span,List.flatMap_map,show 2*(n+1)+1=2*n+3 by omega]
  congr 1
  funext j
  simp only [planned f e,rowsFor,show (j:Int)-n-1=j-↑(n+1) by omega]

theorem totalFlat (l : List Int) (r : Int → List Block) (u : Block → Nat) :
    (((l.flatMap r).map u).sum:Int)=OPAC.Fibre.total l (fun i => ((r i).map u).sum) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,Int.natCast_add,ih,step]

theorem finiteParts {B : Int → Int} {n : Nat} (f : limit B n) (s : Int) :
    limit (defect B s) (n+1) ∧ limit (rest B s) (n+1) := by
  have g (i : Int) (u : i< -(n:Int) ∨ (n:Int)<i) : defect B s i=0 := by
    simp [defect,show i≠0 by omega,f i u]
  refine ⟨fun i v => g i (by omega),?_⟩
  intro i v
  rw [rest,g i (by omega),g (i-1) (by omega),g (i+1) (by omega),f i (by omega)];rfl

theorem planCost (s : Nat) (h : Nat) (hp : 0<h) (B : Int → Int) (v : Test B s)
    (w : Nat) (i : Int) :
    (((rowsFor B s i).map (allAt h w)).sum:Int)=
    window h (rest B s i) (w-i)+(window h (defect B s i) ((w:Int)+1-i)-
      window h (defect B s i) (w-i)+window h (defect B s i) ((w:Int)-1-i)) := by
  have g : 0≤defect B s i := by unfold defect;omega
  simp only [rowsFor,plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Int.natCast_add,piece h hp,Bool.false_eq_true,↓reduceIte,Int.toNat_of_nonneg g,
    Int.toNat_of_nonneg (v.1 i),show (w:Int)+1-i=w-i+1 by omega,show (w:Int)-1-i=w-i-1 by omega]

theorem correctTotals {a : List Nat} {n h : Nat} {B : Int → Int} (hp : 0<h)
    (f : limit B n) (e : mass a=expand h 1 B) (v : Test B (get a 0)) (w : Nat) :
    (((deck a n h).1.map (allAt h w)).sum:Int)=mass a w := by
  obtain ⟨d,c⟩ := finiteParts f (get a 0)
  rw [listed f e,totalFlat]
  simp only [planCost _ h hp _ v,totalAdd,totalSub,expanded _ _ _ d,expanded _ _ _ c]
  rw [conv,e]
#print axioms correctTotals
end OPAC.Engine
