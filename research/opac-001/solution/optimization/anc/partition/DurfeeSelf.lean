import TailWing
import CrankSquare
import DissectRank
/-! Summing the squares with two transposed excess diagrams. -/
namespace OPAC.Tail.Wing
open Crank (square squareSpec extractSpec extractSquare)

def excess (d : Nat) (t : Int) : List Shape :=
  if 0≤t ∧ t%2=0 then enumP (t.toNat/2+d+1) (t.toNat/2) d else []

theorem excessMem (d : Nat) (t : Int) (x : Shape) :
    x∈excess d t ↔ Valid d x ∧ 2*(x.sum:Int)=t := by
  unfold excess
  split
  · rw [spec _ _ _ _ (by omega)]
    exact and_congr_right (fun _ => by omega)
  · simp only [List.not_mem_nil,false_iff]
    omega

theorem excessND (d : Nat) (t : Int) : (excess d t).Nodup := by
  unfold excess; split
  · exact OPAC.unique _ _ _ (by omega)
  · exact List.nodup_nil

theorem excessSize (d : Nat) (t : Int) : ((excess d t).length:Int)=B d t := by
  unfold excess B Packed.restricted
  split <;> rfl

def block (N d : Nat) := (excess d (N-↑(d*d:Nat):Int)).map (square d)

theorem blockSpec (N d : Nat) (x : Shape) :
    x ∈ block N d ↔ x∈self N ∧ (Crank.extract N x).1=d := by
  have bound (u : Nat) : u≤u*u := by
    cases u with
    | zero => decide
    | succ u => rw [Nat.mul_succ];omega
  rw [block,List.mem_map,memSelf]
  constructor
  · rintro ⟨m,g,rfl⟩
    obtain ⟨v,w⟩ := (excessMem _ _ _).mp g
    obtain ⟨a,b,_,c⟩ := squareSpec v
    have := bound d
    rw [extractSquare v (by omega)]
    exact ⟨⟨a,by omega,b⟩,rfl⟩
  · rintro ⟨⟨v,w,b⟩,rfl⟩
    obtain ⟨a,t⟩ := extractSpec (k:=N) v b (by have := cutSpec v;omega)
    have z := (squareSpec a).2.2.2
    rw [t,w] at z
    exact ⟨_,(excessMem _ _ _).mpr ⟨a,by omega⟩,t⟩

theorem blockND (N d : Nat) : (block N d).Nodup := by
  apply ndMap (excessND _ _)
  intro x h y g e
  have a := ((excessMem _ _ _).mp h).1
  have b := ((excessMem _ _ _).mp g).1
  have t := congrArg (Crank.extract d) e
  rw [extractSquare a (Nat.le_refl _),extractSquare b (Nat.le_refl _)] at t
  exact (Prod.mk.inj t).2

theorem blockPerm (N : Nat) : (self N).Perm ((List.range (N+1)).flatMap (block N)) := by
  have h := Dissect.ndFlat (block N) _ (List.nodup_range (n:=N+1)) (blockND N)
    (fun a b x u v => ((blockSpec _ _ _).mp u).2.symm.trans ((blockSpec _ _ _).mp v).2)
  apply (List.perm_ext_iff_of_nodup (ndSelf _) h).mpr
  intro x
  rw [List.mem_flatMap]
  constructor
  · intro m
    obtain ⟨v,sx,w⟩ := memSelf.mp m
    obtain ⟨a,t⟩ := extractSpec (k:=N) v w (by have := cutSpec v;omega)
    have b := (squareSpec a).2.2.1
    rw [t] at b
    have := cutSpec v
    exact ⟨(Crank.extract N x).1,List.mem_range.mpr (by omega),(blockSpec _ _ _).mpr ⟨m,rfl⟩⟩
  · rintro ⟨d,_,m⟩;exact ((blockSpec _ _ _).mp m).1

theorem selfSquares (N : Nat) : (s N : Int) =
    Dissect.total (List.range (N+1)) (fun d => B d ((N:Int)-↑(d*d:Nat))) := by
  unfold s
  rw [(blockPerm N).length_eq]
  suffices g : ∀ l : List Nat, ((l.flatMap (block N)).length:Int)=
      Dissect.total l (fun d => B d ((N:Int)-↑(d*d:Nat))) from g _
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,Int.natCast_add,ih,block,List.length_map,excessSize]
    simp [Dissect.total]
#print axioms blockPerm
#print axioms selfSquares
end OPAC.Tail.Wing
