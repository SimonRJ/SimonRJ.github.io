import CrankWorld
import VariationCorrection
/-! Deleting a largest part in the upper half of the crank distribution.
All counts are those on the actual partition subtype. -/
namespace OPAC.Crank.Tail
open OPAC.Port OPAC.Tail OPAC.Fibre OPAC.Variation.Perm
variable {n m p : Nat}

theorem largeParts (u : Nat) (h : 0<u) (x : Shape) :
    2*(x.filter (fun i => u<i)).length ≤ x.sum := by
  induction x with
  | nil => simp
  | cons a x ih => by_cases e : u<a <;> simp [e] <;> omega

theorem noOnes {x : Shape} (s : x.sum=n) (w : crank x=m) (l : n≤2*m) :
    1∉x ∧ OPAC.width x=m := by
  unfold crank at w
  split at w
  next h =>
    exact ⟨List.count_eq_zero.mp h,by omega⟩
  next h =>
    have := largeParts (ones x) (by omega) x
    omega

theorem highPerm (h : 2≤n) (l : n≤2*m) (b : m≤n) :
    ((bare (n-m)).map (m::·)).Perm
      ((parts n).filter fun x => decide (crank x=m)) := by
  apply (List.perm_ext_iff_of_nodup (consUnique m _ (ndBare _)) ((ndParts n).filter _)).mpr
  intro x
  rw [List.mem_map,List.mem_filter,partsEq,decide_eq_true_eq]
  constructor
  · rintro ⟨y,t,rfl⟩
    obtain ⟨v,s,a⟩ := memBare.mp t
    have i : m≠1 := by
      intro q
      cases y with
      | nil => simp at s;omega
      | cons c y =>
        have z : 1≠c := fun e => a (List.mem_cons.mpr (.inl e))
        have := v.1
        rw [List.sum_cons] at s;omega
    have g := OPAC.Tail.widthSum y
    have z : ones (m::y)=0 := List.count_eq_zero.mpr (by simp [a,Ne.symm i])
    exact ⟨⟨⟨by omega,Nat.le_refl _,mono v (by omega)⟩,by rw [List.sum_cons];omega⟩,
      by rw [crank,ite_eq_left z];rfl⟩
  · rintro ⟨⟨v,s⟩,w⟩
    obtain ⟨a,z⟩ := noOnes s w l
    cases x with
    | nil => simp at s;omega
    | cons i x =>
      change i=m at z;subst i
      rw [List.sum_cons] at s
      exact ⟨x,memBare.mpr ⟨(cap v.2.2).1,by omega,fun e => a (List.mem_cons.mpr (.inr e))⟩,rfl⟩

theorem high (h : 2≤n) (l : n≤2*m) (b : m≤n) :
    (ordinary h).n m=(bare (n-m)).length := by
  rw [histogram,←(highPerm h l b).length_eq,List.length_map]

def P0 (x : Int) : Int := if x<0 then 0 else P x.toNat

theorem crankTail (h : 2≤n) (l : n≤2*m) (b : m≤n) :
    (ordinary h).n m=P0 ((n:Int)-m)-P0 ((n:Int)-m-1) := by
  rw [high h l b,P0,P0,ite_eq_right (by omega)]
  by_cases e : n=m
  · subst m
    rw [ite_eq_left (by omega),Int.sub_self,Nat.sub_self]
    rfl
  · rw [ite_eq_right (by omega),show ((n:Int)-m).toNat=n-m by omega,
      show ((n:Int)-m-1).toNat=n-m-1 by omega]
    have z := bareCount (n-m-1)
    rw [show n-m-1+1=n-m by omega] at z
    omega

theorem drop (h : 2≤n) (l : n≤2*m) (b : m+2≤n) :
    (ordinary h).n m-(ordinary h).n (m+1)=g (n-m) := by
  have a := bareCount (n-m-1)
  have c := bareCount (n-m-2)
  rw [show n-m-1+1=n-m by omega] at a
  rw [show n-m-2+1=n-m-1 by omega] at c
  rw [high h l (by omega),show (m:Int)+1=↑(m+1:Nat) by omega,
    high h (by omega) (by omega),show n-(m+1)=n-m-1 by omega]
  unfold g
  omega

theorem away (h : 2≤n) (a : p<n) (l : m+p<n) :
    (adjusted h p).n m=(ordinary h).n m := by
  rw [crankRestore h p]
  unfold restoreTerm
  rw [no (show (n:Int)≠m by omega),no (show (n:Int)-p≠m by omega),
    no (show -(n:Int)≠m by omega),no (show -((n:Int)-p)≠m by omega)]
  omega

theorem modDrop (h : 2≤n) (l : n≤2*m) (b : m+1+p<n) :
    (adjusted h p).n m-(adjusted h p).n (m+1)=g (n-m) := by
  rw [away h (by omega) (by omega),show (m:Int)+1=↑(m+1:Nat) by omega,
    away h (by omega) b,Int.natCast_succ]
  exact drop h l (by omega)

#print axioms crankTail
#print axioms modDrop
end OPAC.Crank.Tail
