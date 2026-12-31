import CensusPath
import Runtime
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.PartitionDP
noncomputable section
open Classical
variable {n : Nat}

theorem fixedIff (r : Bool) (v : 2≤n) (x : Part n) :
    (world r v).rev x=x ↔ accepts r ⟨0,false⟩ x := by
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  rw [acceptsIff r v x _ _ _ _ e]
  have u := pathWt r v x
  rw [e] at u
  have j := pathRev r v x
  rw [e] at j
  change _ ↔ (world r v).wt x=↑(0:Nat) ∧ CrankPath.scan .fixed p
  rw [fixedScan]
  constructor
  · intro g
    rw [g,e] at j
    exact ⟨(world r v).fixedZero g,(List.cons.inj j.symm).2⟩
  · rintro ⟨z,g⟩
    have t : a=b := by rw [z] at u;cases r <;> simp [score] at u <;> omega
    apply inject r v
    rw [j,e];subst b;simp [RankPath.swap] at *;exact g

theorem fixedMass (r : Bool) (v : 2≤n) :
    (world r v).s=get (preload r n).1 0 := by
  rw [(histogram r n).1]
  change _=((PartitionDP.fibre r n 0 .fixed).length:Int)
  rw [←show num (world r v).toEnum (accepts r ⟨0,false⟩)=↑(PartitionDP.fibre r n 0 .fixed).length from pathCount r v _]
  unfold World.s
  rw [show (fun x => (world r v).rev x=x)=accepts r ⟨0,false⟩ from funext (fun x => propext (fixedIff r v x))]

theorem pointMass (r : Bool) (v : 2≤n) (x : Part n) :
    ind ((world r v).wt x=0) = ind (accepts r ⟨0,false⟩ x)+ind (accepts r ⟨0,true⟩ x)+
      ind (accepts r ⟨0,true⟩ ((world r v).rev x)) := by
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  have j := pathRev r v x;rw [e] at j
  rw [acceptsIff r v x _ _ _ _ e,acceptsIff r v x _ _ _ _ e,
    acceptsIff r v _ _ b a (RankPath.swap p) j,World.flip]
  simp only [Key.mode,↓reduceIte,Bool.false_eq_true,Int.natCast_zero,Int.neg_eq_zero]
  by_cases t : (world r v).wt x=0
  · simp only [t, true_and]
    rcases oneSide p with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c]
  · simp [t]

theorem zeroMass (r : Bool) (v : 2≤n) : (world r v).n 0=mass (preload r n).1 0 := by
  let A := world r v
  have u : A.n 0=num A.toEnum (accepts r ⟨0,false⟩)+num A.toEnum (accepts r ⟨0,true⟩)+
      num A.toEnum (accepts r ⟨0,true⟩) := by
    let f := fun x : Part n => ind (accepts r ⟨0,true⟩ x)
    change _= _+OPAC.Fibre.total A.all f
    rw [changeVar A.toEnum A.toEnum A.refl f]
    unfold World.n num
    rw [←totalAdd,←totalAdd]
    exact byTerms _ (fun x _ => pointMass r v x)
  unfold A at u
  rw [pathCount,pathCount] at u
  rw [u,(histogram r n).1]
  simp [mass,get,keys,Key.mode];omega

theorem census (r : Bool) (v : 2≤n) : (world r v).n=mass (preload r n).1 := by
  have pos (w : Nat) (h : 0<w) : (world r v).n w=mass (preload r n).1 w := by
    rw [positiveKey r n w h]
    have u : (fun x => (world r v).wt x=w)=accepts r ⟨w,false⟩ := by
      funext x
      obtain ⟨a,b,p,e⟩ := pathCons r v x
      apply propext
      rw [acceptsIff r v _ _ _ _ _ e]
      simp [Key.mode,show w≠0 by omega,CrankPath.free]
    rw [World.n,u,pathCount]
    simp [Key.mode,show w≠0 by omega]
  funext i
  by_cases e : i=0
  · subst i;exact zeroMass r v
  by_cases t : i<0
  · rw [show i= -(i.natAbs:Int) by omega,World.evenN,pos _ (by omega)]
    simp [mass]
  rw [show i=(i.natAbs:Int) by omega,pos _ (by omega)]
#print axioms census
#print axioms fixedMass
end
end OPAC.Engine
