import VariationRepair

/-! The four deficient cases checked directly against the partition
enumeration. A repeated midpoint means an additional interval. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
variable {X : Type} {A : World X} {F : Bij X X} {h : Nat} {b : Int}

def makeScores (h : Nat) (b : Int) (cs : List Int) :=
  (List.range (2*h+1)).flatMap (fun i => cs.map (fun c => c+shift h b i))

def multiplicity (cs : List Int) (j : Int) := (cs.count j:Int)

theorem generated (h : Nat) (b : Int) (cs : List Int) (m : Int) :
    ((makeScores h b cs).count m:Int)=expand h b (multiplicity cs) m := by
  have t (i : Nat) : (cs.map (fun c => c+shift h b i)).count m=cs.count (m-shift h b i) := by
    rw [List.count_eq_length_filter,List.count_eq_length_filter,List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro c _
    apply Bool.eq_iff_iff.mpr
    simp;omega
  unfold makeScores expand multiplicity
  generalize List.range (2*h+1)=ys
  induction ys with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.count_append,t,Int.natCast_add,ih,Fibre.step]

theorem scoreCount (A : World X) (m : Int) : A.n m=((Scores A).count m:Int) := by
  rw [Scores,List.count_eq_length_filter,List.filter_map,List.length_map]
  rw [World.n,numLen]
  congr 2
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp

theorem supportCenters (cs : List Int) : finite (multiplicity cs) := by
  induction cs with
  | nil => exact ⟨0,fun i _ => by simp [multiplicity]⟩
  | cons c cs ih =>
    obtain ⟨a,w⟩ := ih
    refine ⟨a+c.natAbs,?_⟩
    intro i q
    have x := w i (by omega)
    unfold multiplicity at x ⊢
    simp [show c≠i by omega,x]

def Repair (A : World X) (h : Nat) (b : Int) :=
  (∃ F, StrideLaws A h b F ∧ OffOne A h b F ∧
    Spread A F (b*(modulus h+1)) ∧ Jumps A F (b*(modulus h+1))) ∧
  ∀ F, StrideLaws A h b F →
    (∃ x, Fibre.width h b+b ≤ ((A.wt (F.f x)-A.wt x).natAbs:Int)) ∧
    ∀ bound, Spread A F bound ∨ Jumps A F bound → b*(modulus h+1)≤bound

theorem checkRepair (big : 2≤h) (pb : 0<b) (cs : List Int)
    (p : (Scores A).Perm (makeScores h b cs)) (z : multiplicity cs 0=A.s-2)
    (near : 1≤multiplicity cs b) : Repair A h b := by
  have e : A.n=expand h b (multiplicity cs) := by
    funext m;rw [scoreCount,p.count_eq,generated]
  have f := supportCenters cs
  have w : multiplicity cs 0<A.s := by omega
  refine ⟨repairUpper big pb f e (fun i => Int.natCast_nonneg _) z near,?_⟩
  intro F l
  exact ⟨repairObstruction (by omega) pb f e w l.step l.per l.flip,
    repairLower (by omega) pb f e w l.step l.per l.flip⟩

def adjustedWeight (n p : Nat) (x : Shape) : Int :=
  if x=[n] then (n:Int)-p else
  if x=List.replicate n 1 then (p:Int)-n else crank x

theorem adjustedScores {n : Nat} (v : 2≤n) (p : Nat) :
    Scores (Crank.adjusted v p)=(parts n).map (adjustedWeight n p) :=
  List.attachWith_map_val (f:=adjustedWeight n p) _

def nine : List Int := [-5,-3,-1,1,3,5]
def twelve : List Int := [-7,-5,-3,-3,-1,0,1,3,3,5,7]
def seventeen : List Int := [-10,-8,-6,-6,-4,-4,-4,-2,-2,-2,-2,-1,0,0,0,
  1,2,2,2,2,4,4,4,6,6,8,10]
def parityNine : List Int := [-5,-2,-1,1,2,5]

set_option maxRecDepth 200000
set_option maxHeartbeats 100000000

theorem fourRepairs :
    Repair (Crank.adjusted (n:=9) (by decide) 5) 2 1 ∧
    Repair (Crank.adjusted (n:=12) (by decide) 7) 3 1 ∧
    Repair (Crank.adjusted (n:=17) (by decide) 11) 5 1 ∧
    Repair (Crank.ordinary (n:=9) (by decide)) 2 2 := by
  refine ⟨checkRepair (by decide) (by decide) nine ?_ ?_ (by decide),
    checkRepair (by decide) (by decide) twelve ?_ ?_ (by decide),
    checkRepair (by decide) (by decide) seventeen ?_ ?_ (by decide),
    checkRepair (by decide) (by decide) parityNine ?_ ?_ (by decide)⟩
  all_goals first | rw [adjustedScores] | rw [crankScores] | rw [Crank.adjustedFixed] | rw [Crank.fixedCount]
  all_goals decide +kernel

#print axioms checkRepair
#print axioms fourRepairs
end OPAC.Variation.Perm
