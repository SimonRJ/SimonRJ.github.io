import DurfeeSelf
import CrankWorld

/-!
The Berkovich--Garvan fixed-point identity, coefficient by coefficient.
The substitution k=u−1 indexes the terms by nonnegative integers.
The reciprocal factors are geometric series and all coefficient
truncations below are exact in the indicated degree.
-/
namespace OPAC.Crank.FixedSeries
open OPAC.Durfee.PF
open OPAC.Tail.Wing (B bLow bZero evenStep excess excessSize excessMem excessND)

/-- Reciprocal of (1−q) times the product of (1−q^(2j)) for 2≤j≤k+1. -/
def reciprocal : Nat → Series
| 0 => inv 1 unit
| k+1 => inv (2*(k+2)) (reciprocal k)

theorem reciprocalLow (k : Nat) : low (reciprocal k) := by
  cases k <;> rw [reciprocal] <;> exact invLow _ _

/-- Splitting the residual ones according to parity replaces the
first geometric factor by (1+q)/(1−q²). -/
theorem parity (k : Nat) :
    reciprocal k = fun t => B (k+1) t + B (k+1) (t-1) := by
  have aux (i : Nat) : low (fun t => B i t+B i (t-1)) := by
    intro t h
    dsimp only
    rw [bLow _ _ h,bLow _ _ (by omega)];rfl
  induction k with
  | zero =>
    apply OPAC.Durfee.atomUnique 1 (by decide) _ _ (reciprocalLow _) (aux _)
    change delta 1 (reciprocal 0)=delta 1 _
    rw [reciprocal,cancel _ (by decide) unitLow,← bZero,←evenStep 0]
    funext n
    simp only [delta,Int.natCast_one]
    rw [show n-1-1=n-↑(2*(0+1):Nat) by omega];omega
  | succ k ih =>
    apply OPAC.Durfee.atomUnique (2*(k+2)) (by omega) _ _ (reciprocalLow _) (aux _)
    change delta (2*(k+2)) (reciprocal (k+1))=delta (2*(k+2)) _
    rw [reciprocal,cancel _ (by omega) (reciprocalLow k),ih,←evenStep (k+1)]
    funext n
    simp only [delta,show k+1+1=k+2 by omega]
    rw [show n-1-↑(2*(k+2):Nat)=n-↑(2*(k+2):Nat)-1 by omega];omega

/-- The exponent u(u+2) in the kth term, where u=k+1. -/
def weight (k : Nat) := (k+1)*(k+1+2)
theorem weightBound (k : Nat) : k<weight k := by
  rw [weight,Nat.mul_add];omega

def term (n k : Nat) := reciprocal k ((n:Int)-weight k)

theorem termZero {n k : Nat} (h : n≤k) : term n k=0 :=
  reciprocalLow k _ (by have := weightBound k;omega)

abbrev Triple := Nat × Shape × Nat

def record (k r : Nat) (x : Shape) : Triple :=
  (k+1,strip x,2*ones x+r)

def packet (n k r : Nat) :=
  (excess (k+1) ((n:Int)-weight k-r)).map (record k r)

theorem packetND (n k r : Nat) : (packet n k r).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (excessND _ _)
  intro a b ha hb ne e
  have u := (stripSpec ((excessMem _ _ _).mp ha).1).2
  have v := (stripSpec ((excessMem _ _ _).mp hb).1).2
  simp only [record,Prod.mk.injEq,true_and] at e
  rw [e.1,show ones a=ones b by omega,v] at u
  exact ne u.symm

theorem packetSpec (n k r : Nat) (hr : r≤1) (d : Triple) :
    d∈packet n k r ↔ d.1=k+1 ∧ Bare (k+1) d.2.1 ∧
      weight k+2*d.2.1.sum+d.2.2=n ∧ d.2.2%2=r := by
  rw [packet,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨v,t⟩ := (excessMem _ _ _).mp h
    obtain ⟨b,s⟩ := stripSpec v
    have z := (addSpec b (by omega) (ones x)).2.2.2
    rw [s] at z
    dsimp only [record]
    exact ⟨rfl,b,by omega,by omega⟩
  · rcases d with ⟨u,a,e⟩
    dsimp only
    rintro ⟨rfl,b,t,h⟩
    obtain ⟨v,s,w,z⟩ := addSpec b (by omega) (e/2)
    refine ⟨add a (e/2),(excessMem _ _ _).mpr ⟨v,by omega⟩,?_⟩
    rw [record,s,w,show 2*(e/2)+r=e by omega]

def slice (n k : Nat) := packet n k 0 ++ packet n k 1

theorem sliceND (n k : Nat) : (slice n k).Nodup := by
  refine List.nodup_append.mpr ⟨packetND _ _ _,packetND _ _ _,?_⟩
  rintro x h y g rfl
  have := (packetSpec n k 0 (by decide) x).mp h
  have := (packetSpec n k 1 (by decide) x).mp g
  omega

theorem sliceSpec (n k : Nat) (d : Triple) :
    d∈slice n k ↔ d.1=k+1 ∧ Bare (k+1) d.2.1 ∧ weight k+2*d.2.1.sum+d.2.2=n := by
  rw [slice,List.mem_append,packetSpec n k 0 (by decide),packetSpec n k 1 (by decide)]
  constructor
  · rintro (⟨u,b,t,_⟩|⟨u,b,t,_⟩) <;> exact ⟨u,b,t⟩
  · rintro ⟨u,b,t⟩
    by_cases r : d.2.2%2=0
    · exact .inl ⟨u,b,t,r⟩
    · exact .inr ⟨u,b,t,by omega⟩

theorem sliceSize (n k : Nat) : ((slice n k).length:Int)=term n k := by
  simp only [slice,List.length_append,Int.natCast_add,packet,List.length_map,excessSize,
    term,parity,Int.natCast_zero,Int.sub_zero,Int.natCast_one]

def triples (n : Nat) := (List.range n).flatMap (slice n)

theorem triplesND (n : Nat) : (triples n).Nodup := by
  apply Dissect.ndFlat _ _ List.nodup_range (sliceND n)
  intro i j x h g
  have := ((sliceSpec _ _ _).mp h).1
  have := ((sliceSpec _ _ _).mp g).1
  omega

theorem triplesSpec (n : Nat) (d : Triple) :
    d∈triples n ↔ 0<d.1 ∧ Bare d.1 d.2.1 ∧ d.1*(d.1+2)+2*d.2.1.sum+d.2.2=n := by
  rw [triples,List.mem_flatMap]
  constructor
  · rintro ⟨k,_,h⟩
    obtain ⟨u,b,t⟩ := (sliceSpec _ _ _).mp h
    rw [u]
    exact ⟨by omega,b,t⟩
  · rcases d with ⟨u,a,e⟩
    dsimp only
    rintro ⟨p,b,t⟩
    cases u with
    | zero => omega
    | succ k =>
      change weight k+2*a.sum+e=n at t
      exact ⟨k,List.mem_range.mpr (by have := weightBound k;omega),
        (sliceSpec _ _ _).mpr ⟨rfl,b,t⟩⟩

def enumeration (n : Nat) : Fibre.Enum (FixedData n) where
  all := (triples n).attachWith _ (fun d h => (triplesSpec n d).mp h)
  nodup := Fibre.ndAttach (triplesND n) _
  full x := (List.mem_attachWith _ x).mpr ((triplesSpec _ _).mpr x.property)

theorem summed (n : Nat) :
    ((enumeration n).all.length:Int)=Fibre.total (List.range n) (term n) := by
  simp only [enumeration,List.length_attachWith,triples]
  suffices ∀ l : List Nat, ((l.flatMap (slice n)).length:Int)=Fibre.total l (term n)
    from this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,Int.natCast_add,sliceSize,ih,Fibre.step]

/-- The coefficient of the full sum, including its two initial terms. -/
def lhs (n : Nat) := unit n + unit ((n:Int)-1) + Fibre.total (List.range n) (term n)

theorem sumTruncation (n b : Nat) (h : n≤b) :
    unit n + unit ((n:Int)-1) + Fibre.total (List.range b) (term n) = lhs n := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    change n≤m at h
    rw [List.range_succ]
    simp only [Fibre.total,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,termZero h,Int.add_zero]
    exact ih

theorem fixedPoints (n : Nat) (h : 2≤n) : lhs n=(ordinary h).s := by
  rw [lhs,unit,unit,ite_eq_right (by omega),ite_eq_right (by omega),
    Int.add_zero,Int.zero_add,←summed,Fibre.World.s,←Fibre.restrictSize]
  exact congrArg Int.ofNat (equalSize _ _ (fixedParameters h).symm)

theorem fixedSelf (n : Nat) : lhs n=Tail.s n := by
  by_cases h : 2≤n
  · rw [fixedPoints _ h,fixedCount]
  · have : n=0 ∨ n=1 := by omega
    rcases this with rfl|rfl <;> decide +kernel

/-- The finite product over 0≤j<b of 1+q^(2j+1). -/
def oddPartial : Nat → Series
| 0 => unit
| b+1 => fun t => oddPartial b t + oddPartial b (t-↑(2*b+1:Nat))

theorem oddLow (b : Nat) : low (oddPartial b) := by
  induction b with
  | zero => exact unitLow
  | succ b ih =>
    intro t h
    simp only [oddPartial]
    rw [ih _ h,ih _ (by omega)];rfl

theorem oddStable (b n : Nat) (h : n<2*b+1) : oddPartial (b+1) n=oddPartial b n := by
  simp only [oddPartial]
  rw [oddLow b (↑n-↑(2*b+1:Nat)) (by omega),Int.add_zero]

theorem oddHook (b n : Nat) : oddPartial b n=Tail.sAux b n := by
  induction b generalizing n with
  | zero => cases n <;> simp [oddPartial,unit,Tail.sAux] <;> omega
  | succ b ih =>
    cases n with
    | zero => rw [oddStable _ _ (by omega),ih,Tail.sAux,Tail.sAux]
    | succ n =>
      simp only [oddPartial]
      rw [ih,Tail.sAux]
      split
      · rw [show (↑(n+1:Nat):Int)-↑(2*b+1:Nat)=↑(n-2*b:Nat) by omega,ih]
        omega
      · rw [oddLow _ _ (by omega)]
        omega

/-- At degree n the infinite odd product has stabilized after (n+1)/2 factors. -/
def oddProduct (n : Nat) := oddPartial ((n+1)/2) n

theorem oddTruncation (n b : Nat) (h : (n+1)/2≤b) : oddPartial b n=oddProduct n := by
  induction h with
  | refl => rfl
  | @step m h ih => change (n+1)/2≤m at h; rw [oddStable _ _ (by omega),ih]

theorem productSelf (n : Nat) : oddProduct n=Tail.s n := by
  rw [oddProduct,oddHook,←Tail.sNumSpec n];rfl

/-- Equation (11.1), valid in every degree, including 0 and 1. -/
theorem identity (n : Nat) : lhs n=oddProduct n :=
  (fixedSelf n).trans (productSelf n).symm

/-- Every pair of sufficiently long truncations agrees in degree n. -/
theorem identityAt (n a b : Nat) (ha : n≤a) (hb : (n+1)/2≤b) :
    unit n + unit ((n:Int)-1) + Fibre.total (List.range a)
      (fun k => reciprocal k ((n:Int)-↑((k+1)*(k+1+2):Nat))) = oddPartial b n := by
  exact (sumTruncation n a ha).trans ((identity n).trans (oddTruncation n b hb).symm)

#print axioms sliceSize
#print axioms fixedPoints
#print axioms identityAt
#print axioms identity
end OPAC.Crank.FixedSeries
