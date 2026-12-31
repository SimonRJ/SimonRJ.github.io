import RankPath
import CrankPath
namespace OPAC
open PartitionDP

-- Charge one unit per list entry visited or emitted on each pass,
-- plus a fixed charge per recursive call. Arithmetical operations on
-- a single part have unit cost in this model.
namespace RankPath
def readCost : Nat → Shape → Nat
| 0,_ => 1
| _+1,[] => 1
| d+1,_::l => 2*l.length+4+readCost d (cut l)

def emitCost : Word → Nat
| [] => 1
| (_,b)::p => 3*b+4+emitCost p

theorem pairBound (d n : Nat) (x : Shape) (v : IsPart x) (h : x.length≤n) :
    readCost d x ≤ 1+d*(2*n+4) ∧ emitCost (encode d x) ≤ 1+d*(3*n+4) := by
  induction d generalizing x with
  | zero => simp [readCost,encode,emitCost]
  | succ d ih =>
    cases x with
    | nil => simp [readCost,encode,emitCost]
    | cons w l =>
      obtain ⟨a,b,_⟩ := cutSpec (b:=w) (xs:=l) v.2.2
      rw [List.length_cons] at h
      have e := ih _ (cap a).1 (by omega)
      rw [readCost,encode,emitCost,Nat.succ_mul d,Nat.succ_mul d];omega

theorem lengthBound (x : Shape) (v : IsPart x) : x.length ≤ x.sum := by
  induction x with
  | nil => simp
  | cons w l ih =>
    have u := ih (cap (b:=w) (xs:=l) v.2.2).1
    have := v.1
    rw [List.sum_cons,List.length_cons];omega
theorem rankRoundTrip (x : Shape) (n : Nat) (h : IsPart x) (s : x.sum=n) :
    decode (encode n x)=x ∧ area (encode n x)=n ∧
    readCost n x + emitCost (encode n x) ≤ 2+n*(5*n+8) := by
  have a := lengthBound x h
  rw [s] at a
  obtain ⟨_,b,c⟩ := encodeSpec n (width x) n x h a a
  have d := pairBound n n x h a
  refine ⟨b,c.trans s,?_⟩
  rw [show 5*n+8=2*n+4+(3*n+4) by omega,Nat.mul_add n (2*n+4)]
  omega
end RankPath

namespace CrankPath
open Crank
def readCost : Nat → Shape → Nat
| 0,_ => 1
| k+1,x => 2*x.length+3+readCost k (rest (k+2) x)
def emitCost : Nat → List Nat → Nat
| k+1,i::l => 2*i+3+emitCost k l
| _,_ => 1
theorem pairBound (k n : Nat) (x : Shape) (v : Bare (k+1) x) (h : x.length≤n) :
    readCost k x + emitCost k (digits k x) ≤ 2+k*(4*n+6) := by
  induction k generalizing x with
  | zero => simp [readCost,emitCost]
  | succ k ih =>
    obtain ⟨a,e⟩ := splitAtTop v
    have u := congrArg List.length e
    rw [List.length_append,List.length_replicate] at u
    have t := ih _ a (by omega)
    rw [readCost,digits,emitCost,Nat.succ_mul k]
    omega

theorem digitRoundTrip (k n : Nat) (x : Shape) (v : Bare (k+1) x) (s : x.sum≤n) (u : k≤n) :
    unpack k (digits k x)=x ∧ readCost k x + emitCost k (digits k x) ≤ 2+n*(4*n+6) := by
  have t := pairBound k n x v (Nat.le_trans (RankPath.lengthBound _ (cap v.1).1) s)
  exact ⟨(inverse k x v).2,Nat.le_trans t (Nat.add_le_add_left (Nat.mul_le_mul_right _ u) _)⟩
end CrankPath
#print axioms RankPath.rankRoundTrip
#print axioms CrankPath.digitRoundTrip
end OPAC
