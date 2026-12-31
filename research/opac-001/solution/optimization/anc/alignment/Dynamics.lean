import RotationExec
import Progressions
namespace OPAC.Engine
open OPAC.PartitionDP OPAC.Port
variable {n : Nat}
theorem normLegal (r : Bool) (n : Nat) (a : Place) (u : legal r n a) : norm a=a := by
  obtain ⟨k,s,i⟩ := a
  have q : s=true → active k := u.2.1
  cases s <;> simp [norm,orientKey,active] at * <;> grind

theorem flipAddress (r : Bool) (v : 2≤n) (x : Part n) :
    address r n ((world r v).rev x).val=reflectP (address r n x.val) := by
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  have d := pathRev r v x;rw [e] at d
  unfold path at d e
  have u := oneSide p
  have k := laterScan p
  have q := laterScan (RankPath.swap p)
  rw [twiceSwap] at q
  have t := fixedScan p
  let w := if r then (a:Int)-b else (b:Int)-a
  have j : (if r then (b:Int)-a else (a:Int)-b)= -w := by cases r <;> simp [w] <;> omega
  have f : RankPath.swap ((a,b)::p)=(b,a)::RankPath.swap p := rfl
  have g : RankPath.swap ((b,a)::RankPath.swap p)=(a,b)::p := twiceSwap ((a,b)::p)
  simp only [address,readInput,d,e,f,orientPath,j,reflectP,orientKey,g,Int.natAbs_neg,twiceSwap]
  change _ = _
  generalize hw : (if r then (a:Int)-b else (b:Int)-a)=w1 at *
  have ew : w=w1 := hw
  rw [ew];clear ew
  rcases (show w1<0 ∨ w1=0 ∨ 0<w1 by omega) with h|h|h
  · simp [h,show w1≠0 by omega,show ¬0<w1 by omega]
  · subst w1
    rcases u with ⟨s,l,i⟩|⟨s,l,i⟩|⟨s,l,i⟩ <;> simp [k,q,←t,s,l,i,eq_comm (a:=p) (b:=RankPath.swap p)] <;> grind
  · simp [h,show w1≠0 by omega,show ¬w1<0 by omega]

def board (r : Bool) (n h : Nat) := (deck (preload r n).1 n h).1

theorem outputAddress (r : Bool) (v : 2≤n) (a : Place) (k : legalKey a.key) (x : Part n)
    (e : output r n a=some x.val) : address r n x.val=norm a := by
  have g := (writeBound r n v a).2.2.mp (by change output r n a≠none;rw [e];simp)
  obtain ⟨b,_,_,_⟩ := roundTrip r n _ _ _ g
  have m := List.mem_of_getElem? b
  let p := (fromIndex r n a.key.w a.key.mode (build r n n).1 a.idx).1
  have u : legal r n (norm a) := by
    refine ⟨k,?_,g⟩
    simp [norm,orientKey,active];grind
  obtain ⟨y,f,d⟩ := addressOutput r n v _ u
  have z : output r n a=output r n (norm a) := by
    by_cases l : a.key.w=0 ∧ a.key.paired=false
    · obtain ⟨y',s,j,t⟩ := validFibre a.key m
      have o : accepts r ⟨0,false⟩ (⟨y',s,j⟩ : Part n) := by
        unfold accepts path;dsimp only;rw [t]
        have b' : a.key=⟨0,false⟩ := by obtain ⟨⟨i,u⟩,_,_⟩ := a;simp at l ⊢;exact l
        exact (show p∈fibre r n a.key.w a.key.mode from m) |> fun z => by rw [b'] at z;exact z
      have i := pathRev r v (⟨y',s,j⟩ : Part n)
      rw [(fixedIff r v _).mpr o] at i
      unfold path at i;dsimp only at i;rw [t] at i
      rw [l.1] at i
      simp [output,norm,orientKey,l,writeOutput,←i]
    · simp [norm,orientKey,l]
  rw [z,f] at e
  rw [←Option.some.inj e];exact d

structure Setting (r : Bool) (n h : Nat) : Prop where
  big : 2≤n
  pos : 0<h
  bal : balanced r n h (board r n h)

namespace Setting
variable {r : Bool} {h : Nat} (s : Setting r n h)
include s
theorem existsStep (f : Bool) (x : Part n) :
    ∃ y : Part n, (execute r f h x.val).1=some y.val ∧ (execute r f h x.val).2≤total n := by
  have u := x.property.2
  have a := complete r f h s.pos x.val x.property.1 (by rw [u];exact s.big)
    (by rw [u];exact s.bal)
  rw [u] at a
  obtain ⟨y,e,v,g,t⟩ := a
  exact ⟨⟨y,v,g⟩,e,t⟩
noncomputable def act (f : Bool) (x : Part n) : Part n := (s.existsStep f x).choose
theorem actual (f : Bool) (x : Part n) :
    (execute r f h x.val).1=some (s.act f x).val ∧ (execute r f h x.val).2≤total n :=
  (s.existsStep f x).choose_spec

theorem covered (x : Part n) :
    ∃ b∈board r n h, ∃ a, a<b.count ∧ ∃ w, includes h b w ∧ position h (board r n h) b w a=address r n x.val := by
  have g := legalAddress r n s.big x
  exact present h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 _ g.1 (normLegal _ _ _ g)
    (by rw [s.bal.2 _ g.1];exact g.2.2)

theorem actAddr (f : Bool) (x : Part n) :
    address r n (s.act f x).val=advanceP h (board r n h) f (address r n x.val) := by
  have g := legalAddress r n s.big x
  obtain ⟨z,e,j,_⟩ := safeMove h s.pos _ s.bal.1 f (address r n x.val)
    (by rw [s.bal.2 _ g.1];exact g.2.2)
  have q := (s.actual f x).1
  unfold execute at q
  rw [x.property.2] at q
  change (finish r n (build r n n).1 (move h (board r n h) f (address r n x.val)).1).1=_ at q
  rw [e] at q
  rw [advanceP,e]
  exact outputAddress r s.big z j _ q

theorem extAddr (x y : Part n) (e : address r n x.val=address r n y.val) : x=y := by
  have a := roundAddress r n s.big x
  rw [e,roundAddress r n s.big y] at a
  exact Subtype.ext (Option.some.inj a.symm)
end Setting
#print axioms Setting.actAddr
end OPAC.Engine
