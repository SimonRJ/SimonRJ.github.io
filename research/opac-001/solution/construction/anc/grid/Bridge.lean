import Franklin
import Intervals
namespace OPAC.Bridge
open Beads Franklin Intervals

def addZero (a : Shape) (z : Bool) :=
  a.map Nat.succ ++ if z then [1] else []

def strip : Shape → Shape × Bool
| [] => ([],false)
| x::xs => if x=1 then ([],true) else ((x-1)::(strip xs).1,(strip xs).2)

theorem packGood (a : Shape) (z : Bool) (s : Strict a) :
    Strict (addZero a z) ∧ width (addZero a z) = (if a=[] then z.toNat else width a+1) ∧
    strip (addZero a z) = (a,z) := by
  induction a with
  | nil => cases z <;> simp [addZero,width,strip,Strict]
  | cons a l ih =>
    obtain ⟨lt,v⟩ := s
    obtain ⟨t,w,g⟩ := ih v
    have r : addZero (a::l) z = (a+1)::addZero l z := rfl
    rw [r,Strict,strip,ite_eq_right (show a+1≠1 by omega),g,w]
    have u : z.toNat ≤ 1 := by cases z <;> decide
    exact ⟨⟨by split <;> omega,t⟩,by simp [width],rfl⟩

theorem unpackGood (a : Shape) (s : Strict a) :
    Strict (strip a).1 ∧ addZero (strip a).1 (strip a).2 = a := by
  induction a with
  | nil => exact ⟨trivial,rfl⟩
  | cons a l ih =>
    obtain ⟨lt,v⟩ := s
    obtain ⟨t,g⟩ := ih v
    rw [strip]
    split
    · rename_i e
      have := long v
      have el : l=[] := List.length_eq_zero_iff.mp (by omega)
      subst a; subst l; exact ⟨trivial,rfl⟩
    · have e := (packGood _ (strip l).2 t).2.1
      rw [g] at e
      refine ⟨⟨?_,t⟩,?_⟩
      · split at e
        · rename_i q; rw [q];simp [width];omega
        · omega
      · change (a-1+1)::addZero (strip l).1 (strip l).2 = _
        rw [g,show a-1+1=a by omega]

theorem addStats (a : Shape) (z : Bool) :
    (addZero a z).length = a.length+z.toNat ∧
    (addZero a z).sum = a.sum + (addZero a z).length := by
  induction a with
  | nil => cases z <;> simp [addZero]
  | cons a l ih =>
    change ((a+1)::addZero l z).length = _ ∧ ((a+1)::addZero l z).sum= _ + ((a+1)::addZero l z).length
    simp only [List.length_cons,List.sum_cons];omega

def U (a b : Shape) := (a.length:Int)-b.length
def T (a b : Shape) (z : Bool) := U a b + z.toNat
theorem tEq (a b : Shape) (z : Bool) : T a b z=U (addZero a z) b := by
  unfold T U; rw [(addStats a z).1];omega
theorem triEq (m j : Int) : tri (charge m j)=tri m := by
  unfold charge tri
  split
  · rfl
  · rw [show (1-m)*(1-m-1)=m*(m-1) by grind]

inductive Raw where
| f (m j : Int) (x : Shape)
| d (a b : Int)
inductive State where
| bead (a b : Shape) (z : Bool) (j : Int)
| lattice (a b : Int)

def legal : Raw → Prop
| .f m j x => IsPart x ∧ m ≤ j ∧ j ≤ -m
| .d _ _ => True

def good : State → Prop
| .bead a b z j => Strict a ∧ Strict b ∧ allowed (T a b z) j
| .lattice _ _ => True

def energy : Raw → Int
| .f m _ x => x.sum+tri m
| .d a b => pentWeight a + pentWeight b

def wt : State → Int
| .bead a b _ _ => (a.sum:Int)+b.sum
| .lattice a b => pentWeight a + pentWeight b

def color : Raw → Int
| .f m _ _ => m
| .d a b => a+b+1

def col : State → Int
| .bead a b z _ => pairIndex (T a b z)
| .lattice a b => a+b+1

def unpack : Raw → State
| .f m j x =>
  let p := encode (charge m j) x
  .bead (strip p.1).1 p.2 (strip p.1).2 j
| .d a b => .lattice a b

def pack : State → Raw
| .bead a b z j =>
  .f (pairIndex (T a b z)) j (read b (addZero a z))
| .lattice a b => .d a b

theorem up (r : Raw) (h : legal r) :
    good (unpack r) ∧ pack (unpack r)=r ∧ energy r=wt (unpack r) ∧ color r=col (unpack r) := by
  cases r with
  | d => exact ⟨trivial,rfl,rfl,rfl⟩
  | f m j x =>
    obtain ⟨vx,mj⟩ := h
    let a := (encode (charge m j) x).1
    let b := (encode (charge m j) x).2
    have g : Coded (charge m j) x a b := forward _ _ vx
    obtain ⟨s,back⟩ := unpackGood a g.s
    have et : T (strip a).1 b (strip a).2=charge m j := by
      rw [tEq,back]; exact g.charge
    obtain ⟨v,p⟩ := toCharge m j mj
    have ew := (addStats (strip a).1 (strip a).2).2
    rw [back] at ew
    have w := g.weight
    rw [triEq] at w
    change good (.bead (strip a).1 b (strip a).2 j) ∧ _
    simp only [unpack,good,pack,energy,wt,col,color]
    simp only [← show a=(encode (charge m j) x).1 from rfl,← show b=(encode (charge m j) x).2 from rfl]
    rw [et,p,back,g.back]
    exact ⟨⟨s,g.h,v⟩,rfl,by omega,rfl⟩

theorem down (s : State) (h : good s) : legal (pack s) ∧ unpack (pack s)=s := by
  cases s with
  | lattice => exact ⟨trivial,rfl⟩
  | bead a b z j =>
    obtain ⟨u,v,c⟩ := h
    obtain ⟨mj,t⟩ := fromCharge _ _ c
    obtain ⟨q,_,r⟩ := packGood _ z u
    obtain ⟨i,e⟩ := backward _ _ q v
    refine ⟨⟨i,mj⟩,?_⟩
    simp only [unpack,pack,t]
    simp only [tEq,U,e,r]

def pin (a b : Shape) := State.bead a b (decide (0≤U a b)) (U a b)
def move : State → State
| .lattice i j => pin (pent i) (pent j)
| .bead a b z j =>
  if j ≠ U a b then .bead a b (!z) j
  else if flip a ≠ a then pin (flip a) b
  else if flip b ≠ b then pin a (flip b)
  else .lattice (index a) (index b)

theorem pinSpec {a b : Shape} (sa : Strict a) (sb : Strict b) :
    good (pin a b) ∧ col (pin a b)%2=U a b%2 ∧
    move (pin a b) = (if flip a ≠ a then pin (flip a) b
      else if flip b ≠ b then pin a (flip b) else .lattice (index a) (index b)) := by
  refine ⟨⟨sa,sb,?_⟩,?_,by simp [pin,move]⟩
  · simp only [T,allowed];by_cases q : 0≤U a b
    · simp [q];omega
    · simp [q];omega
  · simp only [pin,col,T,pairIndex]
    by_cases q : 0≤U a b <;> simp [q] <;> omega

theorem latticeSpec (i j : Int) :
    good (pin (pent i) (pent j)) ∧ move (pin (pent i) (pent j)) = .lattice i j ∧
    wt (pin (pent i) (pent j)) = pentWeight i + pentWeight j ∧
    col (pin (pent i) (pent j))%2=(i+j)%2 := by
  obtain ⟨a,f,u,w,p⟩ := pentSpec i
  obtain ⟨b,g,v,z,q⟩ := pentSpec j
  obtain ⟨h,c,m⟩ := pinSpec a b
  refine ⟨h,by simp [m,f,g,u,v],?_,?_⟩
  · change ((pent i).sum:Int)+(pent j).sum=_
    rw [w,z]
  · rw [c];unfold U;omega

def OK (s : State) := good (move s) ∧ move (move s)=s ∧ wt (move s)=wt s ∧
    col (move s)%2≠col s%2

theorem pinned {a b : Shape} (sa : Strict a) (sb : Strict b) : OK (pin a b) := by
  obtain ⟨_,c,m⟩ := pinSpec sa sb
  obtain ⟨u,f,g,s⟩ := involution sa
  obtain ⟨v,r,t,q⟩ := involution sb
  unfold OK
  rw [m,c]
  by_cases fa : flip a ≠ a
  · obtain ⟨h,c',m'⟩ := pinSpec u sb
    rw [ite_eq_left fa,c',m',ite_eq_left (show flip (flip a)≠flip a by rw [f];exact Ne.symm fa),f]
    rw [ite_eq_right fa] at s
    exact ⟨h,rfl,by simp [wt,pin,g],by unfold U;omega⟩
  rw [ite_eq_right fa]
  rw [ite_eq_left (Classical.byContradiction fa)] at s
  by_cases fb : flip b ≠ b
  · obtain ⟨h,c',m'⟩ := pinSpec sa v
    rw [ite_eq_left fb,c',m',ite_eq_right fa,ite_eq_left (show flip (flip b)≠flip b by rw [r];exact Ne.symm fb),r]
    rw [ite_eq_right fb] at q
    exact ⟨h,rfl,by simp [wt,pin,t],by unfold U;omega⟩
  rw [ite_eq_right fb]
  rw [ite_eq_left (Classical.byContradiction fb)] at q
  have y := latticeSpec (index a) (index b)
  rw [s,q,c] at y
  exact ⟨trivial,by rw [move,s,q],y.2.2.1.symm,by simp only [col];omega⟩

theorem moveSpec (s : State) (g : good s) : OK s := by
  cases s with
  | lattice i j =>
    obtain ⟨h,r,t,c⟩ := latticeSpec i j
    exact ⟨h,r,t,by rw [move,c,col];omega⟩
  | bead a b z j =>
    obtain ⟨sa,sb,u⟩ := g
    by_cases q : j=U a b
    · subst j
      have e : z=decide (0≤U a b) := by
        unfold T allowed at u
        cases z <;> simp at u ⊢ <;> omega
      rw [e];exact pinned sa sb
    obtain ⟨w,_,_,v,_⟩ := zeroToggle (U a b) j
    specialize w q
    unfold OK
    rw [move,ite_eq_left q,move,ite_eq_left q,Bool.not_not]
    cases z
    · change allowed (U a b + 0) j at u
      rw [Int.add_zero] at u
      refine ⟨⟨sa,sb,w.mp u⟩,rfl,rfl,?_⟩
      simpa [col,T] using (v u (w.mp u))
    · change allowed (U a b + 1) j at u
      refine ⟨⟨sa,sb,?_⟩,rfl,rfl,?_⟩
      · simpa [T] using w.mpr u
      · simpa [col,T] using Ne.symm (v (w.mpr u) u)

def mate (x : Raw) := pack (move (unpack x))

theorem signedBridge (x : Raw) (v : legal x) :
    legal (mate x) ∧ mate (mate x)=x ∧ energy (mate x)=energy x ∧
      color (mate x)%2≠color x%2 := by
  obtain ⟨g,b,w,c⟩ := up x v
  obtain ⟨h,r,t,q⟩ := moveSpec _ g
  obtain ⟨m,l⟩ := down _ h
  obtain ⟨_,_,ww,cc⟩ := up _ m
  rw [l] at ww cc
  unfold mate
  exact ⟨m,by rw [l,r,b],ww.trans (t.trans w.symm),by rw [cc,c];exact q⟩

#print axioms signedBridge
end OPAC.Bridge
