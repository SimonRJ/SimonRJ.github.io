import MixedAugment

/-!
At a fixed power i the marked position on the auxiliary partition is
j=floor((i-rank x)/F.k). The ordinary/strict pair transformation in Bridge
retains this position. We keep the zero bead as a Boolean until splicing.
-/
namespace OPAC.Mixed.Series
open Beads (Strict)
open Intervals (allowed pairIndex)
open Bridge (U T)

def mark (F : Family) (i : Int) (x : Shape) := (i-rank x)/F.k

theorem markInterval {F : Family} (ok : OK F) (i m : Int) (x : Shape) :
    Intervals.reduced F.k m (rank x) i ↔ m ≤ mark F i x ∧ mark F i x ≤ -m := by
  have hk : F.k=1 ∨ F.k=2 ∨ F.k=3 := by unfold OK at ok;grind
  rcases hk with h|h|h <;> unfold mark Intervals.reduced <;> rw [h] <;> omega

inductive Bead where
 | p (x u a b : Shape) (z c : Bool)
 | h (l : Label)
deriving DecidableEq

def good (F : Family) (i n : Int) : Bead → Prop
| .p x u a b z c =>
  copies F c ∧ IsPart x ∧ Strict u ∧ Strict a ∧ Strict b ∧
  allowed (T a b z) (mark F i x) ∧
  2*base F*x.sum + 2*scale F*((u.sum:Int)+a.sum+b.sum)=n
| .h l => slice F i n (.h l)

def ink (F : Family) (i : Int) : Bead → Int
| .p _ u a b z _ => pairIndex (T a b z) + (u.length:Int)
| .h l => color F i (.h l)

def toExtra : Bead → Extra
| .p x u a b z c =>
  (.f (pairIndex (T a b z)) x c,u,Beads.read b (Bridge.addZero a z))
| .h l => (.h l,[],[])

def ofExtra (F : Family) (i : Int) : Extra → Bead
| (.f m x c,u,y) =>
  match Bridge.unpack (.f m (mark F i x) y) with
  | .bead a b z _ => .p x u a b z c
  | .lattice .. => .h (.mix 0 false)
| (.h l,_,_) => .h l

theorem convert {F : Family} {m : Int} {a b y : Shape}
    (w : (y.sum:Int)+tri m=(a.sum:Int)+b.sum) (x u : Shape) (n : Int) :
    (scale F*Lattice.T m+2*base F*x.sum=n-2*scale F*((u.sum:Int)+y.sum)) ↔
    (2*base F*x.sum+2*scale F*((u.sum:Int)+a.sum+b.sum)=n) := by
  rw [show Lattice.T m = 2*tri m from productEven m]
  have t : (a.sum:Int)+b.sum = (y.sum:Int)+tri m := w.symm
  rw [Int.add_assoc (u.sum:Int),t]
  grind

theorem extraBack {F : Family} (ok : OK F) (i n : Int) (e : Extra) (g : augmented F i n e) :
    good F i n (ofExtra F i e) ∧ toExtra (ofExtra F i e)=e := by
  rcases e with ⟨⟨m,x,c⟩|⟨l⟩,u,y⟩
  · obtain ⟨su,vy,_,cp,vx,mj,en⟩ := g
    have h : Bridge.legal (.f m (mark F i x) y) :=
      ⟨vy,(markInterval ok i m x).mp mj⟩
    obtain ⟨s,bk,w,_⟩ := Bridge.up _ h
    rw [ofExtra]
    cases eq : Bridge.unpack (.f m (mark F i x) y) with
    | lattice a b => simp [Bridge.unpack] at eq
    | bead a b z j =>
      rw [eq] at s bk w
      have ej : j = mark F i x := by simpa [Bridge.unpack] using (congrArg
        (fun r => match r with | Bridge.State.bead _ _ _ l => l | _ => 0) eq.symm)
      subst j
      obtain ⟨sa,sb,l⟩ := s
      simp only [Bridge.pack,Bridge.Raw.f.injEq] at bk
      refine ⟨⟨cp,vx,su,sa,sb,l,(convert (F:=F) (m:=m) (a:=a) (b:=b) (y:=y) w x u n).mp en⟩,?_⟩
      simp [toExtra,bk.1,bk.2.2]
  · simp [augmented,partitionTerm] at g
    obtain ⟨_,_,⟨rfl,rfl⟩,w⟩ := g
    simp at w
    exact ⟨w,rfl⟩

theorem extraGo {F : Family} (ok : OK F) (i n : Int) (x : Bead) (g : good F i n x) :
    augmented F i n (toExtra x) ∧ ofExtra F i (toExtra x)=x ∧
      tint F i (toExtra x)%2=ink F i x%2 := by
  cases x with
  | h l =>
    change slice F i n (.h l) at g
    simp [augmented,toExtra,ofExtra,tint,ink,IsPart,Valid,Strict,g]
  | p x u a b z c =>
    obtain ⟨cp,vx,su,sa,sb,l,en⟩ := g
    have q : Bridge.good (.bead a b z (mark F i x)) := ⟨sa,sb,l⟩
    obtain ⟨v,r⟩ := Bridge.down _ q
    have w := (Bridge.up _ v).2.2.1
    rw [r] at w
    let m := pairIndex (T a b z)
    let y := Beads.read b (Bridge.addZero a z)
    have p : Bridge.legal (.f m (mark F i x) y) := v
    obtain ⟨vy,mj⟩ := p
    have e := (convert (F:=F) (m:=m) (a:=a) (b:=b) (y:=y) w x u n).mpr en
    refine ⟨⟨su,vy,Or.inr trivial,cp,vx,(markInterval ok i m x).mpr mj,e⟩,?_,rfl⟩
    simp only [Bridge.pack] at r
    simp [toExtra,ofExtra,r]

def onBeads {F : Family} (ok : OK F) (i n : Int) : Match (good F i n) (ink F i) :=
  transport _ _ _ _ toExtra (ofExtra F i) (extraGo ok i n) (extraBack ok i n)
    (enlarge ok i n)

#print axioms onBeads
end OPAC.Mixed.Series
