import RowLabels
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z Y' Z' : Type} {A : World X} {F : Bij X X} {h : Nat}
variable {B : World Y} {D : World Z} {B' : World Y'} {D' : World Z'}

def productAt (q : Int → Int) : Nat → Nat
| 0 => 1
| n+1 => fac (q ((n:Int)+1)).toNat * productAt q n
def factorAt (q : Int → Int) (f : Int) (n : Nat) :=
  let t := ((q 0-f)/2).toNat
  2^t * fac t * fac f.toNat * productAt q n
theorem factorEq (A : World X) (n : Nat) : reflected A n=factorAt A.n A.s n := by
  have e : posFact A n=productAt A.n n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [posFact,productAt,ih];rfl
  unfold reflected;rw [e];rfl
abbrev Winners (A : World X) (h : Nat) (t : Int) :=
  {F : Bij X X // Laws A h F ∧ Spread A F (modulus h+1) ∧ Cost A F=price A h t}
def countValue (A : World X) (Q : Int → Int) (N M : Nat) :=
  let c := rest Q A.s
  let d := defect Q A.s
  let f := min A.s (c 0)
  factorAt A.n A.s M / (factorAt c f (N+1)*factorAt d (A.s-f) N)
def winner {big : 1≤h} (u : A.Iso (deck big B D)) : Winners A h (D.all.length:Int) :=
  ⟨turn u.toBij,allocateLaws big u,(allocateSpread big u).1,allocateCost big u⟩

theorem allWinners {Q : Int → Int} {N : Nat} (big : 1≤h) (fin : limit Q N)
    (eq : A.n=expand h 1 Q) (u : A.Iso (deck big B D)) (size : (D.all.length:Int)=Dsum Q A.s N)
    (v : Winners A h (D.all.length:Int)) :
    ∃ d : A.Iso (deck big B D), winner d=v := by
  obtain ⟨_,_,U,V,g,t⟩ := restore big v.property.1 v.property.2.1
  obtain ⟨b,d,f,r⟩ := inventoryB big u fin eq (by rw [allocateCost big u,←size];rfl)
  obtain ⟨w,z,y,k⟩ := inventoryB big g fin eq (by rw [t,v.property.2.2,size])
  have a : U.n=B.n := w.trans b.symm
  have i : U.s=B.s := by rw [y,a,f]
  let m := World.classify U B a i
  let n := World.classify V D (z.trans d.symm) (by rw [k,i,r])
  exact ⟨g.chain (rowLift big m n),Subtype.ext ((liftTurn big g m n).trans t)⟩

theorem winnerSize {Q : Int → Int} {N M : Nat} (big : 1≤h) (fin : limit Q N)
    (eq : A.n=expand h 1 Q) (u : A.Iso (deck big B D)) (size : (D.all.length:Int)=Dsum Q A.s N)
    (lim : limit A.n M) :
    Sized (Winners A h (Dsum Q A.s N)) (countValue A Q N M) := by
  obtain ⟨b,d,f,r⟩ := inventoryB big u fin eq (by rw [allocateCost big u,←size];rfl)
  have dl : limit D.n N := by
    intro i g;rw [d];simp [defect,fin _ g,show i≠0 by omega]
  have bl : limit B.n (N+1) := by
    intro i g;rw [b];unfold rest
    rw [←d,fin _ (by omega),dl _ (by omega),dl _ (by omega),dl _ (by omega)];decide
  have labels := (countIso (World.classify B B rfl rfl) bl).prod
    (countIso (World.classify D D rfl rfl) dl)
  have positive := labels.pos (World.classify B B rfl rfl,World.classify D D rfl rfl)
  have e : countValue A Q N M=reflected A M/(reflected B (N+1)*reflected D N) := by
    rw [factorEq,factorEq,factorEq,r,f,b,d];rfl
  rw [e,←size]
  refine quotientSize (f:=fun d : A.Iso (deck big B D) => winner d) (countIso u lim) positive ?_
  intro v
  obtain ⟨d,rfl⟩ := allWinners big fin eq u size v
  let g : B.Iso B × D.Iso D → {e : A.Iso (deck big B D) // winner e=winner d} :=
    fun z => ⟨d.chain (rowLift big z.1 z.2),Subtype.ext (liftTurn big d z.1 z.2)⟩
  refine labels.byBij (fromUnique g (fun x y a => liftInject d x y (congrArg Subtype.val a)) ?_)
  intro z
  have s : turn d.toBij=turn z.val.toBij := congrArg Subtype.val z.property.symm
  exact ⟨(inlIso d z.val s,inrIso d z.val s),Subtype.ext (labelling d z.val s)⟩

theorem optimalEnumeration {Q : Int → Int} {N M : Nat} (big : 1≤h) (fin : limit Q N)
    (eq : A.n=expand h 1 Q) (ok : Test Q A.s) (lim : limit A.n M) :
    Sized (Winners A h (Dsum Q A.s N)) (countValue A Q N M) := by
  obtain ⟨s,t,c,d,g⟩ := censuses big fin eq ok
  have combo : Q=combine (rest Q A.s) (defect Q A.s) := by
    funext i;unfold combine rest;omega
  have a : A.n=(deck big (family c) (family d)).n := by
    funext m
    rw [eq,deckHist,(familyData c).1,(familyData d).1,←expanded,←combo]
  have b : A.s=(deck big (family c) (family d)).s := by
    rw [deckFixed,(familyData c).2.1,(familyData d).2.1,g]
  exact winnerSize big fin eq (World.classify _ _ a b) (familyData d).2.2 lim
#print axioms optimalEnumeration
