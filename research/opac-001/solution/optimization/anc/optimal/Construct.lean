import Charge
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
def Dsum (B : Int → Int) (s : Int) (N : Nat) := Fibre.total (span N) (defect B s)
def optimum (p e : Int) := if e=0 then p-1 else p+1
def price (A : World X) (n : Nat) (e : Int) :=
  2*(modulus n-1)*((A.all.length:Int)/modulus n+e)

theorem censuses {B : Int → Int} {N : Nat} (big : 1≤n)
    (fin : limit B N) (eq : A.n=expand n 1 B) (good : Test B A.s) :
    ∃ s t : Nat, Census (rest B A.s) (N+1) s ∧ Census (defect B A.s) N t ∧ A.s=(s:Int)+t := by
  let c := rest B A.s
  let d := defect B A.s
  have sy := centerSymm A n 1 (by decide) ⟨N,fin⟩ eq
  have ds (j : Int) : d (-j)=d j := by simp [d,defect,sy]
  have cs (j : Int) : c (-j)=c j := by
    change B (-j)+d (-j)-d (-j-1)-d (-j+1)=B j+d j-d (j-1)-d (j+1)
    rw [sy,ds,show -j-1= -(j+1) by omega,show -j+1= -(j-1) by omega,ds,ds]
    omega
  have dl : limit d N := by
    intro i g
    simp [d,defect,fin i g,show i≠0 by omega]
  have cl : limit c (N+1) := by
    intro i g
    change B i+d i-d (i-1)-d (i+1)=0
    rw [fin i (by omega),dl i (by omega),dl _ (by omega),dl _ (by omega)]
    decide
  have cp : ∀ i,0≤c i := good.1
  have dp (i : Int) : 0≤d i := by unfold d defect;omega
  have combo : B=combine c d := by funext i;unfold combine c rest d;omega
  have cc : Census c (N+1) (c 0).toNat := ⟨cl,cp,cs,by have := cp 0;omega,rfl⟩
  have dd : Census d N (d 0).toNat := ⟨dl,dp,ds,by have := dp 0;omega,rfl⟩
  have a : A.n=(deck big (family cc) (family dd)).n := by
    funext m
    rw [eq,combo,expanded,deckHist,(familyData cc).1,(familyData dd).1]
  have par := centralParity a
  rw [deckFixed,(familyData cc).2.1,(familyData dd).2.1] at par
  have x := cp 0
  have y := dp 0
  have cap : A.s≤c 0+d 0 := good.2
  have pos : 0≤A.s := numPos _ _
  have alt : d 0=0 ∨ c 0=0 ∨ c 0+d 0≤A.s+1 := by
    have w : c 0=B 0+d 0-d (-1)-d 1 := rfl
    have := dp (-1)
    have := dp 1
    have val : d 0=max 0 (max (-B 0) ((A.s-B 0+1)/2)) := by simp [d,defect]
    omega
  change ∃ s t : Nat, Census c (N+1) s ∧ Census d N t ∧ A.s=(s:Int)+t
  rcases alt with e|e|e
  · exact ⟨A.s.toNat,0,⟨cl,cp,cs,by omega,by omega⟩,⟨dl,dp,ds,by omega,by omega⟩,by omega⟩
  · exact ⟨0,A.s.toNat,⟨cl,cp,cs,by omega,by omega⟩,⟨dl,dp,ds,by omega,by omega⟩,by omega⟩
  · exact ⟨_,_,cc,dd,by omega⟩

theorem spreadJumps {b : Int} (l : Laws A n F) (s : Spread A F b) : Jumps A F b := by
  intro x
  have u : A.wt (F.f x)-A.wt x≤b := s x 1
  have v := s (F.f x) (2*n)
  change A.wt (Fibre.run F.f (Fibre.run F.f x 1) (2*n))-A.wt (F.f x)≤b at v
  rw [←runAdd,show 1+2*n=period n by unfold period;omega,l.cycle] at v
  omega

theorem construct {B : Int → Int} {N : Nat} (big : 1≤n)
    (fin : limit B N) (eq : A.n=expand n 1 B) (good : Test B A.s) :
    ∃ F, Laws A n F ∧ Spread A F (optimum (modulus n) (Dsum B A.s N)) ∧
      Cost A F=price A n (Dsum B A.s N) := by
  obtain ⟨s,t,c,d,g⟩ := censuses big fin eq good
  have combo : B=combine (rest B A.s) (defect B A.s) := by
    funext i;unfold combine rest;omega
  have a : A.n=(deck big (family c) (family d)).n := by
    funext m
    rw [eq,deckHist,(familyData c).1,(familyData d).1,←expanded,←combo]
  have b : A.s=(deck big (family c) (family d)).s := by
    rw [deckFixed,(familyData c).2.1,(familyData d).2.1,g]
  let u := World.classify _ _ a b
  refine ⟨turn u.toBij,allocateLaws big u,?_,?_⟩
  · unfold optimum
    split
    · rename_i z
      have empty : (family d).all=[] := by
        have r := (familyData d).2.2
        unfold Dsum at z
        exact List.length_eq_zero_iff.mp (by omega)
      intro x i
      have w := (turnIndex u.toBij x i).1
      rw [←u.weight,←u.weight x]
      simp only [deck,w]
      have noB : isBent (u.f x).1=false := by
        cases e : (u.f x).1 with
        | inl y => rfl
        | inr y => have := (family d).full y;simp [empty] at this
      rw [noB]
      have := (u.f x).2.property
      have := (u.f (Fibre.run (turn u.toBij).f x i)).2.property
      simp only [offset,Bool.false_and,Bool.false_eq_true,↓reduceIte,modulus,period]
      omega
    · exact (allocateSpread big u).1
  · rw [allocateCost big u,(familyData d).2.2];rfl
