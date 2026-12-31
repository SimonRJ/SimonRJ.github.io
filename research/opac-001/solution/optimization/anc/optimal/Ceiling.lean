import FixedThreshold
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
theorem newCensus {B : Int → Int} {N : Nat} (big : 1≤n)
    (fin : limit B N) (eq : A.n=expand n 1 B) (r : Int) (pr : 0≤r) (parityR : B 0%2=r%2) (good : Test B r) :
    ∃ s t : Nat, Census (rest B r) (N+1) s ∧ Census (defect B r) N t ∧ r=(s:Int)+t := by
  let c := rest B r
  let d := defect B r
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
  have cap : r≤c 0+d 0 := good.2
  have par0 := parity ⟨N,fin⟩ eq
  have alt : d 0=0 ∨ c 0=0 ∨ c 0+d 0≤r+1 := by
    have w : c 0=B 0+d 0-d (-1)-d 1 := rfl
    have := dp (-1)
    have := dp 1
    have val : d 0=max 0 (max (-B 0) ((r-B 0+1)/2)) := by simp [d,defect]
    omega
  change ∃ s t : Nat, Census c (N+1) s ∧ Census d N t ∧ r=(s:Int)+t
  rcases alt with e|e|e
  · exact ⟨r.toNat,0,⟨cl,cp,cs,by omega,by omega⟩,⟨dl,dp,ds,by omega,by omega⟩,by omega⟩
  · exact ⟨0,r.toNat,⟨cl,cp,cs,by omega,by omega⟩,⟨dl,dp,ds,by omega,by omega⟩,by omega⟩
  · exact ⟨_,_,cc,dd,by omega⟩

theorem reset {Y : Type} (A : World X) (D : World Y) (h : A.n=D.n) :
    ∃ C : World X, C.toEnum=A.toEnum ∧ C.wt=A.wt ∧ C.s=D.s := by
  let u := Fibre.fit A.toEnum D.toEnum A.wt D.wt (fun i => congrFun h i)
  have w (x : X) : D.wt (u.f x)=A.wt x := matchWeight A.toEnum D.toEnum A.wt D.wt (fun i => congrFun h i) x
  let C : World X := { A with
    rev := fun x => u.g (D.rev (u.f x))
    inv := by intro x;rw [u.right,D.inv,u.left]
    flip := by intro x;rw [←w,u.right,D.flip,w] }
  refine ⟨C,rfl,rfl,?_⟩
  unfold World.s num
  rw [changeVar A.toEnum D.toEnum u]
  apply byTerms A.all
  intro x _
  have e : C.rev x=x ↔ D.rev (u.f x)=u.f x := by
    change u.g _=x ↔ _
    constructor
    · intro a;have b := congrArg u.f a;rw [u.right] at b;exact b
    · intro a;rw [a,u.left]
  simp only [e]

theorem ceilingCount {B : Int → Int} (sy : ∀ j,B (-j)=B j) :
    capacity B=rest B 0 0+defect B 0 0+2*rest B 0 1 := by
  simp [capacity,rest,defect,show (0:Int)-1= -1 by decide,sy 1]
  omega

theorem spectrum {B : Int → Int} {N : Nat} (big : 1≤n) (x : X)
    (fin : limit B N) (eq : A.n=expand n 1 B) (ok : Test B 0)
    (r : Int) (pos : 0≤r) (pr : B 0%2=r%2) (le : r≤capacity B) :
    ∃ C : World X, C.toEnum=A.toEnum ∧ C.wt=A.wt ∧ C.s=r ∧
      Optimal C n (Dsum B r N) := by
  have good := (threshold (centerSymm A n 1 (by decide) ⟨N,fin⟩ eq) pos).mpr ⟨ok,le⟩
  obtain ⟨s,t,c,d,g⟩ := newCensus big fin eq r pos pr good
  have combo : B=combine (rest B r) (defect B r) := by
    funext i;unfold combine rest;omega
  have a : A.n=(deck big (family c) (family d)).n := by
    funext m
    rw [eq,deckHist,(familyData c).1,(familyData d).1,←expanded,←combo]
  obtain ⟨C,k,w,v⟩ := reset A _ a
  rw [deckFixed,(familyData c).2.1,(familyData d).2.1,←g] at v
  have e : C.n=expand n 1 B := by rw [←eq];unfold World.n;rw [k,w]
  refine ⟨C,k,w,v,?_⟩
  rw [←v] at good ⊢
  exact (universal big x fin e).2.2 good

theorem ceilingAttained {B : Int → Int} {N : Nat} (big : 1≤n) (x : X)
    (fin : limit B N) (eq : A.n=expand n 1 B) (ok : Test B 0) :
    ∃ C : World X, C.toEnum=A.toEnum ∧ C.wt=A.wt ∧ C.s=capacity B ∧
      Optimal C n (Dsum B (capacity B) N) := by
  apply spectrum big x fin eq ok _ _ _ (Int.le_refl _)
  · rw [ceilingCount (centerSymm A n 1 (by decide) ⟨N,fin⟩ eq)]
    have := ok.2;have := ok.1 1;omega
  · unfold capacity;omega
#print axioms ceilingAttained
