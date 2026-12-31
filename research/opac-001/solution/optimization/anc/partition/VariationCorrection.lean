import VariationAllocation

/-! Restoring the two ordinary extremes, central parity, and supply
of E slots at opposite midpoints with an optional central E. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {n h : Nat}

def restoreTerm (K L m : Int) :=
  (ind (K=m)-ind (L=m))+(ind (-K=m)-ind (-L=m))

theorem restored (M : World X) (all : A.all=M.all) (rev : A.rev=M.rev)
    (r : X) {K L : Int} (v : 0<K) (a : A.wt r=K) (b : M.wt r=L)
    (u : ∀ x, x≠r → x≠A.rev r → A.wt x=M.wt x) (m : Int) :
    A.n m=M.n m+restoreTerm K L m := by
  let f := fun x => ind (A.wt x=m)-ind (M.wt x=m)
  let g := fun x => if x=r then f x else 0
  let w := fun x => if x=A.rev r then f x else 0
  have ar := A.flip r
  have mr := M.flip r
  rw [←rev] at mr
  have d : A.rev r≠r := by intro t;rw [t] at ar;omega
  have z (x : X) : f x=g x+w x := by
    by_cases e : x=r
    · subst x;simp [g,w,Ne.symm d]
    by_cases q : x=A.rev r
    · subst x;simp [g,w,d]
    simp [g,w,e,q,f,u x e q]
  have t : A.n m-M.n m=Fibre.total A.all f := by
    change Fibre.total A.all _-Fibre.total M.all _=_
    rw [←all,←totalSub]
  rw [byTerms _ (fun x _ => z x),totalAdd,
    onePoint A.nodup (A.full r) g (fun _ _ e => ite_eq_right e),
    onePoint A.nodup (A.full (A.rev r)) w (fun _ _ e => ite_eq_right e)] at t
  simp only [g,w,f,↓reduceIte,a,b,ar,mr] at t
  unfold restoreTerm
  omega

def topRow (hi : 2≤n) : Part n := ⟨[n],⟨by omega,Nat.le_refl _,trivial⟩,by simp⟩

theorem rankRestore (g : 4≤n) (m : Int) :
    (Crank.rankWorld n).n m=(Tail.rankWorld n g).n m+restoreTerm (n-1:Int) (n-2:Int) m := by
  refine restored (K:=(n:Int)-1) (A:=Crank.rankWorld n) (Tail.rankWorld n g) rfl rfl (topRow (by omega)) (by omega) rfl ?_ ?_ m
  · simp [Tail.rankWorld,Modified.M,topRow]
  intro x e q
  have a : x.val≠[n] := fun t => e (Subtype.ext t)
  have b : conjugate x.val≠[n] := by
    intro t
    apply q
    apply Subtype.ext
    change x.val=conjugate [n]
    rw [←t,(conjugation _ x.property.1).2.2.2]
  simp [Crank.rankWorld,Tail.rankWorld,Modified.M,a,b]

theorem crankRestore (v : 2≤n) (p : Nat) (m : Int) :
    (Crank.ordinary v).n m=(Crank.adjusted v p).n m+restoreTerm n (n-(p:Int)) m := by
  refine restored (A:=Crank.ordinary v) (Crank.adjusted v p) rfl rfl (topRow v) (by omega) ?_ ?_ ?_ m
  · simp [Crank.ordinary,Crank.crank,Crank.ones,topRow,show n≠1 by omega,OPAC.width]
  · simp [Crank.adjusted,Crank.modified,topRow]
  intro x e q
  have a : x.val≠[n] := fun t => e (Subtype.ext t)
  have b : x.val≠List.replicate n 1 := by
    intro t
    apply q
    apply Subtype.ext
    exact t.trans ((Crank.rowColumn v (topRow v)).2.mpr rfl).symm
  simp [Crank.ordinary,Crank.adjusted,Crank.modified,a,b]

def tips (R : Int) (repair : Bool) (j : Int) :=
  if j=R ∨ j= -R ∨ (repair=true ∧ j=0) then (1:Int) else 0

theorem tipsSym (R : Int) (r : Bool) (i : Int) : tips R r (-i)=tips R r i := by
  unfold tips;split <;> split <;> grind

theorem tipsSum (R : Int) (u : 0≤R) (r : Bool) :
    Fibre.total (span R.toNat) (tips R r) =
      if R=0 then 1 else if r then 3 else 2 := by
  by_cases d : R=0
  · subst R;simp [tips,span,Fibre.total]
  let atJ := fun (a i : Int) => ind (i=a)
  have t (a : Int) (v : -R ≤ a) (w : a≤R) : Fibre.total (span R.toNat) (atJ a)=1 := by
    rw [onePoint (ndSpan _) (spanMem.mpr (by omega : -(R.toNat:Int)≤a ∧ a≤R.toNat))]
    · simp [atJ]
    · intro x _ ne;exact no ne
  cases r
  · have e (i : Int) : tips R false i=atJ R i+atJ (-R) i := by
      simp only [tips,atJ,ind,Bool.false_eq_true,false_and,or_false]
      split <;> split <;> split <;> omega
    rw [byTerms _ (fun i _ => e i),totalAdd,t R (by omega) (by omega),
        t (-R) (by omega) (by omega)]
    simp [d]
  · have e (i : Int) : tips R true i=atJ R i+atJ (-R) i+atJ 0 i := by
      simp only [tips,atJ,ind,true_and]
      split <;> split <;> split <;> split <;> omega
    rw [byTerms _ (fun i _ => e i),totalAdd,totalAdd,t R (by omega) (by omega),
        t (-R) (by omega) (by omega),t 0 (by omega) (by omega)]
    simp [d]

theorem supply (big : 2≤h) (C : Int → Int) (f : finite C)
    (pos : ∀ j,0≤C j) (sym : ∀ j,C (-j)=C j) (R : Int) (u : 0≤R) (r : Bool)
    (m : A.n=expand h 1 (combine C (tips R r)))
    (lo : tips R r 0≤A.s) (cap : A.s≤C 0+tips R r 0) :
    Coefficients A h (if R=0 then 1 else if r then 3 else 2) := by
  obtain ⟨N,l⟩ := f
  have t : Census (tips R r) R.toNat (tips R r 0).toNat := by
    constructor
    · intro j a;unfold tips;split <;> grind
    · intro j;unfold tips;split <;> omega
    · exact tipsSym _ _
    · unfold tips;split <;> omega
    · rfl
  have b : Census C N (C 0).toNat :=
    ⟨l,pos,sym,by have := pos 0;omega,rfl⟩
  have e : A.n=(deck big (family b) (family t)).n := by
    funext i
    rw [m,expanded,deckHist,(familyData b).1,(familyData t).1]
  have par := centralParity e
  rw [deckFixed,(familyData b).2.1,(familyData t).2.1] at par
  have p := pos 0
  have q := t.pos 0
  refine ⟨C,tips R r,N,R.toNat,(A.s-tips R r 0).toNat,(tips R r 0).toNat,
    ⟨l,pos,sym,by omega,by omega⟩,t,m,by omega,tipsSum _ u _⟩

#print axioms rankRestore
#print axioms crankRestore
#print axioms supply
end
end OPAC.Variation.Perm
