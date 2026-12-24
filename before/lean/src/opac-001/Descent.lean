import Marks
namespace OPAC.Port
open Lattice (T)
abbrev Label := Shape × Nat
def firstM (s : Bool) : Int := if s then -2 else -1
def pureP (s : Bool) (n : Nat) (t : Int) (x : Label) :=
  IsPart x.1 ∧ x.1.sum=n ∧ x.2<deg s ∧ target s ((t-rank x.1)%p s)
def pureC (s : Bool) (t : Int) (x : Label) := hue s ((t-rank x.1)%p s)
def put (m : Int) (x : Label) : Mark := ((m,x.1),x.2)
def eraseM (x : Mark) : Label := (x.1.2,x.2)

def layer (s : Bool) (N t m : Int) (z : Nat) (l : m≤0) (r : special s (m%p s))
    (e : T m+2*z=N) :
    Match (fun x => marks s N t x ∧ x.1.1=m) (marksC s t) ⇄ Match (pureP s z t) (pureC s t) := by
  have a (x : Label) : marks s N t (put m x) ↔ pureP s z t x := by
    simp [marks,base,put,pureP,residue,l,r];grind
  have b (x : Label) : marksC s t (put m x)=m+(offset s (m%p s)+pureC s t x) := rfl
  constructor
  · intro w
    refine transport _ _ _ (fun y => marksC s t y - (m+offset s (m%p s))) (put m) eraseM ?_ ?_
      (congrMatch (fun _ => Iff.rfl) (by intros;omega) w)
    · intro x h
      exact ⟨⟨(a x).mpr h,rfl⟩,rfl,by rw [b];omega⟩
    · rintro ⟨⟨j,x⟩,i⟩ ⟨h,u⟩
      change j=m at u;subst j
      exact ⟨(a (x,i)).mp h,rfl⟩
  · intro w
    refine transport _ _ _ (fun x => m+(offset s (m%p s)+pureC s t x)) eraseM (put m) ?_ ?_
      (congrMatch (fun _ => Iff.rfl) (by intros;omega) w)
    · rintro ⟨⟨j,x⟩,i⟩ ⟨h,u⟩
      change j=m at u;subst j
      exact ⟨(a (x,i)).mp h,rfl,rfl⟩
    · intro x h
      exact ⟨⟨(a x).mpr h,rfl⟩,rfl⟩

theorem lower (s : Bool) (n z : Nat) (m : Int) (h : good s n)
    (g : m≤0) (w : special s (m%p s)) (e : T m+2*z=2*((n:Int)+inc s))
    (d : m≠firstM s) : z<n ∧ good s z := by
  have j := progression m n z g
  unfold T at e
  rw [productEven] at e
  cases s <;> simp [good,special,firstM,p,inc] at * <;> grind

def boundedMatch (s : Bool) (fuel n : Nat) (t : Int) (h : good s n) (bound : n≤fuel) :
    Match (pureP s n t) (pureC s t) := by
    induction fuel generalizing n with
    | zero => cases s <;> simp [good] at h <;> omega
    | succ fuel ih =>
      let N := 2*((n:Int)+inc s)
      have g : firstM s≤0 ∧ special s (firstM s%p s) ∧ T (firstM s)+2*n=N := by
        cases s <;> simp [firstM,special,p,N,inc,T] <;> omega
      apply (layer s N t _ n g.1 g.2.1 g.2.2).mp
      apply removeMatched _ _ _ (fun _ v => v.1) (smallMarks _ _ _) (theta s n t h)
      apply combine _ _ (fun x => x.1.1)
      intro m
      let z := ((N-T m)/2).toNat
      by_cases q : m≤0 ∧ special s (m%p s) ∧ T m+2*z=N ∧ m≠firstM s
      · have a := lower s n z m h q.1 q.2.1 q.2.2.1 q.2.2.2
        have k := (layer s N t m z q.1 q.2.1 q.2.2.1).mpr (ih z a.2 (by omega))
        exact congrMatch (by intro y;have := q.2.2.2;grind) (fun _ _ _ _ r => r) k
      · apply vacuous
        rintro ⟨⟨u,x⟩,j⟩ ⟨⟨v,d⟩,e⟩
        change u=m at e;subst u
        apply q
        refine ⟨v.1.1,v.2.2.1,?_,fun t => d ⟨v,t⟩⟩
        have w : T m+2*x.sum=N := v.1.2.2
        unfold z;omega
def labelledMatch (s : Bool) (n : Nat) (t : Int) (h : good s n) :
    Match (pureP s n t) (pureC s t) := boundedMatch s n n t h (Nat.le_refl n)
#print axioms labelledMatch
end OPAC.Port
