import Extension
import Coordinates
import DirectMain
namespace OPAC.Port.Hybrid
open OPAC.Port.Direct Classical
noncomputable section
namespace T
open _root_.Strip
def half (s : Bool) : Int := if s then 3 else 2
theorem hp (s : Bool) : half s=2 ∨ half s=3 := by cases s <;> decide
def code (x : Shape) := if v : IsPart x then (onto x v).choose else []
def U (s : Bool) (x : Shape) := live (half s) (code x)
def S (s : Bool) (x : Shape) := _root_.Strip.read (move (half s) (code x))
def R (s : Bool) (x : Shape) := conjugate (S s (conjugate x))
theorem spec {x : Shape} (v : IsPart x) : shape (code x) ∧ _root_.Strip.read (code x)=x := by
  rw [code,dite_eq_left v];exact (onto x v).choose_spec
theorem enc {d : D} (v : shape d) : code (_root_.Strip.read d)=d :=
  inject (spec (validRead v)).1 v (spec (validRead v)).2
theorem flip (s : Bool) {x : Shape} (v : IsPart x) (a : U s x) : U s (conjugate x) := by
  obtain ⟨q,r⟩ := spec v
  unfold U
  rw [←r,readJ q,enc (reflectShape q)]
  exact (whole (hp s) _ a q).1
theorem closed (s : Bool) : Extend.Closed (U s) := by
  intro x v a b
  obtain ⟨w,_,_,e⟩ := conjugation x v
  exact a (e ▸ flip s w b)
theorem law (s : Bool) {x : Shape} (v : IsPart x) (a : U s x) :
    IsPart (S s x) ∧ U s (S s x) ∧ (S s x).sum=x.sum ∧
    (rank (S s x)-rank x)%p s=1 ∧ S s (conjugate (S s x))=conjugate x := by
  obtain ⟨q,r⟩ := spec v
  obtain ⟨_,l,u,b,c⟩ := whole (hp s) _ a q
  unfold S U
  refine ⟨validRead u,by rwa [enc u],(extent _ q u).1.trans (congrArg List.sum r),?_,?_⟩
  · rw [rankRead u,←show score (code x)=rank x by rw [←rankRead q,r]]
    cases s <;> exact b
  · rw [readJ u,enc (reflectShape u),c,←readJ q,r]
theorem backLaw (s : Bool) {y : Shape} (v : IsPart y) (a : U s y) :
    IsPart (R s y) ∧ U s (R s y) ∧ (R s y).sum=y.sum ∧
    (rank y-rank (R s y))%p s=1 ∧ S s (R s y)=y := by
  obtain ⟨w,f,g,t⟩ := conjugation y v
  obtain ⟨b,c,d,e,i⟩ := law s w (flip s v a)
  obtain ⟨j,k,l,_⟩ := conjugation _ b
  unfold R
  exact ⟨j,flip s b c,l.trans (d.trans g),by rw [k];rw [f] at e;rw [show rank y - -rank (S s (conjugate y))=rank (S s (conjugate y))- -rank y by omega];exact e,i.trans t⟩
end T
open T
variable {s : Bool} {n : Nat}
def fwd (h : good s n) (j : Int) (x : Fiber s n j) : Fiber s n (j+1) :=
  if a : U s x.val then ⟨S s x.val,by
    obtain ⟨v,t,b⟩ := x.property
    obtain ⟨w,_,d,e,_⟩ := law s v a
    exact ⟨w,d.trans t,by cases s <;> simp [p] at * <;> omega⟩⟩
  else (adj s n h j).go x
def bwd (h : good s n) (j : Int) (x : Fiber s n (j+1)) : Fiber s n j :=
  if a : U s x.val then ⟨T.R s x.val,by
    obtain ⟨v,t,b⟩ := x.property
    obtain ⟨w,_,d,e,_⟩ := backLaw s v a
    exact ⟨w,d.trans t,by cases s <;> simp [p] at * <;> omega⟩⟩
  else (adj s n h j).undo x
def wire (h : good s n) : Extend.Wiring (U s) s n where
  S := fwd h
  R := bwd h
  sv := by intro j x a;rw [fwd,dite_eq_left a];exact (law s x.property.1 a).2.1
  ru := by intro j x a;rw [bwd,dite_eq_left a];exact (backLaw s x.property.1 a).2.1
  rs := by
    intro j x a
    have e := law s x.property.1 a
    rw [fwd,dite_eq_left a,bwd,dite_eq_left e.2.1]
    apply Subtype.ext
    change T.R s (S s x.val)=x.val
    rw [T.R,e.2.2.2.2,(conjugation _ x.property.1).2.2.2]
  sr := by
    intro j x a
    have e := backLaw s x.property.1 a
    rw [bwd,dite_eq_left a,fwd,dite_eq_left e.2.1]
    exact Subtype.ext e.2.2.2.2
def step (h : good s n) (x : Shape) :=
  if b : (IsPart x ∧ x.sum=n) ∧ ¬U s x then ((Extend.system (wire h) (closed s) h).turn ⟨x,b⟩).val else S s x
theorem fastStep (h : good s n) {x : Shape} (a : U s x) : step h x=S s x := by
  rw [step,dite_eq_right (fun q => q.2 a)]
theorem fastIter (h : good s n) {x : Shape} (v : IsPart x) (a : U s x) (k : Nat) :
    IsPart (iterate (step h) x k) ∧ U s (iterate (step h) x k) ∧
    code (iterate (step h) x k)=_root_.Strip.iter (half s) (code x) k ∧
    rankMod (modN s) (iterate (step h) x k)=(rankMod (modN s) x+k)%modN s := by
  induction k with
  | zero =>
    refine ⟨v,a,rfl,?_⟩
    rw [iterate];cases s <;> simp [rankMod,modN] <;> omega
  | succ k ih =>
    obtain ⟨b,c,d,e⟩ := ih
    obtain ⟨f,g,_,l,_⟩ := law s b c
    rw [iterate,fastStep h c]
    refine ⟨f,g,?_,?_⟩
    · have u := (_root_.Strip.whole (hp s) _ c (T.spec b).1).2.2.1
      rw [S,enc u,_root_.Strip.iter,d]
    · cases s <;> simp [rankMod,modN,p] at e l ⊢ <;> omega
theorem commute (f : Shape → Shape) (x : Shape) (k : Nat) :
    iterate f (f x) k=iterate f x (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,ih];rfl
theorem verified (h : good s n) : Statement (modN s) n (step h) := by
  intro l g
  obtain ⟨valid,sum⟩ := (partsEq n l).mp g
  by_cases a : U s l
  · have ret (k : Nat) : iterate (step h) l k=l ↔ k%modN s=0 := by
      obtain ⟨b,_,d,_⟩ := fastIter h valid a k
      have e := _root_.Strip.exactReturn (hp s) _ a k
      have u : iterate (step h) l k=l ↔ code (iterate (step h) l k)=code l :=
        ⟨congrArg code,fun m => by rw [←(T.spec b).2,m,(T.spec valid).2]⟩
      rw [u,d,e];cases s <;> simp [modN,half] <;> omega
    have period := (ret (modN s)).mpr (Nat.mod_self _)
    have pos := positive s
    have e := law s valid a
    refine ⟨by rw [fastStep h a];exact (partsEq _ _).mpr ⟨e.1,e.2.2.1.trans sum⟩,
      fun k => (fastIter h valid a k).2.2.2,period,?_,?_,?_,?_⟩
    · intro k p b t;have q := (ret k).mp t;rw [Nat.mod_eq_of_lt b] at q;omega
    · change iterate (step h) l (modN s-1+1)=l
      rw [Nat.sub_add_cancel pos];exact period
    · rw [commute,Nat.sub_add_cancel pos];exact period
    · rw [fastStep h a,fastStep h (T.flip s e.1 e.2.1)];exact e.2.2.2.2
  let F := Extend.system (wire h) (closed s) h
  have one (x : Extend.Part (U s) n) : step h x.val=(F.turn x).val := by
    unfold step;rw [dite_eq_left x.property]
  have run (x : Extend.Part (U s) n) (k : Nat) : iterate (step h) x.val k=(F.run x k).val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate,ih,one];rfl
  let x : Extend.Part (U s) n := ⟨l,⟨valid,sum⟩,a⟩
  obtain ⟨⟨e,u⟩,r,⟨v,w⟩,j⟩ := Extend.allCycles (wire h) (closed s) h x
  change step h x.val∈parts n ∧ _
  refine ⟨by rw [one];exact (partsEq _ _).mpr (F.turn x).property.1,?_,?_,?_,?_,?_,?_⟩
  · intro k;rw [show l=x.val from rfl,run];exact r k
  · exact (run x _).trans (congrArg Subtype.val e)
  · intro k a b t
    exact u k a b (Subtype.ext ((run x k).symm.trans t))
  · rw [show l=x.val from rfl,run,one];exact congrArg Subtype.val v
  · rw [show l=x.val from rfl,one,run];exact congrArg Subtype.val w
  · rw [show l=x.val from rfl,one]
    exact (one (Extend.transpose (closed s) (F.turn x))).trans (congrArg Subtype.val j)
theorem five (k : Nat) : Statement 5 (5*k+4) (step (s:=false) (n:=5*k+4) (by simp [good])) := verified _
theorem seven (k : Nat) : Statement 7 (7*k+5) (step (s:=true) (n:=7*k+5) (by simp [good])) := verified _
#print axioms five
#print axioms seven
