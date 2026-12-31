import Initial
import Reference
/-! Certificates for the crank cases at index zero, and the statement for every
index. `Attains` caps the spread at p+1, which fails for p=5 and p=7 here, so the
initial cases have their own predicate. `Realizes` and `crankEndToEnd` are unchanged. -/
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation

theorem rigid {X : Type} {A : World X} {h : Nat}
    (one : ∀ x y, A.wt x%modulus h=A.wt y%modulus h → x=y)
    {F G : Bij X X} (a : Variation.Perm.Laws A h F) (b : Variation.Perm.Laws A h G) : G=F := by
  have f : ∀ x, G.f x=F.f x := by
    intro x
    apply one
    have u := a.step x
    have v := b.step x
    rw [show A.wt (G.f x)=A.wt x+(A.wt (G.f x)-A.wt x) by omega,
      show A.wt (F.f x)=A.wt x+(A.wt (F.f x)-A.wt x) by omega,Int.add_emod,v,
      Int.add_emod (A.wt x) (A.wt (F.f x)-A.wt x),u]
  have g : ∀ x, G.g x=F.g x := by
    intro x
    have t := f (F.g x)
    rw [F.right] at t
    exact (congrArg G.g t).symm.trans (G.left _)
  cases F;cases G
  simp only [Bij.mk.injEq]
  exact ⟨funext f,funext g⟩

/-- One weight in each residue class makes the reversal law automatic. -/
theorem forced {X : Type} {A : World X} {h : Nat}
    (one : ∀ x y, A.wt x%modulus h=A.wt y%modulus h → x=y) (F : Bij X X)
    (s : ∀ x, (A.wt (F.f x)-A.wt x)%modulus h=1%modulus h) : Variation.Perm.Laws A h F := by
  refine ⟨s,?_,?_⟩
  · intro x
    have t : ∀ i : Nat, A.wt (Fibre.run F.f x i)%modulus h=(A.wt x+i)%modulus h := by
      intro i
      induction i with
      | zero => simp [Fibre.run]
      | succ i ih =>
        rw [ranSucc,show A.wt (F.f (Fibre.run F.f x i))=
          A.wt (Fibre.run F.f x i)+(A.wt (F.f (Fibre.run F.f x i))-A.wt (Fibre.run F.f x i)) by omega,
          Int.add_emod,s,ih,←Int.add_emod]
        congr 1;omega
    apply one
    rw [t]
    exact Int.add_emod_right _ _
  · intro x
    apply one
    have a := s (A.rev x)
    have b := s (F.g x)
    rw [F.right] at b
    rw [A.flip] at a
    rw [A.flip]
    rw [show A.wt (F.f (A.rev x))= -A.wt x+(A.wt (F.f (A.rev x))-(-A.wt x)) by omega,
      show -A.wt (F.g x)= -A.wt x+(A.wt x-A.wt (F.g x)) by omega,
      Int.add_emod,a,Int.add_emod (-A.wt x) (A.wt x-A.wt (F.g x)),b]

/-- All conclusions for one initial size. `cs` lists the successive cranks from zero.
`W`, `D` and `V` are the spread, the largest jump and the total variation. Each is
attained by the displayed action and is a lower bound for every admissible one. -/
def Initial (n h : Nat) (v : 2≤n) (cs : List Int) (W D V : Int) : Prop :=
  ∃ (F : Bij (Part n) (Part n)) (_ : Variation.Perm.Laws (Crank.ordinary v) h F),
    (∀ x t, Fibre.run F.f x t=x ↔ t%(2*h+1)=0) ∧
    (∀ x : Part n, ∀ f : Bool,
      (dispatch false f h x.val).1=some (if f then F.f x else F.g x).val ∧
      (dispatch false f h x.val).2≤priced n) ∧
    (∃ x, (Crank.ordinary v).wt x=0 ∧ startWord (Crank.ordinary v) F x (2*h+1)=cs) ∧
    (Spread (Crank.ordinary v) F W ∧
      ∃ x i, (Crank.ordinary v).wt (Fibre.run F.f x i)-(Crank.ordinary v).wt x=W) ∧
    (Jumps (Crank.ordinary v) F D ∧
      ∃ x, (((Crank.ordinary v).wt (F.f x)-(Crank.ordinary v).wt x).natAbs:Int)=D) ∧
    Cost (Crank.ordinary v) F=V ∧
    (∀ {G}, Variation.Perm.Laws (Crank.ordinary v) h G → G=F) ∧
    (∀ {G}, Variation.Perm.Laws (Crank.ordinary v) h G →
      (∀ b, Spread (Crank.ordinary v) G b → W≤b) ∧
      (∀ b, Jumps (Crank.ordinary v) G b → D≤b) ∧ V≤Cost (Crank.ordinary v) G)

def nextOf (f : Bool) (h : Nat) (x : Shape) := ((dispatch false f h x).1).getD []

/-- The finite checks on the enumerated partitions. Every field is decided by the kernel. -/
structure Checks (n h : Nat) (cs : List Int) (W D V : Int) (o a b : Shape) (j : Nat) : Prop where
  one : ∀ x∈parts n, ∀ y∈parts n, Crank.crank x%modulus h=Crank.crank y%modulus h → x=y
  out : ∀ x∈parts n, ∀ f : Bool, nextOf f h x∈parts n ∧
    (dispatch false f h x).1=some (nextOf f h x) ∧ (dispatch false f h x).2≤priced n
  back : ∀ x∈parts n, nextOf false h (nextOf true h x)=x ∧ nextOf true h (nextOf false h x)=x
  step : ∀ x∈parts n, (Crank.crank (nextOf true h x)-Crank.crank x)%modulus h=1%modulus h
  start : o∈parts n ∧ Crank.crank o=0 ∧
    (List.range (2*h+1)).map (fun i => Crank.crank (Fibre.run (nextOf true h) o i))=cs
  spread : ∀ x∈parts n, ∀ y∈parts n, Crank.crank y-Crank.crank x≤W
  wide : a∈parts n ∧ Crank.crank (Fibre.run (nextOf true h) a j)-Crank.crank a=W
  jump : ∀ x∈parts n, ((Crank.crank (nextOf true h x)-Crank.crank x).natAbs:Int)≤D
  long : b∈parts n ∧ ((Crank.crank (nextOf true h b)-Crank.crank b).natAbs:Int)=D
  sum : ((parts n).map fun x => ((Crank.crank (nextOf true h x)-Crank.crank x).natAbs:Int)).sum=V

theorem fromChecks {n h : Nat} (v : 2≤n) {cs : List Int} {W D V : Int} {o a b : Shape} {j : Nat}
    (q : Checks n h cs W D V o a b j) : Initial n h v cs W D V := by
  have mem (x : Part n) : x.val∈parts n := (partsEq n x.val).mpr x.property
  have wt (x : Part n) : (Crank.ordinary v).wt x=Crank.crank x.val := rfl
  let F : Bij (Part n) (Part n) :=
    ⟨fun x => ⟨nextOf true h x.val,(partsEq n _).mp (q.out _ (mem x) true).1⟩,
     fun x => ⟨nextOf false h x.val,(partsEq n _).mp (q.out _ (mem x) false).1⟩,
     fun x => Subtype.ext (q.back _ (mem x)).1,fun x => Subtype.ext (q.back _ (mem x)).2⟩
  have runs (x : Part n) (i : Nat) : (Fibre.run F.f x i).val=Fibre.run (nextOf true h) x.val i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [ranSucc,ranSucc,←ih]
  have one : ∀ x y, (Crank.ordinary v).wt x%modulus h=(Crank.ordinary v).wt y%modulus h → x=y :=
    fun x y e => Subtype.ext (q.one _ (mem x) _ (mem y) e)
  have l : Variation.Perm.Laws (Crank.ordinary v) h F := forced one F (fun x => q.step _ (mem x))
  have s : Spread (Crank.ordinary v) F W := fun x i => q.spread _ (mem x) _ (mem _)
  have w : ∃ x i, (Crank.ordinary v).wt (Fibre.run F.f x i)-(Crank.ordinary v).wt x=W :=
    ⟨⟨a,(partsEq n a).mp q.wide.1⟩,j,by rw [wt,wt,runs];exact q.wide.2⟩
  have g : ∃ x, (((Crank.ordinary v).wt (F.f x)-(Crank.ordinary v).wt x).natAbs:Int)=D :=
    ⟨⟨b,(partsEq n b).mp q.long.1⟩,q.long.2⟩
  have c : Cost (Crank.ordinary v) F=V := by
    rw [←q.sum]
    unfold Cost Fibre.total
    exact congrArg List.sum (List.attachWith_map_val
      (f:=fun x => ((Crank.crank (nextOf true h x)-Crank.crank x).natAbs:Int)) _)
  refine ⟨F,l,Variation.Perm.firstPeriod l,?_,?_,⟨s,w⟩,⟨fun x => q.jump _ (mem x),g⟩,c,
    fun u => rigid one l u,?_⟩
  · intro x f
    obtain ⟨_,e,p⟩ := q.out _ (mem x) f
    refine ⟨?_,p⟩
    rw [e];cases f <;> rfl
  · refine ⟨⟨o,(partsEq n o).mp q.start.1⟩,q.start.2.1,?_⟩
    refine Eq.trans ?_ q.start.2.2
    unfold startWord
    apply List.map_congr_left
    intro i _
    rw [wt,runs]
  · intro G u
    have e := rigid one l u
    subst e
    refine ⟨?_,?_,Int.le_of_eq c.symm⟩
    · intro m t
      obtain ⟨x,i,y⟩ := w
      rw [←y];exact t x i
    · intro m t
      obtain ⟨x,y⟩ := g
      rw [←y];exact t x

set_option maxRecDepth 100000 in
theorem checkFour : Checks 4 2 [0,-4,2,-2,4] 8 6 24 [3,1] [1,1,1,1] [1,1,1,1] 3 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
theorem checkFive : Checks 5 3 [0,1,-5,3,-3,5,-1] 10 8 36 [4,1] [1,1,1,1,1] [1,1,1,1,1] 3 := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
theorem checkSix : Checks 6 5 [0,1,2,3,4,-6,6,-4,-3,-2,-1] 12 12 40
    [5,1] [1,1,1,1,1,1] [1,1,1,1,1,1] 1 := by
  constructor <;> decide +kernel

theorem initialFive : Initial 4 2 (by decide) [0,-4,2,-2,4] 8 6 24 := fromChecks _ checkFour
theorem initialSeven : Initial 5 3 (by decide) [0,1,-5,3,-3,5,-1] 10 8 36 := fromChecks _ checkFive
theorem initialEleven : Initial 6 5 (by decide)
    [0,1,2,3,4,-6,6,-4,-3,-2,-1] 12 12 40 := fromChecks _ checkSix

/-- Rows are `(n,h,cranks,W,D,V)`. -/
def initialTable : List (Nat × Nat × List Int × Int × Int × Int) :=
  [(4,2,[0,-4,2,-2,4],8,6,24),(5,3,[0,1,-5,3,-3,5,-1],10,8,36),
   (6,5,[0,1,2,3,4,-6,6,-4,-3,-2,-1],12,12,40)]

theorem elsewhere {r : Bool} {h : Nat} {x : Shape} (e : initial r h x.sum=false) (f : Bool) :
    (dispatch r f h x).1=(execute r f h x).1 ∧
    (dispatch r f h x).2=x.length+8+(execute r f h x).2 := by
  simp [dispatch,e]

/-- The earlier conclusion together with the charge for the dispatched evaluator. -/
def Dispatched (n h : Nat) (r : Bool) (A : World (Part n)) (e : Int) : Prop :=
  Realizes n h r A e ∧ ∀ x : Part n, ∀ f : Bool,
    (dispatch r f h x.val).1=(execute r f h x.val).1 ∧ (dispatch r f h x.val).2≤priced n

theorem lift {n h : Nat} {r : Bool} {A : World (Part n)} {e : Int}
    (o : initial r h n=false) (q : Realizes n h r A e) : Dispatched n h r A e := by
  refine ⟨q,?_⟩
  intro x f
  obtain ⟨F,_,_,_,c,_⟩ := q
  obtain ⟨a,b⟩ := elsewhere (r:=r) (h:=h) (x:=x.val) (by rw [x.property.2];exact o) f
  have t := (c x f).2
  have l := RankPath.lengthBound _ x.property.1
  rw [x.property.2] at l
  exact ⟨a,by unfold priced;omega⟩

variable {n h k : Nat}
theorem rankDispatched (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    Dispatched n h true (Crank.rankWorld n) (rankE (modulus h) n) :=
  lift rfl (rankEndToEnd prog)

/-- Every index. The positive branch is `crankEndToEnd`. -/
theorem crankDispatched (v : 2≤n)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    (1≤k → Dispatched n h false (Crank.ordinary v) (crankE k)) ∧
    (k=0 → ∃ cs W D V, (n,h,cs,W,D,V)∈initialTable ∧ Initial n h v cs W D V) := by
  constructor
  · intro p
    refine lift ?_ (crankEndToEnd p prog)
    have a : n≠4 := by omega
    have b : n≠5 := by omega
    have c : n≠6 := by omega
    simp [initial,a,b,c]
  · intro z
    subst z
    rcases prog with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,_,_,by simp [initialTable],initialFive⟩
    · exact ⟨_,_,_,_,by simp [initialTable],initialSeven⟩
    · exact ⟨_,_,_,_,by simp [initialTable],initialEleven⟩

/-- One action computed in both directions, of exact period, with least spread,
least largest jump and least total variation among all admissible actions. -/
def Best (n h : Nat) (r : Bool) (A : World (Part n)) : Prop :=
  ∃ (F : Bij (Part n) (Part n)) (_ : Variation.Perm.Laws A h F),
    (∀ x t, Fibre.run F.f x t=x ↔ t%(2*h+1)=0) ∧
    (∀ x : Part n, ∀ f : Bool,
      (dispatch r f h x.val).1=some (if f then F.f x else F.g x).val ∧
      (dispatch r f h x.val).2≤priced n) ∧
    ∀ {G}, Variation.Perm.Laws A h G →
      (∀ b, Spread A G b → Spread A F b) ∧ (∀ b, Jumps A G b → Jumps A F b) ∧
      Cost A F≤Cost A G

theorem best {r : Bool} {A : World (Part n)} {e : Int} (q : Dispatched n h r A e) :
    Best n h r A := by
  obtain ⟨⟨F,l,a,p,c,lo⟩,d⟩ := q
  refine ⟨F,l,p,fun x f => ⟨(d x f).1.trans (c x f).1,(d x f).2⟩,?_⟩
  intro G u
  obtain ⟨s,j,t,_⟩ := lo u
  refine ⟨fun b g x i => Int.le_trans (a.1 x i) (s b g),
    fun b g x => Int.le_trans (a.2.1 x) (j b g),?_⟩
  rw [a.2.2.2];exact t

theorem rankBest (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    Best n h true (Crank.rankWorld n) := best (rankDispatched prog)

theorem crankBest (v : 2≤n)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    Best n h false (Crank.ordinary v) := by
  obtain ⟨a,b⟩ := crankDispatched v prog
  by_cases z : k=0
  · obtain ⟨_,_,_,_,_,F,l,p,c,_,_,_,_,o,_⟩ := b z
    refine ⟨F,l,p,c,?_⟩
    intro G u
    have t := o u
    subst t
    exact ⟨fun _ g => g,fun _ g => g,Int.le_refl _⟩
  · exact best (a (by omega))

theorem pricedPolynomial (n : Nat) :
    priced n = 18*n^11 + 180*n^10 + 810*n^9 + 2160*n^8 + 3807*n^7 +
      4716*n^6 + 4299*n^5 + 3000*n^4 + 1694*n^3 + 1036*n^2 + 763*n + 291 := by
  unfold priced
  rw [polynomial]
  omega

/-- Without the dispatch the evaluator returns nothing on some inputs of size four and five.
At size six it already gives the displayed row in both directions. -/
theorem undispatched :
    (execute false true 2 [4]).1=none ∧ (execute false true 3 [4,1]).1=none ∧
    ∀ x∈parts 6, ∀ f : Bool, (execute false f 5 x).1=(dispatch false f 5 x).1 := by
  refine ⟨?_,?_,?_⟩
  · rw [executeReference _ _ _ _ ((partsEq 4 [4]).mp (by decide +kernel)).1 (by decide)]
    decide +kernel
  · rw [executeReference _ _ _ _ ((partsEq 5 [4,1]).mp (by decide +kernel)).1 (by decide)]
    decide +kernel
  · have t : ∀ x∈parts 6, ∀ f : Bool,
        reference false f 5 6 (lists false 6) (table false 5 6) x=(dispatch false f 5 x).1 := by
      decide +kernel
    intro x m f
    obtain ⟨a,b⟩ := (partsEq 6 x).mp m
    rw [executeReference _ _ _ _ a (by omega),b]
    exact t x m f

/-- The three rows list every partition once: 5+7+11 inputs, hence 46 directional outputs. -/
theorem rowsComplete : (row 4).Perm (parts 4) ∧ (row 5).Perm (parts 5) ∧ (row 6).Perm (parts 6) ∧
    (parts 4).length+(parts 5).length+(parts 6).length=23 := by decide +kernel

/-- All 46 outputs: the forward and backward maps move one place along the closed row. -/
theorem outputs : ∀ t∈[(2,4,5),(3,5,7),(5,6,11)], ∀ i∈List.range t.2.2,
    (dispatch false true t.1 ((row t.2.1)[i]?.getD [])).1=(row t.2.1)[(i+1)%t.2.2]? ∧
    (dispatch false false t.1 ((row t.2.1)[(i+1)%t.2.2]?.getD [])).1=(row t.2.1)[i]? := by
  decide +kernel

#print axioms undispatched
#print axioms rowsComplete
#print axioms outputs
#print axioms initialFive
#print axioms initialSeven
#print axioms initialEleven
#print axioms rankDispatched
#print axioms crankDispatched
#print axioms rankBest
#print axioms crankBest
#print axioms pricedPolynomial
end OPAC.Engine
