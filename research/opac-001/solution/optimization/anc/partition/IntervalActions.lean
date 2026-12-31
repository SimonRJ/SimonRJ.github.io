import Slots
/-! Rotation, reversal and conjugacy of the reflection-compatible
interval allocations in Section 8. -/
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y Z : Type} {h : Nat} {b : Int}

def run (f : X → X) (x : X) : Nat → X
| 0 => x
| k+1 => f (run f x k)
@[simp] theorem ranZero (f : X → X) (x : X) : run f x 0 = x := rfl
theorem ranSucc (f : X → X) (x : X) (n : Nat) :
    run f x (n+1) = f (run f x n) := rfl
theorem runAdd (f : X → X) (x : X) (n k : Nat) :
    run f x (n+k)=run f (run f x n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,ranSucc,ih,ranSucc]

def next (i : Idx h) : Idx h :=
  ⟨if i.val=2*h then 0 else i.val+1,by have := i.property;split <;> omega⟩
def prev (i : Idx h) : Idx h :=
  ⟨if i.val=0 then 2*h else i.val-1,by have := i.property;split <;> omega⟩
theorem nextRev (i : Idx h) : next (backwards i)=backwards (prev i) := by
  apply Subtype.ext;have := i.property
  simp only [backwards,prev,next]
  grind
theorem nextMod (i : Idx h) : (next i).val=(i.val+1)%(2*h+1) := by
  have := i.property
  simp only [next]
  split
  next t => simp [t]
  next t => exact (Nat.mod_eq_of_lt (by omega)).symm

def rotate (h : Nat) : Bij (Y × Idx h) (Y × Idx h) where
  f p := (p.1,next p.2)
  g p := (p.1,prev p.2)
  left p := by
    refine Prod.ext rfl ?_;apply Subtype.ext
    have := p.2.property
    simp only [next,prev];grind
  right p := by
    refine Prod.ext rfl ?_;apply Subtype.ext
    have := p.2.property
    simp only [next,prev];grind

variable {A : World X} {B : World Y} {D : World Z}
def turn (u : Bij X (Y × Idx h)) : Bij X X := (u.trans (rotate h)).trans u.symm
theorem turnF (u : Bij X (Y × Idx h)) (x : X) :
    u.f ((turn u).f x) = ((u.f x).1,next (u.f x).2) :=
  u.right _
theorem turnG (u : Bij X (Y × Idx h)) (x : X) :
    u.f ((turn u).g x) = ((u.f x).1,prev (u.f x).2) :=
  u.right _
theorem turnIndex (u : Bij X (Y × Idx h)) (x : X) (k : Nat) :
    (u.f (run (turn u).f x k)).1 = (u.f x).1 ∧
    (u.f (run (turn u).f x k)).2.val = ((u.f x).2.val+k)%(2*h+1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (u.f x).2.property]
  | succ k ih =>
    rw [ranSucc,turnF]
    simp only [ih.1,nextMod,ih.2,Nat.mod_add_mod,Nat.add_assoc,true_and]
theorem inject (u : Bij X Y) {x y} (e : u.f x=u.f y) : x=y := by
  simpa only [u.left] using congrArg u.g e

theorem exactPeriod (u : Bij X (Y × Idx h)) (x : X) (k : Nat) :
    run (turn u).f x k=x ↔ k%(2*h+1)=0 := by
  obtain ⟨ey,ei⟩ := turnIndex u x k
  have z := (u.f x).2.property
  constructor
  · intro eq
    rw [eq] at ei
    have t : ((u.f x).2.val+k)%(2*h+1)=(u.f x).2.val%(2*h+1) :=
      ei.symm.trans (Nat.mod_eq_of_lt z).symm
    obtain ⟨a,c,q⟩ := Nat.mod_eq_mod_iff.mp t
    exact (Nat.mod_eq_mod_iff.mpr ⟨a,c,by omega⟩ : k%(2*h+1)=0%(2*h+1)).trans (Nat.zero_mod _)
  · intro v
    apply inject u
    apply Prod.ext ey
    apply Subtype.ext
    rw [ei,←Nat.add_mod_mod,v,Nat.add_zero,Nat.mod_eq_of_lt z]

def Short (A : World X) (h : Nat) (b : Int) (u : Bij X X) :=
  ∀ x, A.wt (u.f x)=A.wt x+b ∨ A.wt (u.f x)=A.wt x+b-width h b

def Laws (A : World X) (h : Nat) (b : Int) (u : Bij X X) :=
  Short A h b u ∧
  (∀ x k, run u.f x k=x ↔ k%(2*h+1)=0) ∧
  ∀ x, u.f (A.rev x) = A.rev (u.g x)

theorem shortTurn (u : Bij X (Y × Idx h))
    (w : ∀ x, (slots B h b).wt (u.f x) = A.wt x) :
    Short A h b (turn u) := by
  intro x
  rw [← w ((turn u).f x),← w x,turnF]
  change B.wt (u.f x).1 + shift h b (next (u.f x).2).val =
    B.wt (u.f x).1 + shift h b (u.f x).2.val + b ∨
    B.wt (u.f x).1 + shift h b (next (u.f x).2).val =
    B.wt (u.f x).1 + shift h b (u.f x).2.val + b-width h b
  by_cases e : (u.f x).2.val=2*h
  · right
    simp only [next,e,ite_true,shift,width,Int.natCast_mul,Int.natCast_zero,
      show ((2:Nat):Int)=2 from rfl,Int.sub_mul,Int.add_mul,Int.one_mul,Int.zero_mul]
    omega
  · left
    simp only [next,ite_eq_right e,shift,Int.natCast_add,Int.natCast_one,Int.sub_mul,
      Int.add_mul,Int.one_mul]
    omega

theorem turnLaws (d : Layout A B h b) : Laws A h b (turn d.toBij) := by
  refine ⟨shortTurn (B:=B) _ d.weight,exactPeriod _,?_⟩
  intro x
  apply inject d.toBij
  rw [turnF,d.comm,d.comm,turnG]
  exact Prod.ext rfl (nextRev _)

theorem buildAction (A : World X) (h : Nat) (b : Int) (pb : 0<b) {C : Int → Int}
    (f : finite C) (e : A.n=expand h b C) (nn : ∀ m, 0≤C m) (cap : A.s≤C 0) :
    ∃ u, Laws A h b u := by
  obtain ⟨Y,B,⟨d⟩⟩ := (criterion A h b pb f e).mpr ⟨nn,cap⟩
  exact ⟨turn d.toBij,turnLaws d⟩

def World.Iso.back (d : A.Iso B) : B.Iso A where
  toBij := d.toBij.symm
  weight y := by change A.wt (d.g y)=_;rw [←d.weight,d.right]
  comm y := by
    change d.g (B.rev y)=A.rev (d.g y)
    apply inject d.toBij
    rw [d.comm,d.right,d.right]

def World.Iso.chain (d : A.Iso B) (v : B.Iso D) : A.Iso D where
  toBij := d.toBij.trans v.toBij
  weight x := (v.weight _).trans (d.weight x)
  comm x := by change v.f (d.f (A.rev x))=_;rw [d.comm,v.comm];rfl

def liftRows (r : B.Iso D) (h : Nat) (b : Int) :
    (slots B h b).Iso (slots D h b) where
  f p := (r.f p.1,p.2)
  g p := (r.g p.1,p.2)
  left _ := Prod.ext (r.left _) rfl
  right _ := Prod.ext (r.right _) rfl
  weight p := congrArg (· + shift h b p.2.val) (r.weight p.1)
  comm _ := Prod.ext (r.comm _) rfl

theorem rowIso (pb : 0<b) (d : Layout A B h b) (c : Layout A D h b) :
    Nonempty (B.Iso D) := by
  obtain ⟨e,u⟩ := layoutData d
  obtain ⟨t,v⟩ := layoutData c
  exact ⟨World.classify B D (expandInjective pb (bounded B) (bounded D) (e.symm.trans t))
    (u.symm.trans v)⟩

theorem conjugacy (pb : 0<b) (d : Layout A B h b) (c : Layout A D h b) :
    ∃ v : A.Iso A, ∀ x, v.f ((turn d.toBij).f x) = (turn c.toBij).f (v.f x) := by
  obtain ⟨r⟩ := rowIso pb d c
  refine ⟨(d.chain (liftRows r h b)).chain c.back, ?_⟩
  intro x
  apply inject c.toBij
  rw [turnF]
  change c.f (c.g (r.f (d.f ((turn d.toBij).f x)).1,(d.f ((turn d.toBij).f x)).2)) =
    ((c.f (c.g (r.f (d.f x).1,(d.f x).2))).1,next (c.f (c.g (r.f (d.f x).1,(d.f x).2))).2)
  rw [c.right,c.right,turnF]

#print axioms turnLaws
#print axioms buildAction
#print axioms conjugacy


def isDrop (A : World X) (b : Int) (u : Bij X X) (x : X) :=
  A.wt (u.f x) ≠ A.wt x+b
def drops (A : World X) (b : Int) (u : Bij X X) (m : Int) :=
  num A.toEnum fun x => A.wt x=m ∧ isDrop A b u x

theorem conserve {u : Bij X X} (S : Short A h b u) (m : Int) :
    A.n (m+b) = A.n m - drops A b u m + drops A b u (m+width h b) := by
  unfold World.n drops num
  conv => lhs; rw [changeVar A.toEnum A.toEnum u]
  rw [←totalSub,←totalAdd]
  apply byTerms
  intro x _
  have e := S x
  dsimp only
  unfold ind isDrop
  grind

theorem dropsFinite (A : World X) (u : Bij X X) (b : Int) : finite (drops A b u) := by
  obtain ⟨n,k⟩ := bounded A
  refine ⟨n,fun i h => ?_⟩
  have lower : 0 ≤ drops A b u i := numPos _ _
  have upper : drops A b u i ≤ A.n i := by
    apply totalLE
    intro x
    dsimp only
    unfold ind
    grind
  have := k i h
  omega

theorem dropValue {u : Bij X X} (S : Short A h b u) (pb : 0<b)
    {C : Int → Int} (fin : finite C) (eq : A.n=expand h b C) :
    drops A b u = fun m => C (m - h*b) := by
  have d := widthPos h pb
  apply diffUnique d (dropsFinite _ _ _)
  · obtain ⟨k,v⟩ := fin
    refine ⟨k+((h:Int)*b).natAbs,fun i bound => ?_⟩
    exact v _ (by omega)
  · intro m
    have v := conserve S (m-width h b)
    rw [Int.sub_add_cancel,eq] at v
    have e := difference h b C (m-width h b + b)
    rw [Int.add_sub_cancel] at e
    have y : m-width h b + b + h*b = m-h*b := by
      simp only [width,Int.add_mul,Int.one_mul,Int.mul_assoc];omega
    rw [y,show m-h*b-width h b=m-width h b-h*b by omega] at e
    omega

theorem dropTail {u : Bij X X} (S : Short A h b u) (m : Int) (k : Nat) :
    total (List.range k) (fun j : Nat =>
      A.n (m+(j:Int)*width h b) - A.n (m+(j:Int)*width h b+b)) =
    drops A b u m - drops A b u (m+(k:Int)*width h b) := by
  have q := consecutive (fun j => drops A b u (m+(j:Int)*width h b)) k
  rw [← totalSub] at q
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at q
  rw [←q]
  apply byTerms
  intro j _
  rw [conserve S,Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc]
  omega

theorem centralHit {u : Bij X X} (S : Laws A h b u) (pb : 0<b)
    {x : X} (hx : A.rev x=x) :
    A.wt (run u.f x h) = h*b ∧ isDrop A b u (run u.f x h) := by
  have pair (k : Nat) (lt : k≤2*h+1) :
      A.rev (run u.f x k) = run u.f x (2*h+1-k) := by
    induction k with
    | zero => simp only [ranZero,hx,Nat.sub_zero, (S.2.1 x _).mpr (Nat.mod_self _)]
    | succ k ih =>
      have t := S.2.2 (u.f (run u.f x k))
      rw [u.left,ih (by omega)] at t
      have q : 2*h+1-k=(2*h+1-(k+1))+1 := by omega
      rw [q,ranSucc] at t
      exact inject u t
  have d := pair h (by omega)
  rw [show 2*h+1-h=h+1 by omega,ranSucc] at d
  have v := congrArg A.wt d
  rw [A.flip] at v
  have mult (k : Nat) : ∃ j : Int, A.wt (run u.f x k) = j*b := by
    induction k with
    | zero => exact ⟨0,by rw [ranZero,A.fixedZero hx,Int.zero_mul]⟩
    | succ k ih =>
      obtain ⟨j,t⟩ := ih
      rcases S.1 (run u.f x k) with p|p
      · exact ⟨j+1,by rw [ranSucc,p,t,Int.add_mul,Int.one_mul]⟩
      · exact ⟨j+1-(2*(h:Int)+1),by rw [ranSucc,p,t,Int.sub_mul,Int.add_mul,Int.one_mul];rfl⟩
  have nd : isDrop A b u (run u.f x h) := by
    intro p
    obtain ⟨j,w⟩ := mult h
    have z : (2*j+1)*b=0 := by simp only [Int.add_mul,Int.one_mul,Int.mul_assoc];omega
    rcases Int.mul_eq_zero.mp z with s|s <;> omega
  have y := (S.1 _).resolve_left nd
  simp only [width,Int.add_mul,Int.one_mul,Int.mul_assoc] at y
  exact ⟨by omega,nd⟩

def power (u : Bij X X) (k : Nat) : Bij X X where
  f x := run u.f x k
  g x := run u.g x k
  left x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ranSucc u.f, Nat.add_comm k 1, runAdd u.g,ranSucc,ranZero,u.left,ih]
  right x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ranSucc u.g, Nat.add_comm k 1, runAdd u.f,ranSucc,ranZero,u.right,ih]

theorem actionCriterion (A : World X) (h : Nat) (b : Int) (pb : 0<b)
    {C : Int → Int} (fin : finite C) (eq : A.n=expand h b C) :
    (∃ u, Laws A h b u) ↔ (∀ m, 0≤C m) ∧ A.s≤C 0 := by
  constructor
  · rintro ⟨u,U⟩
    have v := dropValue U.1 pb fin eq
    constructor
    · intro m
      have n : 0≤ drops A b u (m+h*b) := numPos _ _
      simp only [v,Int.add_sub_cancel] at n
      exact n
    · have y : A.s≤drops A b u (h*b) := by
        unfold drops num
        rw [changeVar A.toEnum A.toEnum (power u h)]
        apply totalLE
        intro x
        change ind (A.rev x=x) ≤ ind (A.wt (run u.f x h)=h*b ∧ isDrop A b u (run u.f x h))
        by_cases e : A.rev x=x
        · rw [yes e,yes (centralHit U pb e)];omega
        · rw [no e];unfold ind;split <;> omega
      simp only [v,Int.sub_self] at y
      exact y
  · exact fun ⟨n,s⟩ => buildAction _ _ _ pb fin eq n s

theorem unrestricted (A : World X) (h : Nat) (b : Int) (pb : 0<b)
    {C : Int → Int} (fin : finite C) (eq : A.n=expand h b C) :
    (∃ u : Bij X X, Short A h b u ∧ (∀ x k, run u.f x k=x ↔ k%(2*h+1)=0)) ↔
    ∀ m, 0≤C m := by
  constructor
  · rintro ⟨u,S,_⟩ m
    have n : 0≤drops A b u (m+h*b) := numPos _ _
    simp only [dropValue S pb fin eq,Int.add_sub_cancel] at n
    exact n
  · intro nn
    have sy := centerSymm A h b pb fin eq
    obtain ⟨N,t⟩ := fin
    let B := centers t sy 0
    let S := slots B h b
    have e : A.n=S.n := by unfold S;rw [slotsHist, show B.n=C from centersHist _ _ _ nn,eq]
    have w : DistEq A.toEnum S.toEnum A.wt S.wt := fun i => congrFun e i
    let u := fit _ _ _ _ w
    exact ⟨turn u, shortTurn (B:=B) u (matchWeight _ _ _ _ w),exactPeriod u⟩

#print axioms dropValue
#print axioms dropTail
#print axioms actionCriterion
#print axioms unrestricted
end
end OPAC.Fibre

