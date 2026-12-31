import DissectProducts
namespace OPAC.Dissect
noncomputable section
open Classical Lattice
set_option maxHeartbeats 0
set_option maxRecDepth 50000
variable {X Y : Type}

theorem relabel (f : X → Int) (u : Y → X) (v : X → Y)
    (left : ∀ y, v (u y)=y) (hit : ∀ x, f x≠0 → u (v x)=x) (fin : finite f) :
    finite (f ∘ u) ∧ evalZ f=evalZ (f ∘ u) := by
  let l := Pick.unique fin.choose
  have h (y : Y) (a : f (u y) ≠ 0) : u y ∈ l := (Pick.memUnique _ _).mpr (fin.choose_spec _ a)
  refine ⟨inList l _ _ v left h,?_⟩
  exact (evaluate f l (Pick.noRepeat _) (fun x hx =>
    (Pick.memUnique _ _).mpr (fin.choose_spec _ hx))).symm.trans
    (pull l (Pick.noRepeat _) f u v left h (fun x _ => hit x))

theorem addEval (f g : X → Int) (hf : finite f) (hg : finite g) :
    evalZ f+evalZ g = evalZ (fun x => f x+g x) := by
  simpa using (evalLinear 1 1 f g hf hg).symm

theorem finiteAdd (f g : X → Int) (hf : finite f) (hg : finite g) :
    finite (fun x => f x+g x) := by
  refine ⟨hf.choose++hg.choose,?_⟩
  intro x h
  dsimp only at h
  by_cases a : f x=0
  · exact List.mem_append.mpr (.inr (hg.choose_spec x (by omega)))
  exact List.mem_append.mpr (.inl (hf.choose_spec x a))

theorem splitEval (f : X → Int) (P : X → Prop) (hf : finite f) :
    evalZ f = evalZ (fun x => if P x then f x else 0) +
              evalZ (fun x => if P x then 0 else f x) := by
  have h : finite (fun x => if P x then f x else 0) := by
    apply Small.sub hf;intro x a;dsimp only at a;split at a <;> omega
  have g : finite (fun x => if P x then 0 else f x) := by
    apply Small.sub hf;intro x a;dsimp only at a;split at a <;> omega
  rw [addEval _ _ h g];apply extEval;intro x;split <;> omega

theorem convPlus (a b c : Series) : conv a (plusS b c) = plusS (conv a b) (conv a c) := by
  funext N
  simp only [conv,plusS,Int.mul_add]
  simpa using linear 1 1
   (fun i : Nat => a i * b (N-i)) (fun i : Nat => a i * c (N-i)) (List.range (N.toNat+1))

abbrev Triple := Int × Pair
def lhsTerm (p h N : Int) (b : Bool) (x : Triple) :=
  atN N (jWeight p h x.1 + axisWeight p h b x.2) (sigma x.1 * axisCoeff x.2)
def rhsTerm (p h N : Int) (x : Triple) :=
  atN N (jWeight p (residual p h) x.1+p*p*D x.2.1 x.2.2) (sigma x.1*axisCoeff x.2)

theorem lhsFact (p h N : Int) (hp : admissible p h) (b : Bool) :
    finite (lhsTerm p h N b) ∧
    conv (jacobi p h) (gen (fun _ => True) (axisWeight p h b) axisCoeff) N =
     evalZ (lhsTerm p h N b) := by
  have w := jProperWide p h (by unfold admissible at hp;omega)
  have v := axisProper p h hp b
  constructor
  · have e := properAdd w v
    simp only [and_self] at e
    exact trueFinite (fun x : Triple => sigma x.1 * axisCoeff x.2) N e
  rw [jacAsGen,genConv _ _ _ _ _ _ w v]
  unfold gen;apply extEval;intro x;simp [lhsTerm]

theorem squareSeries (p : Int) :
    eulerSquare (p*p)=gen (fun _ : Pair => True) (fun x => p*p*D x.1 x.2) axisCoeff := by
  funext N;apply extEval;rintro ⟨a,b⟩
  simp [atN,axisCoeff,show D a b=pent a+pent b by unfold D pent;grind]

theorem rhsFact (p h N : Int) (hp : admissible p h) :
    finite (rhsTerm p h N) ∧
    conv (jacobi p (residual p h)) (eulerSquare (p*p)) N =
    evalZ (rhsTerm p h N) := by
  have w := jProperWide p (residual p h) (by unfold admissible at hp;unfold residual;split <;> omega)
  have a := pentProper p (by unfold admissible at hp;omega)
  have v : properS (fun _ : Pair => True) (fun x => p*p*D x.1 x.2) := by
    have eq (x : Pair) : p*p*D x.1 x.2=p*p*pent x.1+p*p*pent x.2 := by
      unfold D pent;grind
    simpa only [eq,and_self] using properAdd a a
  constructor
  · have e := properAdd w v
    simp only [and_self] at e
    exact trueFinite (fun x : Triple => sigma x.1 * axisCoeff x.2) N e
  rw [jacAsGen,squareSeries,genConv _ _ _ _ _ _ w v]
  unfold gen;apply extEval;intro x;simp [rhsTerm]

-- The common parameters are the total power i, first Euler variable a,
-- and the left quintuple index m. At odd i negate and shift m on side 1.
def leftIndex (b : Bool) (i m : Int) := if b && i%2≠0 then i/2-m else m
def param (b : Bool) (x : Triple) : Triple :=
  let m := leftIndex b x.1 x.2.2
  (x.1-power m b,x.2.1,m)
def unparam (b : Bool) (x : Triple) : Triple :=
  let i := x.1+power x.2.2 b
  (i,x.2.1,leftIndex b i x.2.2)
theorem paramInv (b : Bool) (x : Triple) :
   unparam b (param b x)=x ∧ param b (unparam b x)=x := by
  rcases x with ⟨i,a,m⟩
  cases b <;> simp [param,unparam,leftIndex,power] <;> (repeat' split) <;> omega

def rightIndex (b : Bool) (s m : Int) := if b then s-1-2*m else 2*m-s
def target (p h : Int) (b : Bool) (x : Triple) : Triple :=
  let s := x.1
  (if p<2*h then s+1 else s, x.2.1, rightIndex b s x.2.2)
def untarget (p h : Int) (b : Bool) (x : Triple) : Triple :=
  let s := if p<2*h then x.1-1 else x.1
  (s,x.2.1,if b then (s-1-x.2.2)/2 else (x.2.2+s)/2)
def evenRight (p h : Int) (x : Triple) :=
  (x.2.2 + (if p<2*h then x.1-1 else x.1))%2=0

def rightPart (p h N : Int) (b : Bool) (x : Triple) :=
  if b then (if evenRight p h x then 0 else rhsTerm p h N x)
  else (if evenRight p h x then rhsTerm p h N x else 0)
theorem targetInv (p h N : Int) (b : Bool) (x : Triple) :
    untarget p h b (target p h b x) = x ∧
    (rightPart p h N b x ≠ 0 → target p h b (untarget p h b x) = x) ∧
    rightPart p h N b (target p h b x) = rhsTerm p h N (target p h b x) := by
  rcases x with ⟨i,a,m⟩
  cases b <;> by_cases g : p<2*h <;>
    simp [target,untarget,rightIndex,rightPart,evenRight,g] <;>
    (repeat' apply And.intro) <;> (repeat' split) <;> first | omega | grind

theorem combineEnergy (p h j a m : Int) (b : Bool) :
    jWeight p h (j-power m b) + axisWeight p h b (a,m) =
     p*p*(pent a+(quint m b+T (j-power m b))) + 2*p*h*j + rise p h := by
  simp only [jWeight,axisWeight,quintW];grind

theorem evenTerm (p h N : Int) (b : Bool) (s a m : Int) :
    lhsTerm p h N b (param b (2*s,a,m)) =
    twist p h * rhsTerm p h N (target p h b (s,a,m)) := by
  have x : leftIndex b (2*s) m=m := by simp [leftIndex]
  have w : jWeight p h (2*s-power m b)+axisWeight p h b (a,m) =
      jWeight p (residual p h) (if p<2*h then s+1 else s)+p*p*D a (rightIndex b s m) := by
    rw [combineEnergy,leftEven]
    have t (i j : Int) : D i j=pent i+pent j := by unfold D pent;grind
    rw [t]; unfold rightIndex jWeight residual rise T
    split <;> grind
  have sg : sigma (2*s-power m b)*axisCoeff (a,m) =
      twist p h * (sigma (if p<2*h then s+1 else s) * axisCoeff (a,rightIndex b s m)) := by
    simp only [axisCoeff,sigProduct]
    cases b <;> by_cases g : p<2*h <;> simp [twist,g,rightIndex,power,sigma] <;>
      (repeat' split) <;> omega
  simp only [lhsTerm,param,x,rhsTerm,target,w,sg,atN]
  (repeat' split) <;> grind

theorem oddTerm (p h N s a m : Int) :
    lhsTerm p h N false (param false (2*s+1,a,m)) +
    lhsTerm p h N true (param true (2*s+1,a,m))=0 := by
  have x : leftIndex true (2*s+1) m=s-m := by
    simp [leftIndex];omega
  have y : leftIndex false (2*s+1) m=m := by simp [leftIndex]
  have o := leftOdd m s false
  simp only [Bool.not_false] at o
  simp only [lhsTerm,param,x,y,combineEnergy,o,axisCoeff,sigProduct,atN]
  split
  · simp only [power,sigma,↓reduceIte,Bool.false_eq_true];(repeat' split) <;> omega
  · rfl

theorem halfEval (f : Triple → Int) (fin : finite f) (h : ∀ s a m, f (2*s+1,a,m)=0) :
    evalZ f=evalZ (fun x : Triple => f (2*x.1,x.2)) := by
  let u (x : Triple) : Triple := (2*x.1,x.2)
  let v (x : Triple) : Triple := (x.1/2,x.2)
  exact (relabel f u v (by rintro ⟨s,a,m⟩;simp [u,v])
    (by
      rintro ⟨s,a,m⟩ ne
      have w : 2*(s/2)=s := by
        by_cases b : s%2=0
        · omega
        exact (ne (by simpa [show 2*(s/2)+1=s by omega] using h (s/2) a m)).elim
      simp [u,v,w]) fin).2

theorem quintupleSeries (p h : Int) (hp : admissible p h) :
    conv (jacobi p h) (axisSeries p h) =
      timesS (twist p h) (conv (jacobi p (residual p h)) (eulerSquare (p*p))) := by
  rw [axisGen,convPlus]
  funext N
  have l (b) := lhsFact p h N hp b
  obtain ⟨rfin,eq⟩ := rhsFact p h N hp
  simp only [timesS,plusS,(l false).2,(l true).2,eq]
  have a (b : Bool) := relabel _ (param b) (unparam b) (fun x => (paramInv _ x).1)
      (fun x _ => (paramInv _ x).2) (l b).1
  have fin (b : Bool) : finite (rightPart p h N b) := by
    apply Small.sub rfin
    intro x e;cases b <;> simp [rightPart] at e <;> grind
  have t (b : Bool) := relabel _ (target p h b) (untarget p h b)
     (fun x => (targetInv p h N b x).1) (fun x => (targetInv p h N b x).2.1) (fin b)
  have sp : evalZ (rhsTerm p h N) =
    evalZ (rightPart p h N false) + evalZ (rightPart p h N true) := by
    unfold rightPart
    simpa only [Bool.false_eq_true,↓reduceIte] using
      splitEval _ (evenRight p h) rfin
  rw [(a false).2,(a true).2, addEval _ _ (a false).1 (a true).1,halfEval _
    (finiteAdd _ _ (a false).1 (a true).1) (oddTerm p h N),sp,(t false).2,(t true).2,Int.mul_add,
    ←evalLinear _ _ _ _ (t false).1 (t true).1]
  apply extEval
  rintro ⟨s,a,m⟩
  simp only [Function.comp_apply,evenTerm,(targetInv p h N false (s,a,m)).2.2,
     (targetInv p h N true (s,a,m)).2.2]

#print axioms quintupleSeries
