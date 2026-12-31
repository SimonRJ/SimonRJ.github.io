import BitConvert
/-! Bit costs, part 5: one evaluation, and a polynomial bound in the size of the partition and
the number of digits of the half-period. -/
namespace OPAC.Bits
open OPAC.PartitionDP OPAC.Engine OPAC.Crank

theorem pathSymbols (r : Bool) (n d : Nat) (z : Node) : ∀ p∈allPaths r n d z, ∀ x∈p, x∈symbols n := by
  induction d generalizing z with
  | zero => intro p m;unfold allPaths start at m;split at m <;> simp at m;subst m;simp
  | succ d ih =>
    intro p m
    rw [allPaths,List.mem_append] at m
    rcases m with m|m
    · unfold start at m;split at m <;> simp at m;subst m;simp
    · obtain ⟨y,u,v⟩ := List.mem_flatMap.mp m
      unfold block at v;split at v
      · cases v
      · obtain ⟨q,w,rfl⟩ := List.mem_map.mp v
        intro x k
        rcases List.mem_cons.mp k with rfl|k
        · exact u
        · exact ih _ q w x k
theorem fibreSmall {r : Bool} {n i : Nat} {m : Mode} {p : Word} (v : p∈fibre r n i m) :
    ∀ x∈p, x.1≤n ∧ x.2≤n := by
  obtain ⟨y,u,w⟩ := List.mem_flatMap.mp v
  split at w
  · cases w
  · obtain ⟨q,k,rfl⟩ := List.mem_map.mp w
    intro x g
    rcases List.mem_cons.mp g with rfl|g
    · exact (symbol_mem n _ _).mp u
    · exact (symbol_mem n _ _).mp (pathSymbols r n n _ q k x g)
theorem validLength {r : Bool} {n : Nat} (big : 2≤n) {p : Word} (v : valid r n p) : p.length≤n+1 := by
  obtain ⟨x,a,b,rfl⟩ := v
  exact (codec r n x a b big).2.1

/-- One pass over a path. -/
def wordBits (p : Word) : Nat := all p fun x => plus x.1 x.2+1
theorem wordLe {n h : Nat} {p : Word} (l : p.length≤n+1) (g : ∀ x∈p, x.1≤n ∧ x.2≤n) :
    8*wordBits p≤(n+1)*(2*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := allLe p (fun x => plus x.1 x.2+1) (3*small n h) (by
    intro x m
    have k := g x m
    have := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
    have := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
    unfold plus;omega)
  have v := Nat.mul_le_mul_right (3*small n h) l
  have w := Nat.mul_le_mul_left (n+1) (show 8*(3*small n h)≤2*wide n h by omega)
  rw [Nat.mul_left_comm] at w
  unfold wordBits;omega

def readInputBits (r : Bool) (n : Nat) (x : Shape) (t : Table) : Nat :=
  let p := raw r n x
  let z := orientPath r p
  chargeInBits r n x+8*wordBits p+toBits r n z.1.w z.1.mode t z.2.2+4*len z.1.w+2
def writeOutputBits (r : Bool) (n : Nat) (t : Table) (a : Place) : Nat :=
  let c := (rootSum r n a.key.w a.key.mode t).1
  rootSumBits r n a.key.w a.key.mode t+plus a.idx c+1+if a.idx<c then
    let p := (fromIndex r n a.key.w a.key.mode t a.idx).1
    let q := if a.rev then OPAC.RankPath.swap p else p
    fromBits r n a.key.w a.key.mode t a.idx+8*wordBits p+emitBits r n q else 0
/-- Bit cost of `execute`, with the two table builds of its charge. -/
def executeBits (r f : Bool) (h : Nat) (x : Shape) : Nat :=
  let n := x.sum
  let t := (build r n n).1
  let a := (preload r n).1
  let d := (deck a n h).1
  let i := (readInput r n x t).1
  sumBits x+2*buildBits r n n+
    all (keys n) (fun k => len k.1+rootSumBits r n k.1 k.2 t+len (rootSum r n k.1 k.2 t).1)+
    deckBits a n h+readInputBits r n x t+moveBits h d f i+
    (move h d f i).1.elim 1 (writeOutputBits r n t)

theorem histOk (r : Bool) (n : Nat) : Hist n (preload r n).1 := by
  have e := (histogram r n).1
  refine ⟨by rw [e];simp [keys],?_⟩
  intro v m
  unfold preload at m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp u
  have s := partial_ (l:=(symbols n).map fun x => (rootProbe r n k.1 k.2 (build r n n).1 x).1) (q:=cap n) (by
    intro v m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact rootCap r k.2 (tableFine r n n (Nat.le_refl _)) x)
  rwa [List.length_map,symSize,square n] at s
theorem keyFacts (n : Nat) : (keys n).length=n+2 ∧ ∀ k∈keys n, k.1≤n := by
  refine ⟨by simp [keys],?_⟩
  intro k m
  simp only [keys,List.mem_cons,List.mem_map,List.mem_range] at m
  rcases m with rfl|rfl|⟨i,u,rfl⟩ <;> dsimp only <;> omega

/-- Coefficient of the wide width in the bound for either conversion between a diagram and a
place, and for all conversions of the output. -/
def shapeCost (n : Nat) := turnCost n+n*(6*n+4)+4*n+(n+1)*(3*n+1)+20
theorem inputLe {n h : Nat} (r : Bool) (big : 2≤n) {x : Shape} (v : IsPart x) (s : x.sum=n) :
    readInputBits r n x (build r n n).1≤
      ((n+1)*(2*levelCost n (states n))+shapeCost n)*wide n h := by
  have w := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have va : valid r n (raw r n x) := ⟨x,v,s,rfl⟩
  have l := validLength big va
  have mem : (orientPath r (raw r n x)).2.2∈fibre r n (orientPath r (raw r n x)).1.w (orientPath r (raw r n x)).1.mode := by
    obtain ⟨ne,_⟩ := codec r n x v s big
    generalize e : raw r n x=p at *
    cases p with
    | nil => exact (ne rfl).elim
    | cons y p => exact oriented r n y.1 y.2 p ⟨x,v,s,e⟩ big
  have g := fibreSmall mem
  have l' := validLength big (validFibre _ mem)
  have k := smallKey mem
  -- the raw path is the oriented path or its reflection
  have g' : ∀ y∈raw r n x, y.1≤n ∧ y.2≤n := by
    have e := restoreWord r (raw r n x)
    intro y m
    rw [←e] at m
    unfold reflectWord at m
    split at m
    · obtain ⟨z,o,rfl⟩ := List.mem_map.mp m
      have := g z o;exact ⟨this.2,this.1⟩
    · exact g y m
  have a := wordLe (h:=h) l g'
  have b := toLe (h:=h) r (Nat.le_trans k (by omega)) (orientPath r (raw r n x)).1.mode (tableFine r n n (Nat.le_refl _)) _ l' g
  rw [tableLength] at b
  have kw := tiny (n:=n) (h:=h) (x:=(orientPath r (raw r n x)).1.w) (by omega)
  have c : chargeInBits r n x≤(turnCost n+n*(6*n+4)+7)*wide n h := by
    unfold chargeInBits
    split
    · have u := readRankLe (h:=h) (partLow v (Nat.le_of_eq s)) n
      have z : (turnCost n+n*(6*n+4)+7)*wide n h=n*((2*n+1)*wide n h)+(22*n+37+n*(6*n+4))*wide n h := by
        unfold turnCost;grind
      have z' : wide n h≤(22*n+37+n*(6*n+4))*wide n h := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · obtain ⟨o,_,q⟩ := Data.encodeSpec v (by omega)
      have u := splitBitsLe (h:=h) v (Nat.le_of_eq s)
      have u' := fieldLe (h:=h) (n:=n) o (by omega)
      have z : (turnCost n+n*(6*n+4)+7)*wide n h=turnCost n*wide n h+(n*(6*n+4)+7)*wide n h := by grind
      omega
  unfold readInputBits
  dsimp only
  have z : ((n+1)*(2*levelCost n (states n))+shapeCost n)*wide n h=
      (n+1)*(levelCost n (states n)*(2*wide n h))+(turnCost n+n*(6*n+4)+7)*wide n h+
        (n+1)*(2*wide n h)+((n+1)*(3*n+1)+2*n+11)*wide n h := by unfold shapeCost;grind
  have z' : wide n h≤((n+1)*(3*n+1)+2*n+11)*wide n h := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem emitLe {n h : Nat} (r : Bool) (big : 2≤n) {q : Word} (v : valid r n q)
    (g : ∀ x∈q, x.1≤n ∧ x.2≤n) : emitBits r n q≤(turnCost n+n*(6*n+4)+7+(n+1)*(3*n+1))*wide n h := by
  have w := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have l := validLength big v
  obtain ⟨x,a,s,e⟩ := v
  have c := (codec r n x a s big).2.2.1
  rw [e] at c
  unfold emitBits
  cases r with
  | true =>
    simp only [ite_true]
    have d : Low n (OPAC.RankPath.decode q) := by
      have : OPAC.RankPath.decode q=x := c
      rw [this];exact partLow a (Nat.le_of_eq s)
    have u := emitRankLe (h:=h) q d g
    have t := Nat.mul_le_mul_right ((3*n+1)*wide n h) l
    have z : (turnCost n+n*(6*n+4)+7+(n+1)*(3*n+1))*wide n h=(n+1)*((3*n+1)*wide n h)+
        (turnCost n+n*(6*n+4)+7)*wide n h := by grind
    have z' : wide n h≤(turnCost n+n*(6*n+4)+7)*wide n h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have zz : (turnCost n+n*(6*n+4)+7+(n+1)*(3*n+1))*wide n h=turnCost n*wide n h+
        (n*(6*n+4)+7)*wide n h+(n+1)*(3*n+1)*wide n h := by grind
    cases q with
    | nil =>
      have z' : wide n h≤(n*(6*n+4)+7)*wide n h := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only;omega
    | cons y q =>
      obtain ⟨b,d⟩ := y
      dsimp only
      obtain ⟨o,u,k⟩ := Data.encodeSpec a (by omega)
      have t : OPAC.CrankPath.restore n (OPAC.CrankPath.frameOf b d q)=Data.encode x := by
        have f := OPAC.Engine.frameEq o e
        rw [←f,←s,←k,OPAC.CrankPath.dataBack _ o]
      rw [t]
      have p1 := joinBitsLe (h:=h) (n:=n) o (by omega)
      have p2 := fieldLe (h:=h) (n:=n) o (by omega)
      omega

theorem outputLe {n h : Nat} (r : Bool) (big : 2≤n) (a : Place) (b : 2*len a.idx≤wide n h)
    (kb : a.key.w≤n+h+2) : writeOutputBits r n (build r n n).1 a≤
      ((n+1)*(2*levelCost n (states n))+2*rowCost n (states n)+shapeCost n)*wide n h := by
  have w := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have fine := tableFine r n n (Nat.le_refl _)
  have a1 := rootSumLe (h:=h) r kb a.key.mode fine
  rw [tableLength] at a1
  obtain ⟨m,_⟩ := countRoots r n a.key.w a.key.mode
  have lc : 2*len (rootSum r n a.key.w a.key.mode (build r n n).1).1≤wide n h := by
    have s := partial_ (l:=(symbols n).map fun x => (rootProbe r n a.key.w a.key.mode (build r n n).1 x).1) (q:=cap n) (by
      intro v m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact rootCap r _ fine x)
    rw [List.length_map,symSize,square n] at s
    exact manyLen (Nat.le_refl _) s
  have z : ((n+1)*(2*levelCost n (states n))+2*rowCost n (states n)+shapeCost n)*wide n h=
      (n+1)*(levelCost n (states n)*(2*wide n h))+rowCost n (states n)*(2*wide n h)+
        (turnCost n+n*(6*n+4)+7+(n+1)*(3*n+1))*wide n h+(n+1)*(2*wide n h)+(2*n+11)*wide n h := by
    unfold shapeCost;grind
  have z' : (2*n+11)*wide n h=2*(n*wide n h)+11*wide n h := by grind
  unfold writeOutputBits
  dsimp only
  split
  · rename_i i
    rw [m] at i
    have fr := fromLe (h:=h) r kb a.key.mode fine b
    rw [tableLength] at fr
    obtain ⟨e,_⟩ := roundTrip r n a.key.w a.key.mode a.idx i
    generalize (fromIndex r n a.key.w a.key.mode (build r n n).1 a.idx).1=p at *
    have mem := List.mem_of_getElem? e
    have va := validFibre a.key mem
    have g := fibreSmall mem
    have wo := wordLe (h:=h) (validLength big va) g
    have em := emitLe (h:=h) r big (q:=if a.rev then OPAC.RankPath.swap p else p) (by
      split
      · exact flipValid va big
      · exact va) (by
      split
      · intro y m
        obtain ⟨z,o,rfl⟩ := List.mem_map.mp m
        have := g z o;exact ⟨this.2,this.1⟩
      · exact g)
    unfold plus;omega
  · unfold plus;omega

/-- The sum of the component bounds, in units of the wide width. -/
def unitCost (n : Nat) := 4*(states n+n*(states n*bitCost n))+(n+2)*(2*rowCost n (states n)+1)+
  (2*n+3)*(3*((2*n+1)*(4*n+24))+n+111)+2*((n+1)*(2*levelCost n (states n))+shapeCost n)+
  2*rowCost n (states n)+(4*n+9)*28+4*n+60
theorem unitPower {n : Nat} (big : 2≤n) : unitCost n≤36*(n+1)^11 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  have e : 36*(m+2+1)^11=unitCost (m+2)+(1976759+6741224*m+10279566*m^2+9249586*m^3+5443494*m^4+2190582*m^5+610770*m^6+116562*m^7+14580*m^8+1080*m^9+36*m^10) := by
    unfold unitCost shapeCost turnCost rowCost levelCost bitCost states
    grind
  omega

theorem inputSum {n h : Nat} {x : Shape} (l : Low n x) (s : x.sum≤n) : sumBits x≤(n+1)*wide n h := by
  have w := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := sumLe (l:=x) (w:=wide n h) (by
    intro k _
    have : (x.drop k).sum≤x.sum := by
      have e := congrArg List.sum (List.take_append_drop k x)
      rw [List.sum_append] at e;omega
    have := tiny (n:=n) (h:=h) (x:=(x.drop k).sum) (by omega)
    omega) (by
    intro v m
    have := tiny (n:=n) (h:=h) (x:=v) (by have := l.2 v m;omega)
    omega)
  have v := Nat.mul_le_mul_right (wide n h) l.1
  rw [Nat.succ_mul];omega

/-- Bit cost of one ordered evaluation in either direction, for any half-period and any
partition, whether or not a slot is found. -/
theorem executeLe (r f : Bool) (h : Nat) (x : Shape) (v : IsPart x) (big : 2≤x.sum) :
    executeBits r f h x+(3*x.sum+57)*wide x.sum h≤unitCost x.sum*wide x.sum h := by
  generalize s : x.sum=n at *
  have w := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have a1 := inputSum (h:=h) (partLow v (Nat.le_of_eq s)) (Nat.le_of_eq s)
  have a2 := buildLe (h:=h) r n (Nat.le_refl _)
  have fine := tableFine r n n (Nat.le_refl _)
  have a3 := allLe (keys n) (fun k => len k.1+rootSumBits r n k.1 k.2 (build r n n).1+
      len (rootSum r n k.1 k.2 (build r n n).1).1) ((2*rowCost n (states n)+1)*wide n h) (by
    intro k m
    have b := (keyFacts n).2 k m
    have c := rootSumLe (h:=h) r (i:=k.1) (by omega) k.2 fine
    rw [tableLength] at c
    have d := tiny (n:=n) (h:=h) (x:=k.1) (by omega)
    have t := partial_ (l:=(symbols n).map fun x => (rootProbe r n k.1 k.2 (build r n n).1 x).1) (q:=cap n) (by
      intro v m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact rootCap r k.2 fine x)
    rw [List.length_map,symSize,square n] at t
    have e : 2*len (rootSum r n k.1 k.2 (build r n n).1).1≤wide n h := manyLen (Nat.le_refl _) t
    have z : (2*rowCost n (states n)+1)*wide n h=rowCost n (states n)*(2*wide n h)+wide n h := by grind
    omega)
  rw [(keyFacts n).1] at a3
  have hist := histOk r n
  have a4 := deckLe (h:=h) hist
  have a5 := inputLe (h:=h) r big v s
  have place := (readBound r n x v s big).1
  have rows := deckRows hist h
  have size : (deck (preload r n).1 n h).1.length=2*(2*n+3) := (built _ n h hist.1).1
  have count := (countRoots r n (readInput r n x (build r n n).1).1.key.w (readInput r n x (build r n n).1).1.key.mode).1
  have key : (readInput r n x (build r n n).1).1.key.w≤n := smallKey (List.getElem_mem place)
  have idx : (readInput r n x (build r n n).1).1.idx≤(n+2)*((n+1)*(n+1)+1)*cap n := by
    have t := partial_ (l:=(symbols n).map fun y => (rootProbe r n (readInput r n x (build r n n).1).1.key.w
        (readInput r n x (build r n n).1).1.key.mode (build r n n).1 y).1) (q:=cap n) (by
      intro v m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact rootCap r _ fine x)
    rw [List.length_map,symSize,square n] at t
    have t' : (PartitionDP.fibre r n (readInput r n x (build r n n).1).1.key.w
        (readInput r n x (build r n n).1).1.key.mode).length≤(n+1)*(n+1)*cap n := by
      rw [←count];exact t
    have z : (n+2)*((n+1)*(n+1)+1)*cap n=(n+1)*(n+1)*cap n+((n+1)*((n+1)*(n+1))+n+2)*cap n := by grind
    omega
  obtain ⟨a6,out⟩ := moveLe (h:=h) rows (by rw [size];omega) f key idx
  rw [size] at a6
  have a7 : (move h (deck (preload r n).1 n h).1 f (readInput r n x (build r n n).1).1).1.elim 1
      (writeOutputBits r n (build r n n).1)≤
      ((n+1)*(2*levelCost n (states n))+2*rowCost n (states n)+shapeCost n)*wide n h := by
    have z : wide n h≤((n+1)*(2*levelCost n (states n))+2*rowCost n (states n)+shapeCost n)*wide n h :=
      Nat.le_mul_of_pos_left _ (by unfold shapeCost;omega)
    cases e : (move h (deck (preload r n).1 n h).1 f (readInput r n x (build r n n).1).1).1 with
    | none => simp only [Option.elim];omega
    | some y => simp only [Option.elim];exact outputLe r big y (out y e).2 (out y e).1
  have z : unitCost n*wide n h=2*((states n+n*(states n*bitCost n))*(2*wide n h))+
      (n+2)*((2*rowCost n (states n)+1)*wide n h)+
      (2*n+3)*((3*((2*n+1)*(4*n+24))+n+111)*wide n h)+
      ((n+1)*(2*levelCost n (states n))+shapeCost n)*wide n h+
      ((n+1)*(2*levelCost n (states n))+2*rowCost n (states n)+shapeCost n)*wide n h+
      (2*(2*n+3)+3)*(28*wide n h)+(n+1)*wide n h+(3*n+59)*wide n h := by unfold unitCost;grind
  have z' : (3*n+59)*wide n h=(3*n+57)*wide n h+2*wide n h := by grind
  unfold executeBits
  rw [s]
  dsimp only
  omega

/-! The dispatched evaluator. -/
def agreeBits : Shape → Shape → Nat
  | a::x,b::y => plus a b+1+if a=b then agreeBits x y else 0
  | _,_ => 1
def seekBits (x : Shape) : List Shape → Nat
  | a::b::l => agreeBits a x+1+if (agree a x).1 then all b (fun v => 2*len v+1) else seekBits x (b::l)
  | _ => 1
def dispatchBits (r f : Bool) (h : Nat) (x : Shape) : Nat :=
  let n := x.sum
  sumBits x+8*(len n+len h+4)+if initial r h n then
    2*all (circuit f n) (fun y => all y fun v => 2*len v+1)+seekBits x (circuit f n) else executeBits r f h x
theorem tableBits : ∀ n∈[4,5,6], ∀ x∈parts n, ∀ f : Bool,
    2*all (circuit f n) (fun y => all y fun v => 2*len v+1)+seekBits x (circuit f n)≤1000 := by
  decide +kernel

/-- Polynomial bit bound for either direction of the evaluator used at the progressions:
`36 (N+1)^11 (2N+L+16)^2` with `L` the number of binary digits of the half-period. -/
theorem dispatchLe (r f : Bool) (h : Nat) (x : Shape) (v : IsPart x) (big : 2≤x.sum) :
    dispatchBits r f h x≤36*(x.sum+1)^11*(2*x.sum+len h+16)^2 := by
  have p := unitPower big
  have q := Nat.mul_le_mul_right (wide x.sum h) p
  have e : (2*x.sum+len h+16)^2=wide x.sum h := Nat.pow_two _
  rw [e]
  refine Nat.le_trans ?_ q
  have w := wideRoom x.sum h
  have : 16≤small x.sum h := by unfold small;omega
  have a := inputSum (h:=h) (partLow v (Nat.le_refl _)) (Nat.le_refl _)
  have l1 := tiny (n:=x.sum) (h:=h) (x:=x.sum) (by omega)
  have l2 := mixSum (n:=x.sum) (h:=h) (x:=h) (by omega)
  have b := executeLe r f h x v big
  have z : (3*x.sum+57)*wide x.sum h=(x.sum+1)*wide x.sum h+(2*x.sum+56)*wide x.sum h := by grind
  have z' : 56*wide x.sum h≤(2*x.sum+56)*wide x.sum h := Nat.mul_le_mul_right _ (by omega)
  unfold dispatchBits
  dsimp only
  split
  · rename_i i
    have t := tableBits x.sum (by simp [initial] at i;simp;omega) x ((Port.partsEq _ _).mpr ⟨v,rfl⟩) f
    omega
  · omega
#print axioms executeLe
#print axioms dispatchLe
end OPAC.Bits
