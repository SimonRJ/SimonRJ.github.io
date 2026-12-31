import BitPaths
/-! Bit costs, part 3: the block deck and one move of a slot. -/
namespace OPAC.Bits
open OPAC.PartitionDP OPAC.Engine

def ilen (x : Int) : Nat := len x.natAbs
/-- Read entry `j` of a list, counting down the index. -/
def fetchBits (a : List Nat) (j : Nat) : Nat := all a (fun v => plus j 1+len v+1)+len (Engine.get a j)+1
/-- The histogram has `n+2` entries, each at most `(n+1)^2 cap n`. -/
def Hist (n : Nat) (a : List Nat) := a.length=n+2 ∧ ∀ v∈a, v≤(n+1)*(n+1)*cap n
theorem getCap {n : Nat} {a : List Nat} (f : Hist n a) (j : Nat) : Engine.get a j≤(n+1)*(n+1)*cap n := by
  unfold Engine.get
  cases e : a[j]? with
  | none => simp
  | some v => simpa using f.2 v (List.mem_of_getElem? e)
theorem fetchLe {n h : Nat} {a : List Nat} (f : Hist n a) {j : Nat} (b : len j≤small n h) :
    fetchBits a j≤(n+3)*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := allLe a (fun v => plus j 1+len v+1) (wide n h) (by
    intro v m
    have := manyLen (h:=h) (Nat.le_refl _) (f.2 v m)
    have := tiny (n:=n) (h:=h) (x:=1) (by omega)
    unfold plus;omega)
  rw [f.1] at u
  have := manyLen (h:=h) (Nat.le_refl _) (getCap f j)
  unfold fetchBits
  rw [show n+3=n+2+1 by omega,Nat.succ_mul];omega

def massBits (a : List Nat) (i : Int) : Nat :=
  ilen i+1+if i=0 then fetchBits a 0+fetchBits a 1+2*len (Engine.get a 1)+plus (Engine.get a 0) (2*Engine.get a 1)+len (Engine.get a 0+2*Engine.get a 1)
  else plus i.natAbs 1+fetchBits a (i.natAbs+1)+len (Engine.get a (i.natAbs+1))
/-- Numbers formed from counts by the deck: at most `4096 (n+1)^4 cap n`. -/
def big (n : Nat) := 4096*((n+1)*(n+1)*((n+1)*(n+1)))*cap n
theorem bigOf {n x k : Nat} (b : x≤k*((n+1)*(n+1)*((n+1)*(n+1))*cap n)) (c : k≤4096) : x≤big n := by
  unfold big;rw [Nat.mul_assoc];exact Nat.le_trans b (Nat.mul_le_mul_right _ c)
theorem countBig {n x : Nat} (b : x≤(n+1)*(n+1)*cap n) :
    x≤(n+1)*(n+1)*((n+1)*(n+1))*cap n := Nat.le_trans b (Nat.mul_le_mul_right _ (quads n))
theorem massSize {n : Nat} {a : List Nat} (f : Hist n a) (i : Int) :
    0≤mass a i ∧ (mass a i).natAbs≤3*((n+1)*(n+1)*cap n) := by
  have u := getCap f 0
  have v := getCap f 1
  have w := getCap f (i.natAbs+1)
  unfold mass;split <;> omega
theorem massLe {n h : Nat} {a : List Nat} (f : Hist n a) {i : Int}
    (b : len (i.natAbs+1)≤small n h) : massBits a i≤(2*n+9)*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := manyLen (h:=h) (Nat.le_refl _) (getCap f 0)
  have v := manyLen (h:=h) (Nat.le_refl _) (getCap f 1)
  have w := manyLen (h:=h) (Nat.le_refl _) (getCap f (i.natAbs+1))
  have f0 := fetchLe (h:=h) f (j:=0) (tiny (by omega))
  have f1 := fetchLe (h:=h) f (j:=1) (tiny (by omega))
  have f2 := fetchLe (h:=h) f b
  have g := lenLe (show i.natAbs≤i.natAbs+1 by omega)
  have o := tiny (n:=n) (h:=h) (x:=1) (by omega)
  have g0 := countBig (getCap f 0)
  have g1 := countBig (getCap f 1)
  have s := countLen (h:=h) (bigOf (n:=n) (x:=get a 0+2*Engine.get a 1) (k:=3) (by omega) (by decide))
  have s' := countLen (h:=h) (bigOf (n:=n) (x:=2*Engine.get a 1) (k:=2) (by omega) (by decide))
  have k : (2*n+9)*wide n h=2*((n+3)*wide n h)+3*wide n h := by grind
  unfold massBits ilen plus
  split <;> omega

/-- A probe of the coefficient recurrence. -/
def coeffBits (a : List Nat) (h : Nat) : Nat → Int → Nat
  | 0,_ => 1
  | k+1,i =>
    let v := (coeff (mass a) h k (i-(2*(h:Int)+1))).1
    4*(ilen i+len (2*h+1))+4*(ilen (i-h)+1)+massBits a (i-h)+massBits a (i-h-1)+
      ilen (mass a (i-h))+ilen (mass a (i-h-1))+ilen (mass a (i-h)-mass a (i-h-1))+ilen v+
      coeffBits a h k (i-(2*(h:Int)+1))
theorem coeffSize {n : Nat} {a : List Nat} (f : Hist n a) (h k : Nat) (i : Int) :
    (coeff (mass a) h k i).1.natAbs≤k*(3*((n+1)*(n+1)*cap n)) := by
  induction k generalizing i with
  | zero => simp [coeff]
  | succ k ih =>
    have u := ih (i-(2*(h:Int)+1))
    have v := massSize f (i-h)
    have w := massSize f (i-h-1)
    simp only [coeff,Nat.succ_mul k];omega
theorem coeffRoom {n : Nat} {a : List Nat} (f : Hist n a) (h : Nat) {k : Nat} (s : k≤2*n+1) (i : Int) :
    (coeff (mass a) h k i).1.natAbs≤6*((n+1)*(n+1)*((n+1)*(n+1))*cap n) := by
  refine Nat.le_trans (coeffSize f h k i) ?_
  have g : n+1≤(n+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
  have u := Nat.mul_le_mul_right ((n+1)*(n+1)*cap n) (show k≤2*((n+1)*(n+1)) by omega)
  have e : (n+1)*(n+1)*((n+1)*(n+1))*cap n=(n+1)*(n+1)*((n+1)*(n+1)*cap n) := by grind
  rw [e]
  rw [Nat.mul_assoc 2] at u
  rw [Nat.mul_left_comm k]
  omega
theorem indexLen {n h k : Nat} {i : Int} (b : i.natAbs+(2*h+1)*k≤n+4+(2*h+1)*(2*n+1)) :
    len (i.natAbs+h+2)≤small n h := mixed (by
  rw [show (h+1)*(16*(n+1))=16*(h*n)+16*h+16*n+16 by grind]
  rw [show (2*h+1)*(2*n+1)=4*(h*n)+2*h+2*n+1 by grind] at b
  have := Nat.zero_le ((2*h+1)*k)
  omega)
theorem coeffLe {n h : Nat} {a : List Nat} (f : Hist n a) (k : Nat) (s : k≤2*n+1) {i : Int}
    (b : i.natAbs+(2*h+1)*k≤n+4+(2*h+1)*(2*n+1)) :
    coeffBits a h k i≤1+k*((4*n+24)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction k generalizing i with
  | zero => simp [coeffBits]
  | succ k ih =>
    have b' : (i-(2*(h:Int)+1)).natAbs+(2*h+1)*k≤n+4+(2*h+1)*(2*n+1) := by
      rw [Nat.mul_succ] at b;omega
    have e := ih (by omega) b'
    have q := indexLen b
    have l1 := lenLe (show i.natAbs≤i.natAbs+h+2 by omega)
    have l2 := lenLe (show (i-h).natAbs≤i.natAbs+h+2 by omega)
    have l3 := lenLe (show (i-h).natAbs+1≤i.natAbs+h+2 by omega)
    have l4 := lenLe (show (i-h-1).natAbs+1≤i.natAbs+h+2 by omega)
    have l5 := mixSum (n:=n) (h:=h) (x:=2*h+1) (by omega)
    have m1 := massLe (h:=h) f (i:=i-h) (by omega)
    have m2 := massLe (h:=h) f (i:=i-h-1) (by omega)
    have s1 := massSize f (i-h)
    have s2 := massSize f (i-h-1)
    have c := countBig (Nat.le_refl ((n+1)*(n+1)*cap n))
    have t1 := countLen (h:=h) (bigOf (n:=n) (x:=(mass a (i-h)).natAbs) (k:=3) (by omega) (by decide))
    have t2 := countLen (h:=h) (bigOf (n:=n) (x:=(mass a (i-h-1)).natAbs) (k:=3) (by omega) (by decide))
    have t3 := countLen (h:=h) (bigOf (n:=n) (x:=(mass a (i-h)-mass a (i-h-1)).natAbs) (k:=3) (by omega) (by decide))
    have cs := coeffSize f h k (i-(2*(h:Int)+1))
    have t4 := countLen (h:=h) (bigOf (n:=n) (x:=(coeff (mass a) h k (i-(2*(h:Int)+1))).1.natAbs) (k:=6)
      (coeffRoom f h (by omega) _) (by decide))
    have z : (4*n+24)*wide n h=2*((2*n+9)*wide n h)+6*wide n h := by grind
    rw [Nat.succ_mul k]
    simp only [coeffBits,ilen]
    omega

/-- One row of the deck. After the three coefficients, each number of the row is used in at
most eight linear operations. -/
def makeBits (a : List Nat) (n h : Nat) (i : Int) : Nat :=
  let B := fun j => if Int.natAbs j ≤ n then (coeff (mass a) h (2*n+1) j).1 else 0
  let q := fun j => 4*ilen j+4*len n+1+if Int.natAbs j ≤ n then coeffBits a h (2*n+1) j else 0
  let s := Engine.get a 0
  let l := (make a n h i).1
  q i+q (i-1)+q (i+1)+fetchBits a 0+
    8*(len s+ilen (B i)+ilen (B (i-1))+ilen (B (i+1)))+
    all l (fun b => 8*(ilen b.i+len b.count+len b.fixed+1))+
    8*len (2*((n+1)*(n+1)*cap n)+4*((B i).natAbs+(B (i-1)).natAbs+(B (i+1)).natAbs)+4)

theorem rowSize {n : Nat} {a : List Nat} (f : Hist n a) (h : Nat) (i : Int) :
    ∀ b∈(make a n h i).1, b.i=i ∧
      b.count≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n) ∧ b.fixed≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n) := by
  have R : ∀ j : Int, (if Int.natAbs j≤n then coeff (mass a) h (2*n+1) j else (0,0)).1.natAbs≤
      6*((n+1)*(n+1)*((n+1)*(n+1))*cap n) := by
    intro j;split
    · exact coeffRoom f h (by omega) j
    · simp
  have s := countBig (getCap f 0)
  have x := R i
  have y := R (i-1)
  have z := R (i+1)
  have p : 1≤(n+1)*(n+1)*((n+1)*(n+1))*cap n := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))) (capPos n)
  intro b m
  simp only [make,List.mem_cons,List.not_mem_nil,or_false] at m
  generalize (if Int.natAbs i≤n then coeff (mass a) h (2*n+1) i else (0,0)).1=X at *
  generalize (if Int.natAbs (i-1)≤n then coeff (mass a) h (2*n+1) (i-1) else (0,0)).1=Y at *
  generalize (if Int.natAbs (i+1)≤n then coeff (mass a) h (2*n+1) (i+1) else (0,0)).1=Z at *
  rcases m with rfl|rfl <;> dsimp only <;> refine ⟨rfl,?_,?_⟩ <;> (repeat' split) <;> omega

theorem makeLe {n h : Nat} {a : List Nat} (f : Hist n a) {i : Int} (b : i.natAbs≤n+1) :
    makeBits a n h i≤(3*((2*n+1)*(4*n+24))+n+110)*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have Q : ∀ j : Int, j.natAbs≤n+2 → 4*ilen j+4*len n+1+
      (if Int.natAbs j≤n then coeffBits a h (2*n+1) j else 0)≤(2*n+1)*((4*n+24)*wide n h)+2*wide n h := by
    intro j u
    have a1 := tiny (n:=n) (h:=h) (x:=j.natAbs) (by omega)
    have a2 := tiny (n:=n) (h:=h) (x:=n) (by omega)
    have c := coeffLe (h:=h) f (2*n+1) (Nat.le_refl _) (i:=j) (by omega)
    unfold ilen
    split <;> omega
  have R : ∀ j : Int, (if Int.natAbs j≤n then (coeff (mass a) h (2*n+1) j).1 else 0).natAbs≤
      6*((n+1)*(n+1)*((n+1)*(n+1))*cap n) := by
    intro j;split
    · exact coeffRoom f h (by omega) j
    · simp
  have p : 1≤(n+1)*(n+1)*((n+1)*(n+1))*cap n := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))) (capPos n)
  have q0 := Q i (by omega)
  have q1 := Q (i-1) (by omega)
  have q2 := Q (i+1) (by omega)
  have x := R i
  have y := R (i-1)
  have z := R (i+1)
  have lx := countLen (h:=h) (bigOf x (by decide))
  have ly := countLen (h:=h) (bigOf y (by decide))
  have lz := countLen (h:=h) (bigOf z (by decide))
  have s := countBig (getCap f 0)
  have ls := countLen (h:=h) (bigOf (n:=n) (x:=Engine.get a 0) (k:=1) (by omega) (by decide))
  have c := countBig (Nat.le_refl ((n+1)*(n+1)*cap n))
  have lt := countLen (h:=h) (bigOf (n:=n) (k:=100)
    (x:=2*((n+1)*(n+1)*cap n)+4*((if Int.natAbs i≤n then (coeff (mass a) h (2*n+1) i).1 else 0).natAbs+
      (if Int.natAbs (i-1)≤n then (coeff (mass a) h (2*n+1) (i-1)).1 else 0).natAbs+
      (if Int.natAbs (i+1)≤n then (coeff (mass a) h (2*n+1) (i+1)).1 else 0).natAbs)+4) (by omega) (by decide))
  have g := fetchLe (h:=h) f (j:=0) (tiny (by omega))
  have k := allLe (make a n h i).1 (fun b => 8*(ilen b.i+len b.count+len b.fixed+1)) (9*wide n h) (by
    intro b m
    obtain ⟨e,u,v⟩ := rowSize f h i b m
    have := countLen (h:=h) (bigOf u (by decide))
    have := countLen (h:=h) (bigOf v (by decide))
    have := tiny (n:=n) (h:=h) (x:=b.i.natAbs) (by omega)
    unfold ilen;omega)
  have two : (make a n h i).1.length=2 := rfl
  rw [two] at k
  have e : (3*((2*n+1)*(4*n+24))+n+110)*wide n h=
      3*((2*n+1)*((4*n+24)*wide n h))+(n+3)*wide n h+107*wide n h := by grind
  rw [e]
  unfold makeBits
  simp only [ilen] at *
  omega

def deckBits (a : List Nat) (n h : Nat) : Nat :=
  all (List.range (2*n+3)) fun j => 2*plus j n+makeBits a n h ((j:Int)-n-1)
theorem deckLe {n h : Nat} {a : List Nat} (f : Hist n a) :
    deckBits a n h≤(2*n+3)*((3*((2*n+1)*(4*n+24))+n+111)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := allLe (List.range (2*n+3)) (fun j => 2*plus j n+makeBits a n h ((j:Int)-n-1))
    ((3*((2*n+1)*(4*n+24))+n+111)*wide n h) (by
      intro j m
      rw [List.mem_range] at m
      have := makeLe (h:=h) f (i:=(j:Int)-n-1) (by omega)
      have := tiny (n:=n) (h:=h) (x:=j) (by omega)
      have := tiny (n:=n) (h:=h) (x:=n) (by omega)
      have z : (3*((2*n+1)*(4*n+24))+n+111)*wide n h=(3*((2*n+1)*(4*n+24))+n+110)*wide n h+wide n h := by grind
      unfold plus;omega)
  rwa [List.length_range] at u
/-- The rows have centres up to `n+1` and moderate multiplicities. -/
def Rows (n : Nat) (l : List Block) := ∀ b∈l, b.i.natAbs≤n+1 ∧
  b.count≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n) ∧ b.fixed≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n)
theorem deckRows {n : Nat} {a : List Nat} (f : Hist n a) (h : Nat) : Rows n (deck a n h).1 := by
  intro b m
  simp only [deck,List.flatMap_map] at m
  obtain ⟨j,u,v⟩ := List.mem_flatMap.mp m
  rw [List.mem_range] at u
  obtain ⟨e,p,q⟩ := rowSize f h _ b v
  exact ⟨by omega,p,q⟩

/-- Weight of a block in one residue: three linear steps, a division by `2h+1` and the tests. -/
def atBits (h : Nat) (b : Block) (w : Int) : Nat :=
  2*(ilen w+ilen b.i+len h)+2*ilen (w-b.i+h)+times (w-b.i+h).natAbs (2*h+1)+
    6*(ilen ((w-b.i+h)%(2*(h:Int)+1))+len (2*h+1))+2*ilen b.i+2*ilen (atWeight h b w)+4
def blockBits (b : Block) : Nat := ilen b.i+len b.count+len b.fixed+2
def capacityBits (h : Nat) (k : Key) (b : Block) : Nat :=
  atBits h b k.w+ilen (atWeight h b k.w)+3*len k.w+4+4*(len b.count+len b.fixed)+2*ilen b.i+len (capacity h k b)
theorem weightSize (h : Nat) (b : Block) (w : Int) : (atWeight h b w).natAbs≤b.i.natAbs+h+1 := by
  have p : 0<2*(h:Int)+1 := by omega
  have u := Int.emod_nonneg (w-b.i+h) (Int.ne_of_gt p)
  have v := Int.emod_lt_of_pos (w-b.i+h) p
  unfold atWeight;dsimp only
  split
  · omega
  · split <;> omega
theorem atLe {n h : Nat} {b : Block} (f : b.i.natAbs≤n+1) {w : Int} (g : w.natAbs≤n+h+3) :
    atBits h b w≤3*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have p : 0<2*(h:Int)+1 := by omega
  have u := Int.emod_nonneg (w-b.i+h) (Int.ne_of_gt p)
  have v := Int.emod_lt_of_pos (w-b.i+h) p
  have a1 := mixSum (n:=n) (h:=h) (x:=w.natAbs) (by omega)
  have a2 := mixSum (n:=n) (h:=h) (x:=b.i.natAbs) (by omega)
  have a3 := mixSum (n:=n) (h:=h) (x:=h) (by omega)
  have a4 := mixSum (n:=n) (h:=h) (x:=(w-b.i+h).natAbs) (by omega)
  have a5 := mixSum (n:=n) (h:=h) (x:=2*h+1) (by omega)
  have a6 := mixSum (n:=n) (h:=h) (x:=((w-b.i+h)%(2*(h:Int)+1)).natAbs) (by omega)
  have q := weightSize h b w
  have a7 := mixSum (n:=n) (h:=h) (x:=(atWeight h b w).natAbs) (by omega)
  have t : times (w-b.i+h).natAbs (2*h+1)≤wide n h := Nat.mul_le_mul a4 a5
  unfold atBits ilen
  omega
theorem capacityCap (h : Nat) (k : Key) (b : Block) : capacity h k b≤b.count+b.fixed := by
  unfold capacity;repeat' split
  all_goals omega
theorem blockLens {n h : Nat} {b : Block} (f : b.i.natAbs≤n+1 ∧
    b.count≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n) ∧ b.fixed≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n)) :
    2*len b.count≤wide n h ∧ 2*len b.fixed≤wide n h ∧ (∀ k, 2*len (capacity h k b)≤wide n h) ∧
      ilen b.i≤small n h := by
  refine ⟨countLen (bigOf f.2.1 (by decide)),countLen (bigOf f.2.2 (by decide)),fun k => ?_,tiny (by omega)⟩
  have := capacityCap h k b
  exact countLen (bigOf (k:=64) (by omega) (by decide))
theorem capacityLe {n h : Nat} {b : Block} (f : b.i.natAbs≤n+1 ∧
    b.count≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n) ∧ b.fixed≤32*((n+1)*(n+1)*((n+1)*(n+1))*cap n))
    {k : Key} (g : k.w≤n+h+3) : capacityBits h k b≤9*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  obtain ⟨a,c,d,e⟩ := blockLens (h:=h) f
  have d := d k
  have u := atLe (h:=h) f.1 (w:=k.w) (by omega)
  have v := mixSum (n:=n) (h:=h) (x:=k.w) (by omega)
  have q := weightSize h b k.w
  have w := mixSum (n:=n) (h:=h) (x:=(atWeight h b k.w).natAbs) (by omega)
  unfold capacityBits
  simp only [ilen] at *
  omega

def findBits (h : Nat) (k : Key) : List Block → Nat → Nat
  | [],_ => 1
  | b::l,j => blockBits b+capacityBits h k b+2*plus j (capacity h k b)+1+
      if j<capacity h k b then 0 else findBits h k l (j-capacity h k b)
def offsetBits (h : Nat) (k : Key) (i : Int) (bent : Bool) : List Block → Nat
  | [] => 1
  | b::l => blockBits b+ilen i+ilen b.i+2+if i=b.i ∧ bent=b.bent then 0 else
      capacityBits h k b+plus (capacity h k b) (offsetOf h k i bent l).1+offsetBits h k i bent l
theorem findLe {n h : Nat} {l : List Block} (f : Rows n l) {k : Key} (g : k.w≤n+h+3) {j : Nat}
    (b : 2*len j≤wide n h) : findBits h k l j≤(l.length+1)*(14*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction l generalizing j with
  | nil => simp only [findBits,List.length_nil];omega
  | cons x l ih =>
    have u := f x (by simp)
    obtain ⟨a,c,d,e⟩ := blockLens (h:=h) u
    have d := d k
    have v := capacityLe (h:=h) u g
    have w := lenLe (show j-capacity h k x≤j by omega)
    have q := ih (fun y m => f y (by simp [m])) (j:=j-capacity h k x) (by omega)
    simp only [findBits,blockBits,plus,List.length_cons,Nat.succ_mul] at *
    split <;> omega
theorem offsetSum {n h : Nat} {l : List Block} (f : Rows n l) (k : Key) (i : Int) (bent : Bool) :
    (offsetOf h k i bent l).1≤l.length*(64*((n+1)*(n+1)*((n+1)*(n+1))*cap n)) := by
  induction l with
  | nil => simp [offsetOf]
  | cons x l ih =>
    have u := f x (by simp)
    have v := capacityCap h k x
    have q := ih (fun y m => f y (by simp [m]))
    have z := Nat.succ_mul l.length (64*((n+1)*(n+1)*((n+1)*(n+1))*cap n))
    simp only [offsetOf,List.length_cons]
    rw [show l.length+1=l.length.succ from rfl,z]
    split
    · exact Nat.zero_le _
    · dsimp only;omega
/-- One more factor `n+1`, for sums over all blocks. -/
def huge (n : Nat) := (n+1)*((n+1)*(n+1)*((n+1)*(n+1))*cap n)
theorem hugeLen {n h x : Nat} (b : x≤4096*huge n) : 2*len x≤wide n h := by
  have a := powerLinear n
  have q := Nat.mul_le_mul a a
  have c := Nat.mul_le_mul a (Nat.mul_le_mul_right (cap n) (Nat.mul_le_mul q q))
  have p : 0<2^n*(2^n*2^n*(2^n*2^n)*cap n) := Nat.mul_pos (Nat.two_pow_pos n) (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n))
      (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n))) (capPos n))
  have : x<2^((2*n+1)*n+5*n+13) := by
    rw [show (2*n+1)*n+5*n+13=n+((n+n)+(n+n)+(2*n+1)*n)+13 by omega]
    rw [Nat.pow_add,Nat.pow_add 2 n,Nat.pow_add 2 ((n+n)+(n+n)),Nat.pow_add 2 (n+n),Nat.pow_add 2 n n]
    change _<2^n*(_*cap n)*_
    unfold huge at b
    omega
  have := lenLt this
  have w : (2*n+16)*(2*n+16)≤wide n h := by
    unfold wide small;exact Nat.mul_le_mul (by omega) (by omega)
  have e : (2*n+16)*(2*n+16)=4*(n*n)+64*n+256 := by grind
  have f : (2*n+1)*n=2*(n*n)+n := by grind
  omega
theorem offsetHuge {n h : Nat} {l : List Block} (f : Rows n l) (s : l.length≤6*(n+1)) (k : Key)
    (i : Int) (bent : Bool) : (offsetOf h k i bent l).1≤384*huge n := by
  refine Nat.le_trans (offsetSum f k i bent) ?_
  refine Nat.le_trans (Nat.mul_le_mul_right _ s) (Nat.le_of_eq ?_)
  unfold huge;grind
theorem offsetLe {n h : Nat} {l : List Block} (f : Rows n l) (s : l.length≤6*(n+1))
    {k : Key} (g : k.w≤n+h+3) {i : Int} (b : i.natAbs≤n+h+3) (bent : Bool) :
    offsetBits h k i bent l≤(l.length+1)*(14*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have c := mixSum (n:=n) (h:=h) (x:=i.natAbs) (by omega)
  induction l with
  | nil => simp only [offsetBits,List.length_nil];omega
  | cons x l ih =>
    have u := f x (by simp)
    rw [List.length_cons] at s
    have fl : Rows n l := fun y m => f y (by simp [m])
    obtain ⟨a,c,d,e⟩ := blockLens (h:=h) u
    have d := d k
    have v := capacityLe (h:=h) u g
    have w := hugeLen (h:=h) (Nat.le_trans (offsetHuge (h:=h) fl (by omega) k i bent) (Nat.mul_le_mul_right _ (by decide)))
    have q := ih fl (by omega)
    simp only [offsetBits,blockBits,plus,ilen,List.length_cons,Nat.succ_mul] at *
    split <;> omega

/-- Tests and new registers of the rotated and reoriented slot. -/
def targetBits (h : Nat) (f : Bool) (x : Place) (b : Block) (j : Nat) : Nat :=
  let a := if x.key.w=0 ∧ x.key.paired ∧ b.i=0 then b.fixed+2*j else j
  let w := (x.key.w:Int)+(if f != x.rev then 1 else -1)
  let t := target h f x b j
  4*len x.key.w+2*len b.fixed+4*len j+2*ilen b.i+2*ilen w+8+atBits h b w+
    8*(ilen (atWeight h b w)+ilen b.i+len b.fixed+len a+1)+
    4*(len t.1.w+ilen t.2.2.1+len t.2.2.2+len (a+1)+1)
def moveBits (h : Nat) (l : List Block) (f : Bool) (x : Place) : Nat :=
  findBits h x.key l x.idx+(findBlock h x.key l x.idx).1.elim 1 fun v =>
    let t := target h f x v.1 v.2
    targetBits h f x v.1 v.2+offsetBits h t.1 t.2.2.1 v.1.bent l+
      2*plus (offsetOf h t.1 t.2.2.1 v.1.bent l).1 t.2.2.2+3*len t.1.w+2
theorem foundIn {h : Nat} {k : Key} {l : List Block} {i : Nat} {b : Block} {j : Nat}
    (e : (findBlock h k l i).1=some (b,j)) : b∈l ∧ j≤i := by
  induction l generalizing i with
  | nil => simp [findBlock] at e
  | cons a l ih =>
    simp only [findBlock] at e
    split at e
    · simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e;exact ⟨by simp,Nat.le_refl _⟩
    · obtain ⟨u,v⟩ := ih e;exact ⟨by simp [u],by omega⟩
theorem targetSize (h : Nat) (f : Bool) (x : Place) (b : Block) (j : Nat) :
    let t := target h f x b j
    t.1.w≤b.i.natAbs+h+1 ∧ t.2.2.1.natAbs≤b.i.natAbs ∧ t.2.2.2≤b.fixed+2*j+1 := by
  have q := weightSize h b ((x.key.w:Int)+(if f != x.rev then 1 else -1))
  simp only [target,canonical]
  refine ⟨q,?_,?_⟩
  · split <;> omega
  · repeat' split
    all_goals omega
theorem moveLe {n h : Nat} {l : List Block} (f : Rows n l) (s : l.length≤6*(n+1)) (fw : Bool)
    {x : Place} (g : x.key.w≤n) (b : x.idx≤(n+2)*((n+1)*(n+1)+1)*cap n) :
    moveBits h l fw x≤(l.length+3)*(28*wide n h) ∧
      ∀ y, (move h l fw x).1=some y → y.key.w≤n+h+2 ∧ 2*len y.idx≤wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have p : 1≤(n+1)*(n+1)*((n+1)*(n+1))*cap n := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))) (capPos n)
  have hg : (n+1)*(n+1)*((n+1)*(n+1))*cap n≤huge n := Nat.le_mul_of_pos_left _ (by omega)
  have ix : x.idx≤4*huge n := by
    have a : n+2≤2*(n+1) := by omega
    have d : (n+1)*(n+1)+1≤2*((n+1)*(n+1)*((n+1)*(n+1))) := by
      have := quads n
      have := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      simp only [Nat.succ_eq_add_one] at this;omega
    refine Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul a d)) (Nat.le_of_eq ?_))
    unfold huge;grind
  have li := hugeLen (n:=n) (h:=h) (x:=x.idx) (by omega)
  have fb := findLe (h:=h) f (k:=x.key) (by omega) li
  have kw := tiny (n:=n) (h:=h) (x:=x.key.w) (by omega)
  have two : (l.length+3)*(28*wide n h)=2*((l.length+1)*(14*wide n h))+56*wide n h := by grind
  cases e : (findBlock h x.key l x.idx).1 with
  | none =>
    simp only [moveBits,move,e,Option.elim]
    exact ⟨by omega,by simp⟩
  | some v =>
    obtain ⟨c,j⟩ := v
    obtain ⟨m,jl⟩ := foundIn e
    have u := f c m
    obtain ⟨a1,a2,_,a4⟩ := blockLens (h:=h) u
    have t := targetSize h fw x c j
    simp only [moveBits,move,e,Option.elim]
    dsimp only at t
    have o := offsetHuge (h:=h) f s (target h fw x c j).1 (target h fw x c j).2.2.1 c.bent
    have ob := offsetLe (h:=h) f s (k:=(target h fw x c j).1) (by omega)
      (i:=(target h fw x c j).2.2.1) (by omega) c.bent
    have aw := atLe (h:=h) u.1 (w:=(x.key.w:Int)+(if fw != x.rev then 1 else -1)) (by split <;> omega)
    have wz := weightSize h c ((x.key.w:Int)+(if fw != x.rev then 1 else -1))
    have l1 := mixSum (n:=n) (h:=h) (x:=(target h fw x c j).1.w) (by omega)
    have l2 := mixSum (n:=n) (h:=h) (x:=(target h fw x c j).2.2.1.natAbs) (by omega)
    have l3 := hugeLen (n:=n) (h:=h) (x:=(target h fw x c j).2.2.2) (by omega)
    have l4 := hugeLen (n:=n) (h:=h) (x:=j) (by omega)
    have l5 := hugeLen (n:=n) (h:=h) (x:=(offsetOf h (target h fw x c j).1 (target h fw x c j).2.2.1 c.bent l).1) (by omega)
    have l6 := mixSum (n:=n) (h:=h) (x:=((x.key.w:Int)+(if fw != x.rev then 1 else -1)).natAbs) (by split <;> omega)
    have l7 := mixSum (n:=n) (h:=h) (x:=(atWeight h c ((x.key.w:Int)+(if fw != x.rev then 1 else -1))).natAbs) (by omega)
    have l8 := hugeLen (n:=n) (h:=h) (x:=if x.key.w=0 ∧ x.key.paired ∧ c.i=0 then c.fixed+2*j else j) (by split <;> omega)
    have l9 := hugeLen (n:=n) (h:=h) (x:=(if x.key.w=0 ∧ x.key.paired ∧ c.i=0 then c.fixed+2*j else j)+1) (by split <;> omega)
    constructor
    · unfold targetBits
      simp only [plus,ilen] at *
      omega
    · intro y w
      simp only [turn,Option.some.injEq] at w
      subst w
      exact ⟨by dsimp only;omega,hugeLen (by dsimp only;omega)⟩
#print axioms deckLe
#print axioms moveLe
end OPAC.Bits
