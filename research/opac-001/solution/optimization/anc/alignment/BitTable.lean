import Codings
/-! Bit costs, part 1: the count tables and the ordered paths.
A natural number `x` is written in binary with `len x` digits. Reading, copying or testing it
costs `len x`, an addition, subtraction or comparison costs the two lengths, and a product or a
division with remainder costs the product of the two lengths (the schoolbook methods). One unit
stands for a bounded number of operations on single bits. Each function below follows the
recursion of the evaluator and charges every scalar operation at its actual operands. -/
namespace OPAC.Bits
open OPAC.PartitionDP

def len (x : Nat) : Nat := Nat.log2 x+1
def plus (x y : Nat) : Nat := len x+len y
def times (x y : Nat) : Nat := len x*len y
theorem lenLt {x k : Nat} (h : x<2^k) : len x≤k+1 := by
  unfold len
  rcases Nat.eq_zero_or_pos x with rfl|p
  · rw [Nat.log2_zero];omega
  · have := (Nat.log2_lt (Nat.ne_of_gt p)).mpr h
    omega
theorem lenPos (x : Nat) : 1≤len x := by unfold len;omega
theorem lenLe {x y : Nat} (h : x≤y) : len x≤len y := by
  rcases Nat.eq_zero_or_pos x with rfl|p
  · unfold len;rw [Nat.log2_zero];omega
  · have a : 2^Nat.log2 x≤x := Nat.log2_self_le (Nat.ne_of_gt p)
    have b := Nat.lt_log2_self (n:=y)
    unfold len
    have : 2^Nat.log2 x<2^(Nat.log2 y+1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp this
    omega
/-- Total of a list of costs. -/
def all {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum
theorem allLe {α : Type} (l : List α) (f : α → Nat) (q : Nat) (h : ∀ x∈l, f x≤q) :
    all l f≤l.length*q := by
  induction l with
  | nil => simp [all]
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun x m => h x (by simp [m]))
    simp only [all,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

/-- Width allowed for ordinary registers, and for counts and products. -/
def small (n h : Nat) := 2*n+len h+16
def wide (n h : Nat) := small n h*small n h
theorem wideRoom (n h : Nat) : 16*small n h≤wide n h := by
  unfold wide;exact Nat.mul_le_mul_right _ (by unfold small;omega)
theorem powerLinear (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega
theorem smallLen {n h x : Nat} (b : x≤8*(n+1)*(n+1)) : len x≤small n h := by
  have a := powerLinear n
  have : x<2^(2*n+4) := by
    have q : (n+1)*(n+1)≤2^n*2^n := Nat.mul_le_mul a a
    have p : 0<2^n*2^n := Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n)
    rw [show 2*n+4=n+n+4 by omega,Nat.pow_add,Nat.pow_add]
    rw [Nat.mul_assoc] at b
    omega
  have := lenLt this
  unfold small;omega
theorem tiny {n h x : Nat} (b : x≤2*n+8) : len x≤small n h := smallLen (by
  have : (n+1)*(n+1)≥ n+1 := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_assoc];omega)

/-- Registers which may involve the half-period `h`. -/
theorem mixed {n h x : Nat} (b : x≤(h+1)*(16*(n+1))) : len x≤small n h := by
  have a := powerLinear n
  have c : h<2^(len h) := Nat.lt_log2_self
  have p : (h+1)*(16*(n+1))≤2^(len h)*(16*2^n) := Nat.mul_le_mul c (Nat.mul_le_mul_left _ a)
  have : x<2^(len h+n+5) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    have q : 0<2^(len h)*(16*2^n) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide) (Nat.two_pow_pos n))
    have e : 2^(len h)*(2^n*2^5)=2*(2^(len h)*(16*2^n)) := by grind
    omega
  have := lenLt this
  unfold small;omega
theorem mixSum {n h x : Nat} (b : x≤16*(n+1)+16*h) : len x≤small n h := mixed (by
  rw [show (h+1)*(16*(n+1))=16*(n+1)+16*(h*(n+1)) by grind]
  have : h≤h*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega)

/-! Counts. All table entries are at most `cap n`. -/
def cap (n : Nat) := 2^((2*n+1)*n)
theorem capPos (n : Nat) : 0<cap n := Nat.two_pow_pos _
/-- Every number below `4096 (n+1)^4 cap n` fits in half of the wide width. -/
theorem countLen {n h x : Nat} (b : x≤4096*((n+1)*(n+1)*((n+1)*(n+1)))*cap n) :
    2*len x≤wide n h := by
  have a := powerLinear n
  have q := Nat.mul_le_mul a a
  have r := Nat.mul_le_mul q q
  have : x<2^((2*n+1)*n+4*n+13) := by
    rw [show (2*n+1)*n+4*n+13=(2*n+1)*n+((n+n)+(n+n))+13 by omega]
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add 2 (n+n),Nat.pow_add 2 n n]
    have s := Nat.mul_le_mul_right (cap n) r
    have p : 0<2^n*2^n*(2^n*2^n)*cap n := Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n))
      (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n))) (capPos n)
    rw [Nat.mul_assoc] at b
    change _<cap n*_*_
    rw [Nat.mul_comm (cap n)]
    omega
  have := lenLt this
  have w : (2*n+16)*(2*n+16)≤wide n h := by
    unfold wide small;exact Nat.mul_le_mul (by omega) (by omega)
  have e : (2*n+16)*(2*n+16)=4*(n*n)+64*n+256 := by grind
  have f : (2*n+1)*n=2*(n*n)+n := by grind
  omega

def nodeBits (z : Node) := len z.r+len z.a+len z.b+len z.k+2
theorem nodeLe {n h : Nat} {z : Node} (b : bounded n z) : nodeBits z≤5*small n h := by
  unfold bounded at b
  have := tiny (n:=n) (h:=h) (x:=z.r) (by omega)
  have := tiny (n:=n) (h:=h) (x:=z.a) (by omega)
  have := tiny (n:=n) (h:=h) (x:=z.b) (by omega)
  have := tiny (n:=n) (h:=h) (x:=z.k) (by omega)
  have : 2≤small n h := by unfold small;omega
  unfold nodeBits;omega

/-- The tests and the new registers of `step`. -/
def stepBits (rank : Bool) (z : Node) (x : Symbol) : Nat :=
  2*plus x.1 x.2+4+
  if rank then plus x.1 z.a+plus x.2 z.b+plus x.1 x.2+2*plus (x.1+x.2+1) z.r+plus x.1 x.2
  else plus z.k 2+plus z.k z.a+len x.1+plus x.1 x.2+times z.k (x.1+x.2)+
    2*plus (z.k*(x.1+x.2)) z.r+len z.a+len z.b+plus z.k 1
theorem stepLe {n h : Nat} (rank : Bool) {z : Node} (b : bounded n z) {x : Symbol}
    (m : x∈symbols n) : stepBits rank z x≤4*wide n h := by
  obtain ⟨i,j⟩ := x
  rw [symbol_mem] at m
  unfold bounded at b
  have r := wideRoom n h
  have ai := tiny (n:=n) (h:=h) (x:=i) (by omega)
  have aj := tiny (n:=n) (h:=h) (x:=j) (by omega)
  have ar := tiny (n:=n) (h:=h) (x:=z.r) (by omega)
  have aa := tiny (n:=n) (h:=h) (x:=z.a) (by omega)
  have ab := tiny (n:=n) (h:=h) (x:=z.b) (by omega)
  have ak := tiny (n:=n) (h:=h) (x:=z.k) (by omega)
  have as := tiny (n:=n) (h:=h) (x:=i+j+1) (by omega)
  have at' := tiny (n:=n) (h:=h) (x:=i+j) (by omega)
  have a2 := tiny (n:=n) (h:=h) (x:=2) (by omega)
  have a1 := tiny (n:=n) (h:=h) (x:=1) (by omega)
  have p : z.k*(i+j)≤8*(n+1)*(n+1) := by
    have := Nat.mul_le_mul (show z.k≤n+1 by omega) (show i+j≤2*(n+1) by omega)
    rw [show 8*(n+1)*(n+1)=4*((n+1)*(2*(n+1))) by grind];omega
  have ap := smallLen (h:=h) p
  have t : times z.k (i+j)≤wide n h := Nat.mul_le_mul ak at'
  have : 16≤small n h := by unfold small;omega
  unfold stepBits plus at *
  dsimp only
  split <;> omega

def terminalBits (z : Node) := nodeBits z+4
def lookupBits (z : Node) : Table → Nat
  | [] => 1
  | (w,r)::t => nodeBits z+nodeBits w+len r+1+if z=w then 0 else lookupBits z t
/-- Entries of a table: nodes in the box with counts at most `cap n`. -/
def Fine (n : Nat) (t : Table) := ∀ x∈t, bounded n x.1 ∧ x.2≤cap n
theorem capLen (n h : Nat) {x : Nat} (b : x≤cap n) : 2*len x≤wide n h := countLen (by
  have : 1≤4096*((n+1)*(n+1)*((n+1)*(n+1))) := by
    have : 0<(n+1)*(n+1)*((n+1)*(n+1)) := by
      have p : 0<n+1 := by omega
      exact Nat.mul_pos (Nat.mul_pos p p) (Nat.mul_pos p p)
    omega
  exact Nat.le_trans b (Nat.le_mul_of_pos_left _ this))
theorem lookupLe {n h : Nat} {t : Table} (f : Fine n t) {z : Node} (b : bounded n z) :
    lookupBits z t≤(t.length+1)*(2*wide n h) := by
  have r := wideRoom n h
  have a := nodeLe (h:=h) b
  have : 16≤small n h := by unfold small;omega
  induction t with
  | nil => simp only [lookupBits,List.length_nil];omega
  | cons x t ih =>
    have u := f x (by simp)
    have v := ih (fun y m => f y (by simp [m]))
    have c := nodeLe (h:=h) u.1
    have d := capLen n h u.2
    simp only [lookupBits,List.length_cons,Nat.succ_mul] at *
    split <;> omega
theorem lookupCap {n : Nat} {t : Table} (f : Fine n t) (z : Node) : (lookup z t).1≤cap n := by
  induction t with
  | nil => simp [lookup]
  | cons x t ih =>
    have v := ih (fun y m => f y (by simp [m]))
    simp only [lookup];split
    · exact (f x (by simp)).2
    · exact v

/-- Adding up a list from the right. -/
def sumBits : List Nat → Nat
  | [] => 1
  | a::l => plus a l.sum+sumBits l
theorem partial_ {l : List Nat} {q : Nat} (h : ∀ x∈l, x≤q) : l.sum≤l.length*q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun x m => h x (by simp [m]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul];omega
theorem sumLe {l : List Nat} {w : Nat} (h : ∀ k, k≤l.length → 2*len (l.drop k).sum≤w)
    (g : ∀ x∈l, 2*len x≤w) : sumBits l≤1+l.length*w := by
  induction l with
  | nil => simp [sumBits]
  | cons a l ih =>
    have := h 1 (by simp)
    have := g a (by simp)
    have := ih (fun k u => by simpa using h (k+1) (by simp;omega)) (fun x m => g x (by simp [m]))
    simp only [sumBits,plus,List.length_cons,Nat.succ_mul,List.drop_one,List.tail_cons] at *;omega

def probeBits (rank : Bool) (t : Table) (z : Node) (x : Symbol) : Nat :=
  plus x.1 x.2+stepBits rank z x+match step rank z x with | none => 1 | some w => lookupBits w t
def updateBits (rank : Bool) (n : Nat) (t : Table) (z : Node) : Nat :=
  all (symbols n) (probeBits rank t z)+sumBits ((symbols n).map fun x => (probe rank t z x).1)+
    terminalBits z+plus (terminal rank z).toNat ((symbols n).map fun x => (probe rank t z x).1).sum+1

theorem probeLe {n h : Nat} (rank : Bool) {t : Table} (f : Fine n t) {z : Node} (b : bounded n z)
    {x : Symbol} (m : x∈symbols n) :
    probeBits rank t z x≤(t.length+4)*(2*wide n h) := by
  have r := wideRoom n h
  have a := stepLe (h:=h) rank b m
  have c := (symbol_mem n x.1 x.2).mp m
  have ai := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
  have aj := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
  have : 16≤small n h := by unfold small;omega
  rw [show t.length+4=t.length+1+3 by omega,Nat.add_mul]
  unfold probeBits plus
  split
  · omega
  · rename_i w e
    have := lookupLe (h:=h) f (decrease b e).1
    omega
theorem probeCap {n : Nat} (rank : Bool) {t : Table} (f : Fine n t) (z : Node) (x : Symbol) :
    (probe rank t z x).1≤cap n := by
  unfold probe;split
  · exact Nat.zero_le _
  · exact lookupCap f _
theorem square (n : Nat) : (n+1)^2=(n+1)*(n+1) := Nat.pow_two _
theorem quads (n : Nat) : (n+1)*(n+1)≤(n+1)*(n+1)*((n+1)*(n+1)) :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
theorem rowSums {n h : Nat} {l : List Nat} (s : l.length≤(n+1)*(n+1)) (g : ∀ x∈l, x≤cap n) :
    (∀ k, k≤l.length → 2*len (l.drop k).sum≤wide n h) ∧ ∀ x∈l, 2*len x≤wide n h := by
  refine ⟨?_,fun x m => capLen n h (g x m)⟩
  intro k _
  apply countLen
  have a := partial_ (l:=l.drop k) (fun x m => g x (List.mem_of_mem_drop m))
  rw [List.length_drop] at a
  refine Nat.le_trans a (Nat.mul_le_mul_right _ ?_)
  have := quads n
  omega
theorem updateLe {n h : Nat} (rank : Bool) {t : Table} (f : Fine n t) {z : Node} (b : bounded n z) :
    updateBits rank n t z≤((n+1)*(n+1)*(t.length+5)+1)*(2*wide n h) := by
  have r := wideRoom n h
  have a := allLe (symbols n) (probeBits rank t z) _ (fun x m => probeLe (h:=h) rank f b m)
  rw [symSize,square n] at a
  have s := rowSums (n:=n) (h:=h) (l:=(symbols n).map fun x => (probe rank t z x).1)
    (by rw [List.length_map,symSize,square n];omega)
    (by intro y m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m;exact probeCap rank f z x)
  have c := sumLe s.1 s.2
  rw [List.length_map,symSize,square n] at c
  have d := s.1 0 (by simp)
  rw [List.drop_zero] at d
  have e := nodeLe (h:=h) b
  have g : len (terminal rank z).toNat≤small n h := tiny (by cases terminal rank z <;> simp)
  have : 16≤small n h := by unfold small;omega
  unfold updateBits terminalBits plus
  rw [Nat.add_mul,Nat.one_mul]
  have k : (n+1)*(n+1)*(t.length+5)*(2*wide n h)=
      (n+1)*(n+1)*((t.length+4)*(2*wide n h))+2*((n+1)*(n+1)*wide n h) := by grind
  have p : wide n h≤(n+1)*(n+1)*wide n h :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
  omega

def buildBits (rank : Bool) (n : Nat) : Nat → Nat
  | 0 => all (nodes n) fun z => nodeBits z+terminalBits z+1
  | d+1 => buildBits rank n d+all (nodes n) fun z =>
      nodeBits z+updateBits rank n (build rank n d).1 z+len (update rank n (build rank n d).1 z).1

theorem specCap (rank : Bool) (n d : Nat) (h : d≤n) (z : Node) : PartitionDP.spec rank n d z≤cap n :=
  Nat.le_trans (bits rank n d z)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))
theorem tableFine (rank : Bool) (n d : Nat) (h : d≤n) : Fine n (build rank n d).1 := by
  rw [(table rank n d).1]
  intro x m
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
  exact ⟨(contains n z).mp u,specCap rank n d h z⟩
theorem tableLength (rank : Bool) (n d : Nat) : (build rank n d).1.length=states n := by
  rw [(table rank n d).1,row,List.length_map,stateSize];rfl

/-- The charge of one table entry with room for the bit costs of a candidate. -/
def bitCost (n : Nat) := (n+1)*(n+1)*(states n+5)+3
theorem buildLe {n h : Nat} (rank : Bool) (d : Nat) (v : d≤n) :
    buildBits rank n d≤(states n+d*(states n*bitCost n))*(2*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have sz : (nodes n).length=states n := stateSize n
  induction d with
  | zero =>
    have a := allLe (nodes n) (fun z => nodeBits z+terminalBits z+1) (2*wide n h) (by
      intro z m
      have := nodeLe (h:=h) ((contains n z).mp m)
      unfold terminalBits;omega)
    rw [sz] at a
    simpa [buildBits] using a
  | succ d ih =>
    have a := allLe (nodes n) (fun z => nodeBits z+updateBits rank n (build rank n d).1 z+
        len (update rank n (build rank n d).1 z).1) (bitCost n*(2*wide n h)) (by
      intro z m
      have b := (contains n z).mp m
      have c := nodeLe (h:=h) b
      have e := updateLe (h:=h) rank (tableFine rank n d (by omega)) b
      rw [tableLength] at e
      have g : (update rank n (build rank n d).1 z).1≤cap n := by
        rw [(table rank n d).1,updateEq rank n d z b];exact specCap rank n (d+1) v z
      have k := capLen n h g
      unfold bitCost
      rw [Nat.add_mul] at e ⊢
      omega)
    rw [sz] at a
    have b := ih (by omega)
    rw [buildBits,Nat.succ_mul d,←Nat.add_assoc,Nat.add_mul _ (states n*bitCost n),Nat.mul_assoc (states n)]
    omega
#print axioms buildLe
end OPAC.Bits
