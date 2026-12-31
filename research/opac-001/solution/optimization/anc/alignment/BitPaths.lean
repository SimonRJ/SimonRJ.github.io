import BitTable
/-! Bit costs, part 2: root counts and the two passes between a path and its index. -/
namespace OPAC.Bits
open OPAC.PartitionDP

/-- The tests and registers of `root`. -/
def rootBits (rank : Bool) (n i : Nat) (x : Symbol) : Nat :=
  2*plus x.1 x.2+2*len i+6+
  if rank then plus x.2 i+plus x.1 (x.2+i)+2*plus (x.1+x.2+1) n
  else plus x.1 i+plus x.2 (x.1+i)+len x.1+plus x.2 2+times x.1 x.2+plus (x.1*x.2) x.1+
    plus (x.1*x.2+x.1) x.2+2*plus (x.1*x.2+x.1+x.2) n
theorem rootLe {n h i : Nat} (rank : Bool) (b : i≤n+h+2) {x : Symbol} (m : x∈symbols n) :
    rootBits rank n i x≤4*wide n h := by
  obtain ⟨u,v⟩ := x
  rw [symbol_mem] at m
  have r := wideRoom n h
  have au := tiny (n:=n) (h:=h) (x:=u) (by omega)
  have av := tiny (n:=n) (h:=h) (x:=v) (by omega)
  have ai := mixSum (n:=n) (h:=h) (x:=i) (by omega)
  have an := tiny (n:=n) (h:=h) (x:=n) (by omega)
  have a2 := tiny (n:=n) (h:=h) (x:=2) (by omega)
  have a3 := mixSum (n:=n) (h:=h) (x:=v+i) (by omega)
  have a4 := mixSum (n:=n) (h:=h) (x:=u+i) (by omega)
  have a5 := tiny (n:=n) (h:=h) (x:=u+v+1) (by omega)
  have p : u*v+u+v≤8*(n+1)*(n+1) := by
    have a := Nat.mul_le_mul (show u≤n+1 by omega) (show v≤n+1 by omega)
    have c : n+1≤(n+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_assoc];omega
  have ap := smallLen (h:=h) p
  have aq := smallLen (h:=h) (show u*v+u≤8*(n+1)*(n+1) by omega)
  have ar := smallLen (h:=h) (show u*v≤8*(n+1)*(n+1) by omega)
  have t : times u v≤wide n h := Nat.mul_le_mul au av
  have : 16≤small n h := by unfold small;omega
  unfold rootBits plus at *
  dsimp only
  split <;> omega

def rootProbeBits (rank : Bool) (n i : Nat) (m : Mode) (t : Table) (x : Symbol) : Nat :=
  rootBits rank n i x+match root rank n i m x with | none => 1 | some z => lookupBits z t
def rootSumBits (rank : Bool) (n i : Nat) (m : Mode) (t : Table) : Nat :=
  all (symbols n) (rootProbeBits rank n i m t)+sumBits ((symbols n).map fun x => (rootProbe rank n i m t x).1)
theorem rootCap {n i : Nat} (rank : Bool) (m : Mode) {t : Table} (f : Fine n t) (x : Symbol) :
    (rootProbe rank n i m t x).1≤cap n := by
  unfold rootProbe;split
  · exact Nat.zero_le _
  · exact lookupCap f _
/-- Room for one row of roots or of continuations. -/
def rowCost (n s : Nat) := (n+1)*(n+1)*(s+6)+3
theorem rootSumLe {n h i : Nat} (rank : Bool) (b : i≤n+h+2) (m : Mode) {t : Table} (f : Fine n t) :
    rootSumBits rank n i m t≤rowCost n t.length*(2*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have a := allLe (symbols n) (rootProbeBits rank n i m t) ((t.length+4)*(2*wide n h)) (by
    intro x u
    have a := rootLe (h:=h) rank b u
    rw [show t.length+4=t.length+1+3 by omega,Nat.add_mul]
    unfold rootProbeBits
    split
    · omega
    · rename_i w e
      have := lookupLe (h:=h) f (rootBound e).1
      omega)
  rw [symSize,square n] at a
  have s := rowSums (n:=n) (h:=h) (l:=(symbols n).map fun x => (rootProbe rank n i m t x).1)
    (by rw [List.length_map,symSize,square n];omega)
    (by intro y u;obtain ⟨x,_,rfl⟩ := List.mem_map.mp u;exact rootCap rank m f x)
  have c := sumLe s.1 s.2
  rw [List.length_map,symSize,square n] at c
  unfold rootSumBits rowCost
  have k : ((n+1)*(n+1)*(t.length+6)+3)*(2*wide n h)=
      (n+1)*(n+1)*((t.length+4)*(2*wide n h))+4*((n+1)*(n+1)*wide n h)+6*wide n h := by grind
  omega

/-- The count of a branch, read again when the branch is selected. -/
def branchBits (l : List Branch) (i : Nat) : Nat :=
  match l with
  | [] => 1
  | (x,w,m)::xs => plus x.1 x.2+nodeBits w+2*plus i m+1+if i<m then 0 else branchBits xs (i-m)
def beforeBits (x : Symbol) : List Branch → Nat
  | [] => 1
  | (y,w,k)::xs => plus x.1 y.1+plus x.2 y.2+nodeBits w+1+
      if x=y then 0 else plus k (PartitionDP.before x xs).1+beforeBits x xs
/-- Branches with symbols and nodes in the box and counts at most `cap n`. -/
def Neat (n : Nat) (l : List Branch) := ∀ b∈l, (b.1.1≤n ∧ b.1.2≤n) ∧ bounded n b.2.1 ∧ b.2.2≤cap n
theorem branchLe {n h : Nat} {l : List Branch} (f : Neat n l) {i : Nat} (b : 2*len i≤wide n h) :
    branchBits l i≤(l.length+1)*(3*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction l generalizing i with
  | nil => simp only [branchBits,List.length_nil];omega
  | cons a l ih =>
    obtain ⟨x,w,m⟩ := a
    have u := f (x,w,m) (by simp)
    dsimp only at u
    have p := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
    have q := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
    have c := nodeLe (h:=h) u.2.1
    have d := capLen n h u.2.2
    have e := lenLe (show i-m≤i by omega)
    have v := ih (fun y k => f y (by simp [k])) (i:=i-m) (by omega)
    simp only [branchBits,plus,List.length_cons,Nat.succ_mul] at *
    split <;> omega
theorem chosenLe (l : List Branch) (i : Nat) {x : Symbol} {w : Node} {j : Nat}
    (e : (choose l i).1=some (x,w,j)) : j≤i ∧ ∃ m, (x,w,m)∈l := by
  induction l generalizing i with
  | nil => simp [choose] at e
  | cons a l ih =>
    obtain ⟨y,z,m⟩ := a
    rw [choose] at e
    split at e
    · simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨Nat.le_refl _,m,by simp⟩
    · obtain ⟨u,k,v⟩ := ih _ e
      exact ⟨by omega,k,by simp [v]⟩
theorem beforeSum {n : Nat} {l : List Branch} (f : Neat n l) (x : Symbol) :
    (PartitionDP.before x l).1≤l.length*cap n := by
  induction l with
  | nil => simp [PartitionDP.before]
  | cons a l ih =>
    obtain ⟨y,w,k⟩ := a
    have u := (f (y,w,k) (by simp)).2.2
    have v := ih (fun y k => f y (by simp [k]))
    dsimp only at u
    simp only [PartitionDP.before,List.length_cons,Nat.succ_mul]
    split
    · exact Nat.zero_le _
    · dsimp only;omega
theorem manyLen {n h x k : Nat} (s : k≤(n+1)*(n+1)) (b : x≤k*cap n) : 2*len x≤wide n h := by
  apply countLen
  refine Nat.le_trans b (Nat.mul_le_mul_right _ ?_)
  have := quads n
  omega
theorem beforeLe {n h : Nat} {l : List Branch} (s : l.length≤(n+1)*(n+1)) (f : Neat n l)
    {x : Symbol} (b : x.1≤n ∧ x.2≤n) : beforeBits x l≤(l.length+1)*(3*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have p1 := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
  have p2 := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
  induction l with
  | nil => simp only [beforeBits,List.length_nil];omega
  | cons a l ih =>
    obtain ⟨y,w,k⟩ := a
    have u := f (y,w,k) (by simp)
    dsimp only at u
    have g : Neat n l := fun y k => f y (by simp [k])
    rw [List.length_cons] at s
    have p := tiny (n:=n) (h:=h) (x:=y.1) (by omega)
    have q := tiny (n:=n) (h:=h) (x:=y.2) (by omega)
    have c := nodeLe (h:=h) u.2.1
    have d := capLen n h u.2.2
    have e := manyLen (h:=h) (show l.length≤(n+1)*(n+1) by omega) (beforeSum g x)
    have v := ih (by omega) g
    simp only [beforeBits,plus,List.length_cons,Nat.succ_mul] at *
    split <;> omega

/-- The row of continuations at a node, with the count of each. -/
theorem childrenNeat {n : Nat} (rank : Bool) {t : Table} (f : Fine n t) {z : Node} (b : bounded n z) :
    Neat n ((symbols n).map (children rank t z)) := by
  intro y m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  have v := (symbol_mem n x.1 x.2).mp u
  unfold children
  split
  · exact ⟨v,b,Nat.zero_le _⟩
  · rename_i w e
    exact ⟨v,(decrease b e).1,lookupCap f _⟩
theorem rootsNeat {n i : Nat} (rank : Bool) (md : Mode) {t : Table} (f : Fine n t) :
    Neat n ((symbols n).map (roots rank n i md t)) := by
  intro y m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  have v := (symbol_mem n x.1 x.2).mp u
  unfold roots
  split
  · exact ⟨v,by simp [bounded],Nat.zero_le _⟩
  · rename_i w e
    exact ⟨v,(rootBound e).1,lookupCap f _⟩

def readBits (rank : Bool) (n : Nat) (t : Table) : Nat → Node → Nat → Nat
  | 0,_,_ => 1
  | d+1,z,i =>
    let b := (terminal rank z).toNat
    terminalBits z+plus i b+1+if i<b then 0 else
    let l := (symbols n).map (children rank t z)
    updateBits rank n t z+plus i b+branchBits l (i-b)+
    (choose l (i-b)).1.elim 1 fun v =>
      plus v.1.1 v.1.2+nodeBits v.2.1+len v.2.2+readBits rank n t d v.2.1 v.2.2
def writeBits (rank : Bool) (n : Nat) (t : Table) : Node → Word → Nat
  | _,[] => 1
  | z,x::xs => stepBits rank z x+(step rank z x).elim 1 fun w =>
      let l := (symbols n).map (children rank t z)
      updateBits rank n t z+beforeBits x l+terminalBits z+
        plus (PartitionDP.before x l).1 (writePath rank n t w xs).1+
        plus (terminal rank z).toNat ((PartitionDP.before x l).1+(writePath rank n t w xs).1)+
        writeBits rank n t w xs
/-- One level of a path. -/
def levelCost (n s : Nat) := (n+1)*(n+1)*(s+8)+12
theorem readLe {n h : Nat} (rank : Bool) {t : Table} (f : Fine n t) (d : Nat) {z : Node}
    (b : bounded n z) {i : Nat} (g : 2*len i≤wide n h) :
    readBits rank n t d z i≤1+d*(levelCost n t.length*(2*wide n h)) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction d generalizing z i with
  | zero => simp [readBits]
  | succ d ih =>
    have a := updateLe (h:=h) rank f b
    have ne := childrenNeat rank f b
    have q := lenLe (show i-(terminal rank z).toNat≤i by omega)
    have c := branchLe ne (i:=i-(terminal rank z).toNat) (h:=h) (by omega)
    rw [List.length_map,symSize,square n] at c
    have e := nodeLe (h:=h) b
    have k : len (terminal rank z).toNat≤small n h := tiny (by cases terminal rank z <;> simp)
    have m : levelCost n t.length*(2*wide n h)=((n+1)*(n+1)*(t.length+5)+1)*(2*wide n h)+
        ((n+1)*(n+1)+1)*(3*wide n h)+3*((n+1)*(n+1)*wide n h)+19*wide n h := by
      unfold levelCost;grind
    simp only [readBits,terminalBits,plus,Nat.succ_mul d] at *
    split
    · omega
    · cases u : (choose ((symbols n).map (children rank t z)) (i-(terminal rank z).toNat)).1 with
      | none => simp only [Option.elim];omega
      | some v =>
        obtain ⟨x,w,j⟩ := v
        simp only [Option.elim]
        obtain ⟨v,o,mm⟩ := chosenLe _ _ u
        have nn := ne _ mm
        dsimp only at nn
        have q' := lenLe v
        have y := ih nn.2.1 (i:=j) (by omega)
        have e' := nodeLe (h:=h) nn.2.1
        have p1 := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
        have p2 := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
        omega

theorem oneMore (l n c : Nat) :
    (l+1)*((n+1)*(n+1)+1)*c=l*((n+1)*(n+1)+1)*c+(n+1)*(n+1)*c+c := by grind
theorem writeSum {n : Nat} (rank : Bool) {t : Table} (f : Fine n t) {z : Node} (b : bounded n z)
    (p : Word) : (writePath rank n t z p).1≤p.length*((n+1)*(n+1)+1)*cap n := by
  induction p generalizing z with
  | nil => simp [writePath]
  | cons x p ih =>
    have u := beforeSum (childrenNeat rank f b) x
    rw [List.length_map,symSize,square n] at u
    have c := capPos n
    have k : (terminal rank z).toNat≤1 := by cases terminal rank z <;> simp
    rw [writePath]
    split
    · exact Nat.zero_le _
    · rename_i w e
      have v := ih (decrease b e).1
      have := oneMore p.length n (cap n)
      rw [List.length_cons]
      dsimp only;omega
theorem pathLen {n h x l : Nat} (s : l≤n+1) (b : x≤(l+1)*((n+1)*(n+1)+1)*cap n) :
    2*len x≤wide n h := by
  apply countLen
  refine Nat.le_trans b (Nat.mul_le_mul_right _ ?_)
  have a : l+1≤2*(n+1) := by omega
  have c := quads n
  have d : (n+1)*(n+1)+1≤2*((n+1)*(n+1)) := by
    have := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    simp only [Nat.succ_eq_add_one] at this;omega
  have e := Nat.mul_le_mul a d
  have g : n+1≤(n+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
  have i := Nat.mul_le_mul_right ((n+1)*(n+1)) g
  have j : 2*(n+1)*(2*((n+1)*(n+1)))=4*((n+1)*((n+1)*(n+1))) := by grind
  omega
theorem writeLe {n h : Nat} (rank : Bool) {t : Table} (f : Fine n t) {z : Node}
    (b : bounded n z) (p : Word) (s : p.length≤n+1) (g : ∀ x∈p, x.1≤n ∧ x.2≤n) :
    writeBits rank n t z p≤1+p.length*(levelCost n t.length*(2*wide n h)) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have cp := capPos n
  induction p generalizing z with
  | nil => simp [writeBits]
  | cons x p ih =>
    have a := updateLe (h:=h) rank f b
    have ne := childrenNeat rank f b
    have xx := g x (by simp)
    have st : stepBits rank z x≤4*wide n h := stepLe (h:=h) rank b ((symbol_mem n x.1 x.2).mpr xx)
    have c := beforeLe (h:=h) (by rw [List.length_map,symSize,square n];omega) ne xx
    have u := beforeSum ne x
    rw [List.length_map,symSize,square n] at c u
    have e := nodeLe (h:=h) b
    have k : len (terminal rank z).toNat≤small n h := tiny (by cases terminal rank z <;> simp)
    have m : levelCost n t.length*(2*wide n h)=((n+1)*(n+1)*(t.length+5)+1)*(2*wide n h)+
        ((n+1)*(n+1)+1)*(3*wide n h)+3*((n+1)*(n+1)*wide n h)+19*wide n h := by
      unfold levelCost;grind
    rw [List.length_cons] at s
    rw [writeBits,List.length_cons,Nat.succ_mul]
    cases o : step rank z x with
    | none => simp only [Option.elim];omega
    | some w =>
      have nn := (decrease b o).1
      have y := ih nn (by omega) (fun y k => g y (by simp [k]))
      have q := writeSum rank f nn p
      have u' := manyLen (h:=h) (Nat.le_refl _) u
      have q' := pathLen (n:=n) (h:=h) (l:=p.length) (by omega) (Nat.le_trans q (by
        have := oneMore p.length n (cap n);omega))
      have w' := pathLen (n:=n) (h:=h) (l:=p.length)
        (x:=(PartitionDP.before x ((symbols n).map (children rank t z))).1+(writePath rank n t w p).1)
        (by omega) (by
          have := oneMore p.length n (cap n);omega)
      simp only [Option.elim,terminalBits,plus] at *
      omega

def fromBits (rank : Bool) (n i : Nat) (m : Mode) (t : Table) (j : Nat) : Nat :=
  let l := (symbols n).map (roots rank n i m t)
  rootSumBits rank n i m t+branchBits l j+
  (choose l j).1.elim 1 fun v =>
    plus v.1.1 v.1.2+nodeBits v.2.1+len v.2.2+readBits rank n t n v.2.1 v.2.2
def toBits (rank : Bool) (n i : Nat) (m : Mode) (t : Table) : Word → Nat
  | [] => 1
  | x::xs => rootBits rank n i x+(root rank n i m x).elim 1 fun z =>
      let l := (symbols n).map (roots rank n i m t)
      rootSumBits rank n i m t+beforeBits x l+
        plus (PartitionDP.before x l).1 (writePath rank n t z xs).1+writeBits rank n t z xs
theorem fromLe {n h i : Nat} (rank : Bool) (b : i≤n+h+2) (m : Mode) {t : Table} (f : Fine n t)
    {j : Nat} (g : 2*len j≤wide n h) :
    fromBits rank n i m t j≤(n+1)*(levelCost n t.length*(2*wide n h)) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have a := rootSumLe (h:=h) rank b m f
  have ne := rootsNeat (i:=i) rank m f
  have c := branchLe ne (i:=j) (h:=h) g
  rw [List.length_map,symSize,square n] at c
  have mm : levelCost n t.length*(2*wide n h)=rowCost n t.length*(2*wide n h)+
      ((n+1)*(n+1)+1)*(3*wide n h)+((n+1)*(n+1)*wide n h)+15*wide n h := by
    unfold levelCost rowCost;grind
  rw [Nat.succ_mul]
  unfold fromBits
  dsimp only
  cases u : (choose ((symbols n).map (roots rank n i m t)) j).1 with
  | none => simp only [Option.elim];omega
  | some v =>
    obtain ⟨x,w,k⟩ := v
    simp only [Option.elim]
    obtain ⟨v,o,q⟩ := chosenLe _ _ u
    have nn := ne _ q
    dsimp only at nn
    have q' := lenLe v
    have y := readLe (h:=h) rank f n nn.2.1 (i:=k) (by omega)
    have e' := nodeLe (h:=h) nn.2.1
    have p1 := tiny (n:=n) (h:=h) (x:=x.1) (by omega)
    have p2 := tiny (n:=n) (h:=h) (x:=x.2) (by omega)
    unfold plus
    omega
theorem toLe {n h i : Nat} (rank : Bool) (b : i≤n+h+2) (m : Mode) {t : Table} (f : Fine n t)
    (p : Word) (s : p.length≤n+1) (g : ∀ x∈p, x.1≤n ∧ x.2≤n) :
    toBits rank n i m t p≤(n+1)*(levelCost n t.length*(2*wide n h)) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have cp := capPos n
  have mm : levelCost n t.length*(2*wide n h)=rowCost n t.length*(2*wide n h)+
      ((n+1)*(n+1)+1)*(3*wide n h)+((n+1)*(n+1)*wide n h)+15*wide n h := by
    unfold levelCost rowCost;grind
  cases p with
  | nil => simp only [toBits];rw [Nat.succ_mul];omega
  | cons x p =>
    have xx := g x (by simp)
    have rb : rootBits rank n i x≤4*wide n h := rootLe (h:=h) rank b ((symbol_mem n x.1 x.2).mpr xx)
    have a := rootSumLe (h:=h) rank b m f
    have ne := rootsNeat (i:=i) rank m f
    have c := beforeLe (h:=h) (by rw [List.length_map,symSize,square n];omega) ne xx
    have u := beforeSum ne x
    rw [List.length_map,symSize,square n] at c u
    rw [List.length_cons] at s
    rw [toBits]
    cases e : root rank n i m x with
    | none => simp only [Option.elim];rw [Nat.succ_mul];omega
    | some z =>
      have nn := (rootBound e).1
      have y := writeLe (h:=h) rank f nn p (by omega) (fun y k => g y (by simp [k]))
      have q := writeSum rank f nn p
      have u' := manyLen (h:=h) (Nat.le_refl _) u
      have q' := pathLen (n:=n) (h:=h) (l:=p.length) (by omega) (Nat.le_trans q (by
        have := oneMore p.length n (cap n);omega))
      have z' := Nat.mul_le_mul_right (levelCost n t.length*(2*wide n h)) (show p.length≤n by omega)
      rw [Nat.succ_mul]
      simp only [Option.elim]
      unfold plus
      omega
#print axioms fromLe
#print axioms toLe
end OPAC.Bits
