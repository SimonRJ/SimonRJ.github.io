import BitDeck
/-! Bit costs, part 4: diagrams to paths and back. -/
namespace OPAC.Bits
open OPAC.PartitionDP OPAC.Engine OPAC.Crank

/-- A pass over a list with a counter and a comparison value `q`. -/
def pass (q : Nat) (l : List Nat) : Nat := all l fun v => 4*(len v+len l.length+len q+1)
def Low (n : Nat) (l : List Nat) := l.length≤n ∧ ∀ v∈l, v≤n
theorem passLe {n h q : Nat} {l : List Nat} (f : Low n l) (b : q≤2*n+8) :
    pass q l≤n*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have u := allLe l (fun v => 4*(len v+len l.length+len q+1)) (wide n h) (by
    intro v m
    have := tiny (n:=n) (h:=h) (x:=v) (by have := f.2 v m;omega)
    have := tiny (n:=n) (h:=h) (x:=l.length) (by have := f.1;omega)
    have := tiny (n:=n) (h:=h) (x:=q) b
    omega)
  exact Nat.le_trans u (Nat.mul_le_mul_right _ f.1)
theorem memSum {a : Nat} {l : List Nat} (m : a∈l) : a≤l.sum := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · have := ih m;omega
theorem partLow {n : Nat} {x : Shape} (v : IsPart x) (s : x.sum≤n) : Low n x := by
  refine ⟨Nat.le_trans (RankPath.lengthBound _ v) s,?_⟩
  intro a m
  have : a≤x.sum := memSum m
  omega
theorem cutLow {n : Nat} {x : Shape} (f : Low n x) : Low n (cut x) := by
  refine ⟨Nat.le_trans (cutLen x) f.1,?_⟩
  have g := f.2
  clear f
  induction x with
  | nil => intro v m;cases m
  | cons a l ih =>
    have k := ih (fun v m => g v (by simp [m]))
    have := g a (by simp)
    intro v m
    rw [cut] at m
    split at m
    · first
      | cases m
      | exact k v m
    · first
      | (cases m;done)
      | (rcases List.mem_cons.mp m with rfl|m
         · omega
         · exact k v m)
theorem filterLow {n : Nat} {x : List Nat} (f : Low n x) (p : Nat → Bool) : Low n (x.filter p) :=
  ⟨Nat.le_trans (List.length_filter_le _ _) f.1,fun v m => f.2 v (List.mem_filter.mp m).1⟩

def transBits : Nat → Shape → Nat
  | 0,_ => 1
  | _+1,[] => 1
  | k+1,x@(_::_) => 2*pass 1 x+4*len x.length+2+transBits k (cut x)
theorem transLe {n h : Nat} {x : Shape} (f : Low n x) (d : Nat) :
    transBits d x≤1+d*((2*n+1)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction d generalizing x with
  | zero => simp [transBits]
  | succ d ih =>
    have z : (2*n+1)*wide n h=2*(n*wide n h)+wide n h := by grind
    rw [Nat.succ_mul d]
    cases x with
    | nil => simp [transBits]
    | cons a l =>
      have u := passLe (h:=h) (q:=1) f (by omega)
      have v := ih (cutLow f)
      have w := tiny (n:=n) (h:=h) (x:=(a::l).length) (by have := f.1;omega)
      rw [transBits];omega

/-! Rank. -/
def readRank : Nat → Shape → Nat
  | 0,_ => 1
  | _+1,[] => 1
  | d+1,w::l => 2*pass 1 (w::l)+2*plus w 1+4*len l.length+4+readRank d (cut l)
def emitRank : Word → Nat
  | [] => 1
  | (a,b)::p => 2*plus a 1+4*len b+3*pass b (OPAC.RankPath.decode ((a,b)::p))+4+emitRank p
theorem readRankLe {n h : Nat} {x : Shape} (f : Low n x) (d : Nat) :
    readRank d x≤1+d*((2*n+1)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction d generalizing x with
  | zero => simp [readRank]
  | succ d ih =>
    have z : (2*n+1)*wide n h=2*(n*wide n h)+wide n h := by grind
    rw [Nat.succ_mul d]
    cases x with
    | nil => simp [readRank]
    | cons a l =>
      have u := passLe (h:=h) (q:=1) f (by omega)
      have fl : Low n l := ⟨by have := f.1;simp at this;omega,fun v m => f.2 v (by simp [m])⟩
      have v := ih (cutLow fl)
      have := tiny (n:=n) (h:=h) (x:=a) (by have := f.2 a (by simp);omega)
      have := tiny (n:=n) (h:=h) (x:=1) (by omega)
      have := tiny (n:=n) (h:=h) (x:=l.length) (by have := fl.1;omega)
      rw [readRank];unfold plus;omega
theorem decodeLow {n a b : Nat} {p : Word} (f : Low n (OPAC.RankPath.decode ((a,b)::p))) :
    Low n (OPAC.RankPath.decode p) := by
  obtain ⟨u,v⟩ := f
  rw [OPAC.RankPath.decode] at u v
  unfold pad at u v
  simp only [List.length_cons,List.length_append,List.length_map] at u
  refine ⟨by omega,?_⟩
  intro w m
  have := v (w+1) (by
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,m,rfl⟩)))
  omega
theorem emitRankLe {n h : Nat} (p : Word) (f : Low n (OPAC.RankPath.decode p)) (g : ∀ x∈p, x.1≤n ∧ x.2≤n) :
    emitRank p≤1+p.length*((3*n+1)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction p with
  | nil => simp [emitRank]
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    have k := g (a,b) (by simp)
    dsimp only at k
    have u := passLe (h:=h) (q:=b) f (by omega)
    have v := ih (decodeLow f) (fun y m => g y (by simp [m]))
    have := tiny (n:=n) (h:=h) (x:=a) (by omega)
    have := tiny (n:=n) (h:=h) (x:=1) (by omega)
    have := tiny (n:=n) (h:=h) (x:=b) (by omega)
    have z : (3*n+1)*wide n h=3*(n*wide n h)+wide n h := by grind
    rw [List.length_cons,Nat.succ_mul,emitRank];unfold plus;omega

/-! Crank. -/
def readCrank : Nat → Shape → Nat
  | 0,_ => 1
  | k+1,x => 2*pass (k+2) x+4*len (k+2)+2*len (x.count (k+2))+3+readCrank k (OPAC.CrankPath.rest (k+2) x)
def emitCrank : Nat → List Nat → Nat
  | k+1,i::l => i*(4*len (k+2)+4*len i+4)+4*(len i+len (k+2)+1)+emitCrank k l
  | _,_ => 1
theorem readCrankLe {n h k : Nat} (b : k≤n) {x : Shape} (f : Low n x) :
    readCrank k x≤1+k*((2*n+1)*wide n h) ∧ emitCrank k (OPAC.CrankPath.digits k x)≤1+k*((n+1)*wide n h) := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  induction k generalizing x with
  | zero => simp [readCrank,emitCrank]
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (by omega) (filterLow f (fun i => i != k+2))
    have c : x.count (k+2)≤n := Nat.le_trans List.count_le_length f.1
    have p := passLe (h:=h) (q:=k+2) f (by omega)
    have l1 := tiny (n:=n) (h:=h) (x:=k+2) (by omega)
    have l2 := tiny (n:=n) (h:=h) (x:=x.count (k+2)) (by omega)
    have z1 : (2*n+1)*wide n h=2*(n*wide n h)+wide n h := by grind
    have z2 : (n+1)*wide n h=n*wide n h+wide n h := by grind
    have m : x.count (k+2)*(4*len (k+2)+4*len (x.count (k+2))+4)≤n*wide n h :=
      Nat.mul_le_mul c (by omega)
    rw [Nat.succ_mul k,Nat.succ_mul k,readCrank,OPAC.CrankPath.digits,emitCrank]
    change readCrank k (OPAC.CrankPath.rest (k+2) x)≤_ at u
    change emitCrank k (OPAC.CrankPath.digits k (OPAC.CrankPath.rest (k+2) x))≤_ at v
    constructor <;> omega

/-- `u` ones written with a counter. -/
def onesBits (u : Nat) : Nat := u*(4*len u+4)+1
def splitBits (x : Shape) : Nat :=
  let u := ones x
  let a := strip x
  let z := upper u a
  let y := cut z
  2*pass 1 x+3*pass u a+2*pass u z+transBits (width y) y+2*pass 1 (conjugate y)+
    8*(len u+len (width x)+len z.length+len (width y)+1)
def joinBits (n : Nat) : Data → Nat
  | .edge u a _ => 2*pass u a+onesBits u+8*(len u+1)
  | .core u a v b e =>
    let y := Crank.add b e
    2*pass 1 b+onesBits e+transBits (width y) y+3*pass u (pad v (conjugate y))+2*pass u a+onesBits u+
      times u v+4*(len (u*v)+len u+len v+len a.sum+len b.sum+len e+len n+1)+2*pass n a+2*pass n b+
      8*(len u+len v+len (width y)+1)
def fieldBits (d : Data) : Nat :=
  let (u,v,a,b) := OPAC.CrankPath.fields d
  let k := max u v - 1
  readCrank k a+emitCrank k (OPAC.CrankPath.digits k a)+readCrank k b+emitCrank k (OPAC.CrankPath.digits k b)+
    8*(len u+len v+1)
def chargeInBits (r : Bool) (n : Nat) (x : Shape) : Nat :=
  if r then readRank n x else splitBits x+fieldBits (Data.encode x)
def emitBits (r : Bool) (n : Nat) (p : Word) : Nat :=
  if r then emitRank p else
  match p with
  | [] => 1
  | (a,b)::q =>
    let d := OPAC.CrankPath.restore n (OPAC.CrankPath.frameOf a b q)
    joinBits n d+fieldBits d

theorem onesLe {n h u : Nat} (b : u≤n) : onesBits u≤(n+1)*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have := tiny (n:=n) (h:=h) (x:=u) (by omega)
  have m : u*(4*len u+4)≤n*wide n h := Nat.mul_le_mul b (by omega)
  have z : (n+1)*wide n h=n*wide n h+wide n h := by grind
  unfold onesBits;omega
theorem widthLow {n : Nat} {x : Shape} (f : Low n x) : width x≤n := by
  cases x with
  | nil => simp [width]
  | cons a l => exact f.2 a (by simp)
/-- Room for a conversion. -/
def turnCost (n : Nat) := n*(2*n+1)+22*n+30
theorem splitBitsLe {n h : Nat} {x : Shape} (v : IsPart x) (s : x.sum≤n) :
    splitBits x≤turnCost n*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have f := partLow v s
  have fa : Low n (strip x) := filterLow f _
  have u : ones x≤n := Nat.le_trans List.count_le_length f.1
  have fz : Low n (upper (ones x) (strip x)) := by
    have g := filterLow fa (fun i => ones x<i)
    unfold upper
    refine ⟨by rw [List.length_map];exact g.1,?_⟩
    intro w m
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp m
    have := g.2 y q;omega
  have fy := cutLow fz
  have vz := (splitSpec (stripSpec v).1 (ones x)).1
  have vy := (OPAC.cap (cutSpec vz).1).1
  have cy := conjugation _ vy
  have sy : (cut (upper (ones x) (strip x))).sum≤n := by
    have e := (cutSpec vz).2.2.1
    have a : ∀ (l : List Nat) (q : Nat), (upper q l).sum≤l.sum := by
      intro l q
      induction l with
      | nil => simp [upper]
      | cons c l ih =>
        unfold upper at ih ⊢
        rw [List.filter_cons];split
        · simp only [List.map_cons,List.sum_cons];omega
        · simp only [List.sum_cons];omega
    have b := a (strip x) (ones x)
    have c : (strip x).sum≤x.sum := by
      unfold strip
      generalize x=l
      induction l with
      | nil => simp
      | cons c l ih => rw [List.filter_cons];split <;> simp only [List.sum_cons] <;> omega
    omega
  have fc := partLow cy.1 (n:=n) (by rw [cy.2.2.1];exact sy)
  have p1 := passLe (h:=h) (q:=1) f (by omega)
  have p2 := passLe (h:=h) (q:=ones x) fa (by omega)
  have p3 := passLe (h:=h) (q:=ones x) fz (by omega)
  have p4 := passLe (h:=h) (q:=1) fc (by omega)
  have wy := widthLow fy
  have t := transLe (h:=h) fy (width (cut (upper (ones x) (strip x))))
  have t' := Nat.mul_le_mul_right ((2*n+1)*wide n h) wy
  have l1 := tiny (n:=n) (h:=h) (x:=ones x) (by omega)
  have l2 := tiny (n:=n) (h:=h) (x:=width x) (by have := widthLow f;omega)
  have l3 := tiny (n:=n) (h:=h) (x:=(upper (ones x) (strip x)).length) (by have := fz.1;omega)
  have l4 := tiny (n:=n) (h:=h) (x:=width (cut (upper (ones x) (strip x)))) (by omega)
  have z : turnCost n*wide n h=n*((2*n+1)*wide n h)+22*(n*wide n h)+30*wide n h := by
    unfold turnCost;grind
  unfold splitBits
  dsimp only
  omega
theorem dataSize {d : Data} (h : d.ok) :
    let f := OPAC.CrankPath.fields d
    f.1≤d.size ∧ f.2.1≤d.size ∧ Low d.size f.2.2.1 ∧ Low d.size f.2.2.2 := by
  have nil : ∀ n, Low n ([]:List Nat) := fun n => ⟨by simp,by simp⟩
  cases d with
  | edge u a b =>
    have l := partLow (OPAC.cap h.2.1).1 (n:=(Data.edge u a b).size) (by simp only [Data.size];omega)
    cases b <;> simp only [OPAC.CrankPath.fields]
    · exact ⟨by simp only [Data.size];omega,by omega,l,nil _⟩
    · exact ⟨by omega,by simp only [Data.size];omega,nil _,l⟩
  | core u a v b e =>
    obtain ⟨p,s,q,t⟩ := h
    simp only [OPAC.CrankPath.fields]
    refine ⟨?_,?_,partLow (OPAC.cap s.1).1 ?_,partLow (OPAC.cap t.1).1 ?_⟩ <;> simp only [Data.size] <;> omega
theorem fieldLe {n h : Nat} {d : Data} (o : d.ok) (s : d.size≤n) :
    fieldBits d≤(n*(6*n+4)+7)*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have b := dataSize o
  unfold fieldBits
  generalize OPAC.CrankPath.fields d=f at b ⊢
  obtain ⟨u,v,x,y⟩ := f
  dsimp only at b ⊢
  have up : ∀ l, Low d.size l → Low n l := fun l f => ⟨by have := f.1;omega,fun v m => by have := f.2 v m;omega⟩
  have k : max u v-1≤n := by omega
  obtain ⟨a1,a2⟩ := readCrankLe (h:=h) k (up _ b.2.2.1)
  obtain ⟨b1,b2⟩ := readCrankLe (h:=h) k (up _ b.2.2.2)
  have m1 := Nat.mul_le_mul_right ((2*n+1)*wide n h) k
  have m2 := Nat.mul_le_mul_right ((n+1)*wide n h) k
  have l1 := tiny (n:=n) (h:=h) (x:=u) (by omega)
  have l2 := tiny (n:=n) (h:=h) (x:=v) (by omega)
  have z : (n*(6*n+4)+7)*wide n h=2*(n*((2*n+1)*wide n h))+2*(n*((n+1)*wide n h))+7*wide n h := by grind
  omega
theorem joinBitsLe {n h : Nat} {d : Data} (o : d.ok) (s : d.size≤n) :
    joinBits n d≤turnCost n*wide n h := by
  have r := wideRoom n h
  have : 16≤small n h := by unfold small;omega
  have z : turnCost n*wide n h=n*((2*n+1)*wide n h)+22*(n*wide n h)+30*wide n h := by
    unfold turnCost;grind
  have z1 : (n+1)*wide n h=n*wide n h+wide n h := by grind
  cases d with
  | edge u a b =>
    simp only [Data.size] at s
    have fa := partLow (OPAC.cap o.2.1).1 (n:=n) (by omega)
    have p := passLe (h:=h) (q:=u) fa (by omega)
    have q := onesLe (h:=h) (show u≤n by omega)
    have l := tiny (n:=n) (h:=h) (x:=u) (by omega)
    simp only [joinBits];omega
  | core u a v b e =>
    obtain ⟨pu,sa,pv,tb⟩ := o
    simp only [Data.size] at s
    have fa := partLow (OPAC.cap sa.1).1 (n:=n) (by omega)
    have fb := partLow (OPAC.cap tb.1).1 (n:=n) (by omega)
    have ad := addSpec tb pv e
    have vy := (OPAC.cap ad.1).1
    have sy : (Crank.add b e).sum≤n := by omega
    have fy := partLow vy (n:=n) sy
    have cy := conjugation _ vy
    have fc : Low n (pad v (conjugate (Crank.add b e))) := by
      -- the padded list is a list of `v` parts, each at most one more than a part of `y'`
      have lc : (conjugate (Crank.add b e)).length≤v := by
        have w := (OPAC.cap ad.1).2
        have j := (conjAux _ _ vy rfl).2.2.1
        unfold conjugate at *
        omega
      have g := partLow cy.1 (n:=n) (by rw [cy.2.2.1];exact sy)
      unfold pad
      refine ⟨by simp only [List.length_append,List.length_map,List.length_replicate];omega,?_⟩
      intro w m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
        have := memSum k
        rw [cy.2.2.1] at this
        change c+1≤n
        omega
      · have := List.eq_of_mem_replicate m
        omega
    have wy := widthLow fy
    have p1 := passLe (h:=h) (q:=1) fb (by omega)
    have p2 := passLe (h:=h) (q:=u) fc (by omega)
    have p3 := passLe (h:=h) (q:=u) fa (by omega)
    have p4 := passLe (h:=h) (q:=n) fa (by omega)
    have p5 := passLe (h:=h) (q:=n) fb (by omega)
    have q1 := onesLe (h:=h) (show u≤n by omega)
    have q2 := onesLe (h:=h) (show e≤n by omega)
    have t := transLe (h:=h) fy (width (Crank.add b e))
    have t' := Nat.mul_le_mul_right ((2*n+1)*wide n h) wy
    have l1 := tiny (n:=n) (h:=h) (x:=u) (by omega)
    have l2 := tiny (n:=n) (h:=h) (x:=v) (by omega)
    have l3 := tiny (n:=n) (h:=h) (x:=u*v) (by omega)
    have l4 := tiny (n:=n) (h:=h) (x:=a.sum) (by omega)
    have l5 := tiny (n:=n) (h:=h) (x:=b.sum) (by omega)
    have l6 := tiny (n:=n) (h:=h) (x:=e) (by omega)
    have l7 := tiny (n:=n) (h:=h) (x:=n) (by omega)
    have l8 := tiny (n:=n) (h:=h) (x:=width (Crank.add b e)) (by omega)
    have tt : times u v≤wide n h := Nat.mul_le_mul l1 l2
    simp only [joinBits]
    omega
#print axioms splitBitsLe
#print axioms joinBitsLe
end OPAC.Bits
