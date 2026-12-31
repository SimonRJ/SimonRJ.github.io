import Measure
namespace Strip
def zeroD : Digit := (1,0)
def atD (d : D) := d.headD zeroD
def small (d : D) := qty (atD d)/4
def base (m : Nat) := 8*m+1
def letter (m : Nat) : D → Nat
| [] => 0
| z::_ => 1+qty z%4+4*((m:Int)+2*z.2-z.1+1).toNat
theorem letterLt {m : Nat} {d : D} (v : narrow m 1 d) : letter m d<base m := by
  cases d with
  | nil => simp [letter,base]
  | cons z t =>
    rw [narrow] at v;unfold thin at v;rw [letter,base];omega
theorem splitEq {m : Nat} {d e : D} (v : shape d) (u : shape e)
    (a : narrow m 1 d) (b : narrow m 1 e)
    (r : letter m d=letter m e) (s : small d=small e) (t : d.tail=e.tail) : d=e := by
  cases d <;> cases e <;> simp only [letter,small,atD,List.headD_cons,List.tail_cons] at * <;> try omega
  case cons.cons z l y k =>
    obtain ⟨f,g⟩ := z;obtain ⟨i,j⟩ := y
    rw [narrow] at a b;rw [shape] at v u
    simp only [thin,qty,List.cons.injEq,Prod.ext_iff] at *
    have eq : f=i := by omega
    subst f; rw [Nat.add_left_cancel_iff] at r
    have ra := Int.toNat_of_nonneg (show 0≤(m:Int)+2*g-i+1 by omega)
    have rb := Int.toNat_of_nonneg (show 0≤(m:Int)+2*j-i+1 by omega)
    have hh := congrArg (fun t : Nat => (t:Int)) (Nat.eq_of_mul_eq_mul_left (by decide : 0<4) r)
    rw [ra,rb] at hh;exact ⟨⟨rfl,by clear r ra rb;omega⟩,t⟩
def sig4 (m : Nat) (d : D) (i : Nat) : Nat :=
  letter m d+base m*(letter m d.tail+base m*(letter m d.tail.tail+
    base m*(letter m d.tail.tail.tail+base m*i)))
def cap4 (m B : Nat) := base m*(base m*(base m*(base m*B)))
theorem digitBound {a b p B : Nat} (l : a<p) (t : b<B) : a+p*b<p*B := by
  have w := Nat.mul_le_mul_left p t
  rw [Nat.mul_succ] at w;omega
theorem digitEq {a b c d p : Nat} (l : a<p) (r : c<p) (e : a+p*b=c+p*d) : a=c ∧ b=d := by
  by_cases h : b=d
  · subst d;exact ⟨by omega,rfl⟩
  rcases Nat.lt_or_gt_of_ne h with t|t
  · have w := Nat.mul_le_mul_left p t; rw [Nat.mul_succ] at w;omega
  · have w := Nat.mul_le_mul_left p t; rw [Nat.mul_succ] at w;omega
theorem peelS {d : D} (s : shape d) : shape d.tail := by
  cases d with
  | nil => trivial
  | cons z t => cases z;exact s.2
theorem peelN {d : D} {m k : Nat} (s : narrow m (k+1) d) :
    narrow m 1 d ∧ narrow m k d.tail := by
  cases d with
  | nil => cases k <;> exact ⟨trivial,trivial⟩
  | cons z t => exact ⟨⟨s.1,trivial⟩,s.2⟩
abbrev tail4 (d : D) := d.tail.tail.tail.tail
theorem sigLt {m B k i : Nat} {d : D} (a : narrow m (k+4) d) (w : i<B) :
    sig4 m d i<cap4 m B := by
  obtain ⟨a,b⟩ := peelN a;obtain ⟨b,c⟩ := peelN b
  obtain ⟨c,e⟩ := peelN c;obtain ⟨e,_⟩ := peelN e
  exact digitBound (letterLt a) (digitBound (letterLt b) (digitBound (letterLt c) (digitBound (letterLt e) w)))
def pack (m B : Nat) : Nat → D → Nat → D
| 0,d,_ => d
| k+1,d,i =>
    pair (sig4 m d (i%B)) 0 ::
    pair (small d) (small d.tail) ::
    pair (small d.tail.tail) (small d.tail.tail.tail) ::
    pack m B k (tail4 d) (i/B)
theorem tailsN {m k : Nat} {d : D} (v : narrow m (k+4) d) : narrow m k (tail4 d) :=
  (peelN (peelN (peelN (peelN v).2).2).2).2
theorem tailsS {d : D} (v : shape d) : shape (tail4 d) := peelS (peelS (peelS (peelS v)))
theorem readSig {m k i j : Nat} {d e : D} (v : shape d) (u : shape e)
    (a : narrow m (k+4) d) (b : narrow m (k+4) e)
    (r : sig4 m d i=sig4 m e j)
    (p : small d=small e ∧ small d.tail=small e.tail)
    (q : small d.tail.tail=small e.tail.tail ∧ small d.tail.tail.tail=small e.tail.tail.tail)
    (t : tail4 d=tail4 e) : d=e ∧ i=j := by
  obtain ⟨a,c⟩ := peelN a;obtain ⟨c,f⟩ := peelN c;obtain ⟨f,g⟩ := peelN f;obtain ⟨g,_⟩ := peelN g
  obtain ⟨b,x⟩ := peelN b;obtain ⟨x,y⟩ := peelN x;obtain ⟨y,z⟩ := peelN y;obtain ⟨z,_⟩ := peelN z
  unfold sig4 at r
  obtain ⟨h,r⟩ := digitEq (letterLt a) (letterLt b) r
  obtain ⟨l,r⟩ := digitEq (letterLt c) (letterLt x) r
  obtain ⟨o,r⟩ := digitEq (letterLt f) (letterLt y) r
  obtain ⟨w,r⟩ := digitEq (letterLt g) (letterLt z) r
  exact ⟨splitEq v u a b h p.1 (splitEq (peelS v) (peelS u) c x l p.2
    (splitEq (peelS (peelS v)) (peelS (peelS u)) f y o q.1
    (splitEq (peelS (peelS (peelS v))) (peelS (peelS (peelS u))) g z w q.2 t))),r⟩
theorem unpack {m B k i j : Nat} {d e : D} (v : shape d) (u : shape e)
    (a : narrow m (4*k) d) (b : narrow m (4*k) e)
    (wi : i<B^k) (wj : j<B^k) (r : pack m B k d i=pack m B k e j) : d=e ∧ i=j := by
  induction k generalizing d e i j with
  | zero => rw [Nat.pow_zero] at wi wj;exact ⟨r,by omega⟩
  | succ k ih =>
    rw [Nat.mul_succ] at a b;rw [Nat.pow_succ] at wi wj
    have pos : B>0 := Nat.pos_of_mul_pos_left (by omega : 0<B^k*B)
    simp only [pack,List.cons.injEq,pairEq] at r
    obtain ⟨⟨r,_⟩,p,q,t⟩ := r
    obtain ⟨l,f⟩ := ih (tailsS v) (tailsS u) (tailsN a) (tailsN b)
      ((Nat.div_lt_iff_lt_mul pos).mpr wi) ((Nat.div_lt_iff_lt_mul pos).mpr wj) t
    obtain ⟨e1,e2⟩ := readSig v u a b r p q l
    exact ⟨e1,by have := Nat.mod_add_div i B;rw [f,e2,Nat.mod_add_div] at this;exact this.symm⟩
