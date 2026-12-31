import Fibre
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y : Type}

def pairs (l : List X) (f : X → List Y) := l.flatMap fun i => (f i).map (i,·)
theorem pairMem {l : List X} {f : X → List Y} {p : X × Y} :
    p ∈ pairs l f ↔ p.1 ∈ l ∧ p.2 ∈ f p.1 := by
  rcases p with ⟨u,v⟩
  simp [pairs]
theorem ndPairs {l : List X} {f : X → List Y} (d : l.Nodup)
    (k : ∀ x, (f x).Nodup) : (pairs l f).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp d
    change ((f a).map (a,·) ++ pairs l f).Nodup
    apply List.nodup_append.mpr
    refine ⟨ndmap (k a) (by intro x y h;exact congrArg Prod.snd h),ih n,?_⟩
    intro p hp q hq eq
    subst q
    rcases List.mem_map.mp hp with ⟨x,_,rfl⟩
    exact ne (pairMem.mp hq).1
theorem pairSum (l : List X) (f : X → List Y) (g : X × Y → Int) :
    total (pairs l f) g = total l (fun x => total (f x) fun y => g (x,y)) := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    have ap (a b : List (X × Y)) : total (a++b) g= total a g + total b g := by
      simp [total,List.sum_append]
    change total ((f x).map (x,·) ++ pairs l f) g = _
    rw [ap,ih,totalMap,step]

theorem onePoint {l : List X} (nd : l.Nodup) {x : X} (mem : x ∈ l)
    (f : X → Int) (zero : ∀ i ∈ l, i ≠ x → f i=0) :
    total l f = f x := by
  have v : total (l.erase x) f = 0 := by
    rw [byTerms (l.erase x) (f:=f) (g:=fun _ => 0) (by
      intro i hi; obtain ⟨h,k⟩ := nd.mem_erase_iff.mp hi;exact zero i k h),totalConst]
    simp
  have p : total l f = total (x::l.erase x) f := permSum ((List.perm_cons_erase mem).map f)
  rw [p,step,v,Int.add_zero]

def limit (C : Int → Int) (N : Nat) :=
  ∀ i : Int, i < -(N:Int) ∨ (N:Int)<i → C i=0
def finite (C : Int → Int) := ∃ N, limit C N
def span (N : Nat) : List Int := (List.range (2*N+1)).map (fun i : Nat => (i:Int)-N)
theorem spanMem {N : Nat} {m : Int} : m ∈ span N ↔ -(N:Int)≤m ∧ m≤N := by
  simp only [span,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  · intro h;exact ⟨(m+N).toNat,by omega,by omega⟩
theorem ndSpan (N : Nat) : (span N).Nodup :=
  ndmap List.nodup_range (by intro i j e;omega)

abbrev Copy (C : Int → Int) := {x : Int × Nat // (x.2:Int) < C x.1}
def raw (C : Int → Int) (N : Nat) :=
  pairs (span N) (fun m => List.range (C m).toNat)
theorem rawMem {C : Int → Int} {N : Nat} (l : limit C N) (x : Int × Nat) :
    x ∈ raw C N ↔ (x.2:Int) < C x.1 := by
  rw [raw,pairMem,spanMem,List.mem_range]
  by_cases h : x.1 < -(N:Int) ∨ (N:Int)<x.1
  · have := l _ h;omega
  · omega

theorem ndAttach {l : List X} {P : X → Prop} (nd : l.Nodup) (f : ∀ i ∈ l, P i) :
    (l.attachWith P f).Nodup := by
  induction l with
  | nil => simp
  | cons x k ih =>
    rw [List.nodup_cons] at nd
    rw [List.attachWith_cons,List.nodup_cons]
    exact ⟨fun h => nd.1 ((List.mem_attachWith _ _).mp h),ih nd.2 _⟩

def copies (C : Int → Int) {N : Nat} (l : limit C N) : Enum (Copy C) where
  all := (raw C N).attachWith _ fun x hx => (rawMem l x).mp hx
  full x := (List.mem_attachWith _ x).mpr ((rawMem l _).mpr x.property)
  nodup := by
    have nd : (raw C N).Nodup := ndPairs (ndSpan _) (fun _ => List.nodup_range)
    exact ndAttach nd _
theorem copiesSum (C : Int → Int) {N : Nat} (l : limit C N) (g : Int × Nat → Int) :
    total (copies C l).all (fun x => g x.val) =
      total (span N) (fun m => total (List.range (C m).toNat) (fun i => g (m,i))) := by
  rw [← pairSum]
  unfold total
  exact congrArg List.sum (List.attachWith_map_val _)
theorem copyCount (C : Int → Int) {N : Nat} (l : limit C N)
    (pos : ∀ z, 0≤C z) (m : Int) :
    num (copies C l) (fun x => x.val.1=m) = C m := by
  unfold num
  rw [copiesSum C l (fun p => ind (p.1=m))]
  simp only [totalConst,List.length_range]
  by_cases h : m ∈ span N
  · rw [onePoint (ndSpan _) h _ (by intro i _ ne; simp [ne])]
    simp;have := pos m;omega
  · rw [l m (by rw [spanMem] at h;omega)]
    rw [byTerms (span N) (g:=fun _ => 0) (by
      intro i hi
      have ne : i ≠ m := by intro e;exact h (e ▸ hi)
      simp [ne]),totalConst];simp

def mateNum (n s i : Nat) := if i<s then i else n-1-(i-s)
theorem mateBound (n s i : Nat) (hi : i<n) : mateNum n s i < n := by
  unfold mateNum;split <;> omega
theorem mateInv (n s i : Nat) (hi : i<n) : mateNum n s (mateNum n s i)=i := by
  unfold mateNum;split;· rfl
  split <;> omega
theorem mateFix (n s i : Nat) (hi : i<n) (par : n%2=s%2) :
    mateNum n s i=i ↔ i<s := by unfold mateNum;split <;> omega

variable {C : Int → Int} {N : Nat}
def paired (sy : ∀ j, C (-j)=C j) (s : Nat) (x : Copy C) : Copy C :=
  ⟨(-x.val.1,if x.val.1=0 then mateNum (C 0).toNat s x.val.2 else x.val.2), by
    have h := x.property
    simp only [sy]
    split
    next t =>
      rw [t] at h ⊢
      have := mateBound (C 0).toNat s x.val.2 (by omega)
      omega
    next => exact h⟩
def centers (l : limit C N) (sy : ∀ j, C (-j)=C j) (s : Nat) : World (Copy C) where
  toEnum := copies C l
  wt x := x.val.1
  rev := paired sy s
  inv x := by
    apply Subtype.ext
    have h := x.property
    by_cases e : x.val.1=0
    · rw [e] at h
      exact Prod.ext (by simp [paired]) (by simp [paired,e,mateInv _ _ _ (show x.val.2<(C 0).toNat by omega)])
    · exact Prod.ext (by simp [paired]) (by simp [paired,e])
  flip _ := rfl
theorem centersHist (l : limit C N) (sy : ∀ j, C (-j)=C j) (s : Nat)
    (pos : ∀ j, 0 ≤ C j) : (centers l sy s).n = C :=
  funext (copyCount C l pos)


theorem lessCount (n s : Nat) :
    total (List.range n) (fun i => ind (i<s)) = (min n s : Nat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    have ap (l : List Nat) (a : Nat) (f : Nat → Int) :
        total (l++[a]) f = total l f + f a := by simp [total,List.sum_append]
    rw [ap,ih]
    by_cases e : n<s <;> simp [e] <;> omega

theorem centersFixed (l : limit C N) (sy : ∀ j, C (-j)=C j) (s : Nat)
    (cap : (s:Int)≤C 0) (par : (C 0).toNat%2=s%2) : (centers l sy s).s=s := by
  let test := fun x : Int × Nat => ind (x.1=0 ∧ x.2<s)
  have e : (centers l sy s).s = total (copies C l).all (fun x => test x.val) := by
    apply byTerms
    intro x _
    have h := x.property
    change ind (paired sy s x=x)=ind (x.val.1=0 ∧ x.val.2<s)
    congr 1
    apply propext
    rw [Subtype.ext_iff,Prod.ext_iff]
    by_cases he : x.val.1=0
    · rw [he] at h
      simp [paired,he,mateFix _ _ _ (show x.val.2 < (C 0).toNat by omega) par]
    · have ne : -x.val.1 ≠ x.val.1 := by omega
      simp [paired,he,ne]
  rw [e,copiesSum C l test]
  rw [onePoint (ndSpan N) (x:=0) (spanMem.mpr (by omega)) _ (by
    intro i _ ne
    simp [test,ne,ind,totalConst])]
  simp [test,lessCount]
  omega

theorem bounded (A : World X) : finite A.n := by
  let k := (A.all.map fun x => (A.wt x).natAbs).sum
  refine ⟨k,?_⟩
  intro i hi
  have bound (x : X) : (A.wt x).natAbs ≤ k := by
    let l := A.all.map fun x => (A.wt x).natAbs
    have h : (A.wt x).natAbs ∈ l := List.mem_map.mpr ⟨x,A.full x,rfl⟩
    change (A.wt x).natAbs ≤ l.sum
    clear_value l
    induction l with
    | nil => simp at h
    | cons z l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with e|g
      · omega
      · have := ih g;omega
  have E (x : X) : A.wt x≠i := by have := bound x;omega
  change total A.all (fun x => ind (A.wt x=i)) = _
  simp [E,ind,totalConst]

abbrev Idx (h : Nat) := {i : Nat // i < 2*h+1}
def indices (h : Nat) : Enum (Idx h) where
  all := (List.range (2*h+1)).attachWith _ (fun _ m => List.mem_range.mp m)
  nodup := ndAttach List.nodup_range _
  full i := (List.mem_attachWith _ _).mpr (List.mem_range.mpr i.property)

def backwards {h : Nat} (i : Idx h) : Idx h := ⟨2*h-i.val,by omega⟩
theorem backwardsInv {h : Nat} (i : Idx h) : backwards (backwards i) = i := by
  apply Subtype.ext; simp only [backwards];omega
def prodEnum (a : Enum X) (b : Enum Y) : Enum (X × Y) where
  all := pairs a.all (fun _ => b.all)
  nodup := ndPairs a.nodup fun _ => b.nodup
  full _ := pairMem.mpr ⟨a.full _, b.full _⟩

def shift (h : Nat) (b : Int) (i : Nat) : Int := ((i:Int)-(h:Int))*b
def slots (A : World X) (h : Nat) (b : Int) : World (X × Idx h) where
  toEnum := prodEnum A.toEnum (indices h)
  wt p := A.wt p.1 + shift h b p.2.val
  rev p := (A.rev p.1,backwards p.2)
  inv _ := Prod.ext (A.inv _) (backwardsInv _)
  flip p := by
    have e : ((backwards p.2).val:Int)-(h:Int) = -((p.2.val:Int)-(h:Int)) := by
      simp only [backwards]; have := p.2.property;omega
    simp only [A.flip,shift,e,Int.neg_mul];omega

/-- C is indexed by midpoint. Its value at j corresponds to the
coefficient c_(j-hb) in the paper. -/
def expand (h : Nat) (b : Int) (C : Int → Int) (m : Int) :=
  total (List.range (2*h+1)) fun i => C (m-shift h b i)
theorem slotsHist (A : World X) (h : Nat) (b : Int) :
    (slots A h b).n = expand h b A.n := by
  funext m
  change total (pairs A.all (fun _ => (indices h).all))
      (fun p => ind (A.wt p.1 + shift h b p.2.val=m)) = _
  rw [pairSum,totalSwap]
  have g : expand h b A.n m =
      total (indices h).all (fun i => A.n (m-shift h b i.val)) :=
    congrArg List.sum (List.attachWith_map_val (f:=fun i => A.n (m-shift h b i)) _).symm
  rw [g]
  apply byTerms
  intro i _
  apply byTerms
  intro x _
  change ind (A.wt x+shift h b i.val=m) = ind (A.wt x=m-shift h b i.val)
  congr 1
  apply propext;omega
theorem slotsFixed (A : World X) (h : Nat) (b : Int) :
    (slots A h b).s = A.s := by
  change total (pairs A.all (fun _ => (indices h).all))
    (fun p => ind ((A.rev p.1,backwards p.2)=p)) = _
  rw [pairSum]
  apply byTerms
  intro x _
  let z : Idx h := ⟨h,by omega⟩
  rw [onePoint (indices h).nodup ((indices h).full z) _ (by
    intro t _ ne
    have v : backwards t ≠ t := by
      intro c
      have q := congrArg Subtype.val c
      simp only [backwards] at q
      exact ne (Subtype.ext (by change t.val=h; omega))
    simp [v,ind])]
  have v : backwards z = z := Subtype.ext (by change 2*h-h=h; omega)
  simp [v]

theorem slotsLength (A : World X) (h : Nat) (b : Int) :
    (slots A h b).all.length = A.all.length*(2*h+1) := by
  change (pairs A.all (fun _ => (indices h).all)).length = _
  generalize A.all = l
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    change (((indices h).all.map (a,·)) ++ pairs l (fun _ => (indices h).all)).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul l.length (2*h+1)]
    have e : (indices h).all.length=2*h+1 := by simp only [indices,List.length_attachWith,List.length_range]
    rw [e,Nat.add_comm]


def width (h : Nat) (b : Int) : Int := (2*(h:Int)+1)*b
theorem widthPos {b : Int} (h : Nat) (pb : 0<b) : 0<width h b :=
  Int.mul_pos (by omega) pb
theorem consecutive (f : Nat → Int) (k : Nat) :
    total (List.range k) f - total (List.range k) (fun i => f (i+1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u (g : Nat → Int) :
        total (List.range (k+1)) g = total (List.range k) g + g k := by
      simp [List.range_succ,total,List.sum_append]
    rw [u,u];omega
theorem difference (h : Nat) (b : Int) (C : Int → Int) (m : Int) :
    expand h b C m - expand h b C (m-b) =
      C (m+h*b) - C (m+h*b-width h b) := by
  have f (i : Nat) : m-shift h b (i+1) = m-b-shift h b i := by
    simp only [shift,Int.natCast_succ,Int.sub_mul,Int.add_mul,Int.one_mul];omega
  have e := consecutive (fun i => C (m-shift h b i)) (2*h+1)
  have a : m-shift h b 0 = m+h*b := by simp [shift,Int.neg_mul, Int.sub_neg]
  have z : m-shift h b (2*h+1) = m+h*b-width h b := by
    simp only [shift, width,Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.sub_mul,show ((2:Nat):Int)=2 from rfl]
    omega
  simp only [f] at e
  have k : m-b-shift h b (2*h) = m+h*b-width h b := (f _).symm.trans z
  unfold expand
  rw [a,k] at e
  exact e

theorem diffUnique {P : Int} (pos : 0<P) {F G : Int → Int}
    (u : finite F) (v : finite G)
    (eq : ∀ m, F m - F (m-P) = G m - G (m-P)) : F=G := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  suffices H : ∀ k : Nat, ∀ m : Int, m+k > a+b → F m=G m by
    funext m
    exact H ((a:Int)+b+1-m).toNat _ (by omega)
  intro k
  induction k with
  | zero =>
    intro m h
    rw [ha m (by omega),hb m (by omega)]
  | succ k ih =>
    intro m h
    have l := ih (m+P) (by omega)
    have r := eq (m+P)
    rw [Int.add_sub_cancel] at r
    omega

theorem expandInjective {h : Nat} {b : Int} (pos : 0<b) {F G : Int → Int}
    (u : finite F) (v : finite G) (eq : expand h b F=expand h b G) : F=G := by
  apply diffUnique (widthPos h pos) u v
  intro m
  have f := difference h b F (m-h*b)
  rw [eq,difference,Int.sub_add_cancel] at f
  exact f.symm

theorem reflectExpand (h : Nat) (b : Int) (F : Int → Int) (m : Int) :
    expand h b (fun i => F (-i)) m = expand h b F (-m) := by
  have u (f : Int → Int) (i : Int) :
      expand h b f i = total (indices h).all (fun x => f (i-shift h b x.val)) :=
    congrArg List.sum (List.attachWith_map_val (f:=fun t => f (i-shift h b t)) _).symm
  let r : Bij (Idx h) (Idx h) := ⟨backwards,backwards,backwardsInv,backwardsInv⟩
  rw [u,u,changeVar (indices h) (indices h) r]
  apply byTerms
  intro i _
  change F (-(m-shift h b (backwards i).val)) = _
  have e : ((backwards i).val:Int)-(h:Int) = -((i.val:Int)-(h:Int)) := by
    simp only [backwards];omega
  simp only [shift,e,Int.neg_mul]
  congr 1;omega

theorem centerSymm (A : World X) (h : Nat) (b : Int) (pb : 0<b)
    (f : finite C) (e : A.n = expand h b C) : ∀ i, C (-i)=C i := by
  have u : finite (fun j => C (-j)) := by
    obtain ⟨k,t⟩ := f
    exact ⟨k,fun i l => t _ (by omega)⟩
  have v := expandInjective (h:=h) pb u f (funext fun i => by
    rw [reflectExpand,← e,A.evenN])
  exact fun i => congrFun v i

def Layout (A : World X) (B : World Y) (h : Nat) (b : Int) := World.Iso A (slots B h b)
def Intervals (A : World X) (h : Nat) (b : Int) :=
  ∃ (Y : Type) (B : World Y), Nonempty (Layout A B h b)

theorem layoutData {A : World X} {B : World Y} {h : Nat} {b : Int} (D : Layout A B h b) :
    A.n=expand h b B.n ∧ A.s=B.s := by
  obtain ⟨w,r⟩ := World.Iso.invariants A (slots B h b) D
  rw [slotsHist] at w
  rw [slotsFixed] at r
  exact ⟨w,r⟩

theorem centralParity {A : World X} {B : World Y} (eq : A.n=B.n) :
    A.s%2=B.s%2 := by
  have a := A.split0 true
  have b := B.split0 true
  rw [eq] at a
  omega

theorem criterion (A : World X) (h : Nat) (b : Int) (pb : 0<b)
    (f : finite C) (e : A.n = expand h b C) :
    Intervals A h b ↔ (∀ m, 0≤C m) ∧ A.s≤C 0 := by
  constructor
  · rintro ⟨Y,B,⟨D⟩⟩
    obtain ⟨eq,fixed⟩ := layoutData D
    rw [expandInjective pb f (bounded B) (e.symm.trans eq),fixed]
    exact ⟨fun _ => numPos _ _,B.capacity⟩
  · rintro ⟨pos,cap⟩
    have sy := centerSymm A h b pb f e
    obtain ⟨K,w⟩ := f
    let V := centers w sy (C 0).toNat
    have c0 := pos 0
    have ss : V.s=C 0 := by
      unfold V
      rw [centersFixed w sy _ (by omega) rfl];omega
    have parity : A.s%2=C 0%2 := by
      have d : A.n=(slots V h b).n := by rw [slotsHist,show V.n=C from centersHist _ _ _ pos,e]
      have y := centralParity d
      rw [slotsFixed,ss] at y
      exact y
    have ns : 0≤A.s := numPos _ _
    let U := centers w sy A.s.toNat
    refine ⟨Copy C, U, ⟨World.classify _ _ ?_ ?_⟩⟩
    · rw [slotsHist,show U.n=C from centersHist _ _ _ pos,e]
    · rw [slotsFixed, show U.s=A.s.toNat from centersFixed _ _ _ (by omega) (by omega)]
      omega

#print axioms criterion

