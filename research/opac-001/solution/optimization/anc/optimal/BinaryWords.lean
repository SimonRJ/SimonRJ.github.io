import WordProfile
namespace OPAC.Words
open OPAC.Fibre OPAC.Variation.Perm Classical
noncomputable section
abbrev R := Int × Int × Int
def good (n : Nat) (x : R) := 0≤x.1 ∧ x.1<x.2.1 ∧ x.2.1<x.2.2 ∧ x.2.2<n
def val (x : R) := x.1+x.2.1+x.2.2
def box (n : Nat) := pairs (span n) (fun _ => pairs (span n) (fun _ => span n))
def raw3 (n : Nat) (f : R → Prop) := (box n).filter fun x => decide (good n x ∧ f x)
theorem mem (n : Nat) (f : R → Prop) (x : R) : x ∈ raw3 n f ↔ good n x ∧ f x := by
  rw [raw3,List.mem_filter,decide_eq_true_eq];simp only [box,pairMem,spanMem,good]
  exact ⟨fun a => a.2,fun a => ⟨by omega,a⟩⟩
theorem nd (n : Nat) (f : R → Prop) : (raw3 n f).Nodup :=
  (ndPairs (ndSpan n) (fun _ => ndPairs (ndSpan n) (fun _ => ndSpan n))).filter _
def fiber3 (n : Nat) (t : Int) := raw3 n (fun x => val x=t)
def H (n : Nat) (t : Int) : Int := (fiber3 n t).length
def lower (n : Nat) (t : Int) := max 1 (t-n)
def len (n : Nat) (t : Int) := max 0 ((t-1)/2-lower n t+1)
def up (x : R) : R := (x.1+1,x.2.1+1,x.2.2+1)
def edge (n : Nat) (t : Int) (i : Nat) : R := (0,lower n t+i,t-(lower n t+i))
theorem recH (n : Nat) (t : Int) :
    H (n+1) t = H n (t-3) + len n t := by
  let a := (fiber3 n (t-3)).map up
  let b := (List.range (len n t).toNat).map (edge n t)
  have ma (x : R) : x ∈ a ↔ good (n+1) x ∧ val x=t ∧ x.1>0 := by
    simp only [a,List.mem_map,fiber3,mem,good,val,up,Prod.ext_iff]
    constructor
    · rintro ⟨y,h,e⟩;omega
    · intro h;exact ⟨(x.1-1,x.2.1-1,x.2.2-1),by simp only;omega⟩
  have mb (x : R) : x ∈ b ↔ good (n+1) x ∧ val x=t ∧ x.1=0 := by
    simp only [b,List.mem_map,List.mem_range,edge,Prod.ext_iff,len,lower,good,val]
    constructor
    · rintro ⟨i,h,e⟩;omega
    · intro h;exact ⟨(x.2.1-max 1 (t-n)).toNat,by omega⟩
  have d : (a++b).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ndmap (nd _ _) ?_,ndmap List.nodup_range ?_,?_⟩
    · intro x y e;simp only [up,Prod.ext_iff] at e ⊢;omega
    · intro i j e;simp only [edge,Prod.ext_iff] at e;omega
    · intro x hx y hy e;subst y;rw [ma] at hx;rw [mb] at hy;omega
  have eq := (List.perm_ext_iff_of_nodup (nd (n+1) (fun x => val x=t)) d).mpr (by
    intro x;rw [mem,List.mem_append,ma,mb];unfold good;omega)
  have u := eq.length_eq
  simp only [a,b,List.length_append,List.length_map,List.length_range] at u
  unfold fiber3 at u
  unfold H fiber3
  have : 0≤len n t := by unfold len;omega
  omega
theorem zeroH (n : Nat) (t : Int) (ht : t<3) : H n t=0 := by
  have e : fiber3 n t=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x;rw [fiber3,mem];unfold good val;omega
  simp [H,e]
theorem stepW (t : Int) : ways (t-3)-ways (t-6)=max 0 ((t-1)/2)-max 0 ((t-2)/2) := by
  unfold ways
  split <;> split <;> omega
theorem stepL (t : Int) (n : Nat) (ht : 2*t≤3*(n:Int)) :
    len n t-len n (t-1) = max 0 ((t-1)/2)-max 0 ((t-2)/2) -
      (max 0 ((t-n)/2)-max 0 ((t-3-n+1)/2)) := by
  unfold len lower
  by_cases h : t≤n+1
  · rw [Int.max_eq_left (by omega : t-(n:Int)≤1),Int.max_eq_left (by omega : t-1-(n:Int)≤1)];omega
  · rw [Int.max_eq_right (by omega : 1≤t-(n:Int)),Int.max_eq_right (by omega : 1≤t-1-(n:Int))];omega
theorem derivative (n : Nat) (t : Int) (ht : 2*t≤3*(n:Int)-3) :
    H n t-H n (t-1)=ways (t-3)-max 0 ((t-n+1)/2) := by
  induction n generalizing t with
  | zero => rw [zeroH _ _ (by omega),zeroH _ _ (by omega)];unfold ways;split <;> omega
  | succ n ih =>
    have e := ih (t-3) (by omega)
    rw [recH,recH,show t-1-3=t-3-1 by omega]
    have l := stepL t n (by omega)
    have w := stepW t
    rw [show t-3-3=t-6 by omega] at e
    omega
noncomputable section
abbrev Word (h : Nat) := {x : R // good (2*h+1) x}
def mirror (h : Nat) (x : R) : R := (2*h-x.2.2,2*h-x.2.1,2*h-x.1)
def reflect {h : Nat} (x : Word h) : Word h :=
  ⟨mirror h x.val,by have := x.property;unfold good at *;unfold mirror;simp only;omega⟩
def space (h : Nat) : World (Word h) where
  all := (raw3 (2*h+1) (fun _ => True)).attachWith _ fun x hx => ((mem _ _ _).mp hx).1
  full x := (List.mem_attachWith _ x).mpr ((mem _ _ _).mpr ⟨x.property,trivial⟩)
  nodup := ndAttach (nd _ _) _
  wt x := val x.val-3*h
  rev := reflect
  inv x := by apply Subtype.ext;simp only [reflect,mirror,Prod.ext_iff];omega
  flip x := by simp only [reflect,mirror,val];omega
theorem measure (h : Nat) (f : R → Prop) :
    num (space h).toEnum (fun x => f x.val) = ((raw3 (2*h+1) f).length:Int) := by
  rw [numLen]
  let l := (space h).all.filter (fun x => decide (f x.val))
  have d : (l.map Subtype.val).Nodup := ndmap ((space h).nodup.filter _) fun _ _ e => Subtype.ext e
  have eq := (List.perm_ext_iff_of_nodup d (nd (2*h+1) f)).mpr (by
    intro x;rw [List.mem_map,mem]
    constructor
    · rintro ⟨y,a,rfl⟩
      rw [List.mem_filter,decide_eq_true_eq] at a
      exact ⟨y.property,a.2⟩
    · intro a
      exact ⟨⟨x,a.1⟩,List.mem_filter.mpr ⟨(space h).full _,decide_eq_true a.2⟩,rfl⟩)
  have le := eq.length_eq
  rw [List.length_map] at le
  exact congrArg (fun n : Nat => (n:Int)) le
theorem hist (h : Nat) (i : Int) : (space h).n i = H (2*h+1) (i+3*h) := by
  rw [←show num (space h).toEnum (fun x => val x.val=i+3*h) = H (2*h+1) (i+3*h) from measure h (fun x => val x=i+3*h)]
  apply byTerms
  intro x _
  change ind (val x.val-3*h=i) = _
  rw [Int.sub_eq_iff_eq_add]
theorem fixes (h : Nat) : (space h).s=h := by
  let f := fun x : R => mirror h x=x
  have e : (space h).s=num (space h).toEnum (fun x => f x.val) := by
    apply byTerms;intro x _
    change ind (reflect x=x) = _
    rw [Subtype.ext_iff];rfl
  rw [e,measure]
  let k := fun i : Nat => ((i:Int),(h:Int),2*(h:Int)-i)
  have d : ((List.range h).map k).Nodup := ndmap List.nodup_range (by intro i j e;simp [k] at e;omega)
  have eq := (List.perm_ext_iff_of_nodup (nd (2*h+1) f) d).mpr (by
    intro x;rw [mem,List.mem_map]
    simp only [good,f,mirror,Prod.ext_iff,k,List.mem_range]
    constructor
    · intro a;exact ⟨x.1.toNat,by omega⟩
    · rintro ⟨i,h1,h2⟩;omega)
  simpa using congrArg Int.ofNat eq.length_eq
set_option maxHeartbeats 2000000
theorem arith (h u : Int) (hu : 0<u) (hi : u≤h) (he : 2≤h) (hm : h%3≠1) :
    ways (2*h+u-3)-ways (2*h-u-3)+ways (u-4)=u/2 := by
  have a : h=3*(h/3) ∨ h=3*(h/3)+2 := by omega
  have b : u=6*(u/6) ∨ u=6*(u/6)+1 ∨ u=6*(u/6)+2 ∨ u=6*(u/6)+3 ∨ u=6*(u/6)+4 ∨ u=6*(u/6)+5 := by omega
  generalize h/3 = i at a
  generalize u/6 = j at b
  clear hm
  rcases a with rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold ways <;> split <;> split <;> split <;> omega
theorem diff3 (h : Nat) (t : Int) (he : 2≤h) (ht : t≤3*(h:Int)) (hm : (h:Int)%3≠1) :
    ways (t-3)-max 0 ((t-(2*(h:Int)+1)+1)/2)=coeff h (t-2*h)-coeff h (t-4*h-1) := by
  unfold coeff
  by_cases b : t≤2*(h:Int)
  · rw [show 2*(h:Int)-3-↑(t-2*h).natAbs=t-3 by omega]
    rw [show ways (2*(h:Int)-3-↑(t-4*h-1).natAbs)=0 from ite_eq_left (by omega)]
    omega
  · rw [show 2*(h:Int)-3-↑(t-2*h).natAbs=2*h-(t-2*h)-3 by omega,
        show 2*(h:Int)-3-↑(t-4*h-1).natAbs=t-2*h-4 by omega,
        show t-3=2*h+(t-2*h)-3 by omega]
    have e := arith h (t-2*h) (by omega) (by omega) (by omega) hm
    omega
theorem telescope (f : Int → Int) (x : Int) (n : Nat) :
    total (List.range n) (fun i => f (x-i)) - total (List.range n) (fun i => f (x-1-i)) =
    f x - f (x-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
    rw [show x-1-n=x-↑(n+1) by omega]
    omega
theorem tel (h : Nat) (t : Int) :
    expand h 1 (coeff h) (t-3*h)-expand h 1 (coeff h) (t-1-3*h)=
    coeff h (t-2*h)-coeff h (t-4*h-1) := by
  have f (x : Int) : expand h 1 (coeff h) x =
      total (List.range (2*h+1)) (fun i => coeff h (x+h-i)) := by
    apply byTerms;intro i _;unfold shift;rw [Int.mul_one];congr 1;omega
  rw [f,f,show t-1-3*h+h=t-3*h+h-1 by omega,telescope,
    show t-3*h+h=t-2*h by omega,show t-2*h-↑(2*h+1)=t-4*h-1 by omega]
theorem formula (h : Nat) (he : 2≤h) (hm : (h:Int)%3≠1) :
    (space h).n=expand h 1 (coeff h) := by
  have low (t : Int) (ht : t≤3*(h:Int)) :
      H (2*h+1) t=expand h 1 (coeff h) (t-3*h) := by
    induction k : t.toNat generalizing t with
    | zero =>
      rw [zeroH _ _ (by omega)]
      have z := totalConst (List.range (2*h+1)) 0
      rw [Int.mul_zero] at z
      rw [←z];apply byTerms;intro i _
      unfold coeff ways shift;rw [Int.mul_one];split <;> omega
    | succ n ih =>
      have e := ih (t-1) (by omega) (by omega)
      have a := derivative (2*h+1) t (by omega)
      rw [show ((2*h+1:Nat):Int)=2*(h:Int)+1 by omega,diff3 h t he ht hm,←tel] at a
      omega
  have half (x : Int) (hx : x≤0) : (space h).n x=expand h 1 (coeff h) x := by
    rw [hist,low _ (by omega),Int.add_sub_cancel]
  funext x
  by_cases b : x≤0
  · exact half _ b
  · have e := half (-x) (by omega)
    rw [World.evenN,←reflectExpand] at e
    have sy : (fun i => coeff h (-i)) = coeff h := by funext i;unfold coeff;rw [Int.natAbs_neg]
    rw [sy] at e;exact e
theorem binaryWords (h m : Nat) (pos : 1≤m) (cases : h=3*m ∨ h+1=3*m) :
    Bounds (space h) h m ∧ Optimal (space h) h m :=
  triples (A:=space h) ⟨(0,1,2),by unfold good;simp only;omega⟩ pos cases
    (formula h (by omega) (by omega)) (fixes h)
#print axioms binaryWords
