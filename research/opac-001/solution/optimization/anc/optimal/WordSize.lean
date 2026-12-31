import BinaryWords
namespace OPAC.Words
open OPAC.Fibre OPAC.Variation.Perm
def two (n : Nat) := pairs (List.range n) List.range
def three (n : Nat) := pairs (List.range n) two
def ascending (x : Nat × Nat × Nat) : R := (x.2.2,x.2.1,x.1)
theorem size (h : Nat) : (space h).all.length = (three (2*h+1)).length := by
  let n := 2*h+1
  have d : ((three n).map ascending).Nodup := by
    apply ndmap (ndPairs List.nodup_range (fun _ => ndPairs List.nodup_range (fun _ => List.nodup_range)))
    intro x y e;simp only [ascending,Prod.ext_iff] at e ⊢;omega
  have u := (List.perm_ext_iff_of_nodup (nd n (fun _ => True)) d).mpr (by
    intro x;rw [mem,List.mem_map]
    simp only [three,two,pairMem,List.mem_range,ascending,good,Prod.ext_iff]
    constructor
    · intro a;exact ⟨(x.2.2.toNat,x.2.1.toNat,x.1.toNat),by simp only;omega⟩
    · rintro ⟨y,h1,h2⟩;exact ⟨by omega,trivial⟩)
  simpa only [space,List.length_attachWith,List.length_map] using u.length_eq
theorem count2 (n : Nat) : 2*((two n).length:Int)=n*((n:Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : (two (n+1)).length = (two n).length+n := by
      simp [two,pairs,List.range_succ]
    rw [e,Int.natCast_add,Int.natCast_succ];grind
theorem count3 (n : Nat) : 6*((three n).length:Int)=n*((n:Int)-1)*(n-2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : (three (n+1)).length = (three n).length+(two n).length := by
      simp [three,pairs,List.range_succ]
    rw [e,Int.natCast_add,Int.natCast_succ];have := count2 n;grind
theorem costFormula (h m : Nat) :
    price (space h) h m = 2*(modulus h-1)*((modulus h-1)*(modulus h-2)/6+m) := by
  unfold price
  rw [size]
  have e := count3 (2*h+1)
  change 6*((three (2*h+1)).length:Int)=modulus h*(modulus h-1)*(modulus h-2) at e
  have hp : 0<modulus h := by unfold modulus period;omega
  have f : ((three (2*h+1)).length:Int)/modulus h = (modulus h-1)*(modulus h-2)/6 := by
    conv => lhs; rw [← Int.mul_ediv_cancel_left ((three (2*h+1)).length:Int) (by decide : (6:Int)≠0),
      e,Int.ediv_ediv_of_nonneg (by decide),Int.mul_comm 6,←Int.ediv_ediv_of_nonneg (by omega),
      Int.mul_assoc,Int.mul_ediv_cancel_left _ (by omega)]
  rw [f]
#print axioms costFormula
