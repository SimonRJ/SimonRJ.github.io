import CorePositiveReduction
import CorePadding
namespace OPAC.Core.Charges
open List

abbrev Vector := Nat → Int
def ten (f : Vector) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9
def d (m : Nat) (x : Shape) (i : Nat) : Int :=
  ((track (βset (10*m) x) i).length:Int)-m

theorem uniformBase (m i : Nat) (u : i<10) : track (base (10*m)) i=base m := by
  apply ordered_eq (track_ordered (baseDesc _) i u) (baseDesc m)
  intro a
  rw [track_iff u,memBase,memBase]
  omega

theorem displayTotal (p : Nat → Shape) (f : Vector) (is : List Nat) :
    total f (is.flatMap fun i => (p i).map (fun a => a*10+i)) =
      total (fun i => total (fun b => f (b*10+i)) (p i)) is := by
  induction is with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,total_append,ih,total_cons]
    simp [total,Function.comp_def]

theorem totalTen (f : Vector) :
    total f (List.range 10)=ten f := by
  change total f [0,1,2,3,4,5,6,7,8,9]=_
  simp [total,ten,Int.add_assoc]

theorem runnerTotal {f : Vector} {s : Int} (a : Affine f s) (i : Nat) (u : i<10)
    (n : Nat) :
    2*total (fun b => f (b*10+i)) (base n) =
      2*f i*n+s*n*((n:Int)-1) := by
  induction n with
  | zero => simp [base,zeros,beads,total]
  | succ n ih =>
    rw [nextBase,total_cons,a i u,Int.mul_add,ih,Int.natCast_succ];grind

def chargeTerm (f : Vector) (s : Int) (m : Nat) (v : Vector) (i : Nat) :=
  2*f i*v i+s*v i*(v i-1)+2*s*m*v i

theorem contribution {f : Vector} {s : Int} (a : Affine f s) (i : Nat) (u : i<10)
    {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m) (c : Closed (beads x)) :
    2*total (fun b => f (b*10+i)) (track (βset (10*m) x) i) -
      2*total (fun b => f (b*10+i)) (track (base (10*m)) i) =
        chargeTerm f s m (d m x) i := by
  have h := (packed (βdesc v l)).mp ((closed_iff ..).mpr c)
  rw [uniformBase m i u,h i u,runnerTotal a i u,runnerTotal a i u]
  unfold chargeTerm d;grind

theorem tenCongr {f g : Vector} (e : ∀ i, i<10 → f i=g i) : ten f=ten g := by
  rw [←totalTen,←totalTen]
  exact congrArg List.sum (List.map_congr_left (fun i m => e i (List.mem_range.mp m)))

theorem twiceDifference (f g : Vector) :
    2*ten f-2*ten g = ten (fun i => 2*f i-2*g i) := by simp only [ten];omega

theorem tenCharge {f : Vector} {s : Int} (a : Affine f s)
    {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m) (c : Closed (beads x)) :
    2*total f (βset (10*m) x)-2*total f (base (10*m))=ten (chargeTerm f s m (d m x)) := by
  rw [total_perm _ (reassemble (βdesc v l)),total_perm _ (reassemble (baseDesc _)),
    display,display,displayTotal,displayTotal,totalTen,totalTen,twiceDifference]
  exact tenCongr (fun i u => contribution a i u v l c)

theorem units (l : Shape) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total_cons,ih,List.length_cons];omega

theorem chargeZero {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) : ten (d m x)=0 := by
  have h := tenCharge (f:=fun _ => 1) (s:=0) (by simp [Affine]) v l c
  rw [units,units,βlen l,lenBase] at h
  simp [ten,chargeTerm] at h
  unfold ten;omega

def size (v : Vector) : Int := ten fun i => 5*v i*v i + i*v i

theorem rawTerm (m : Nat) (v : Vector) (i : Nat) :
    chargeTerm raw 10 m v i=2*(5*v i*v i+i*v i)+(20*m-10)*v i := by
  unfold chargeTerm raw;grind

theorem tenLin (f v : Vector) (c : Int) :
    ten (fun i => 2*f i+c*v i) = 2*ten f+c*ten v := by
  unfold ten
  simp only [Int.mul_add];omega

theorem chargeSize {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) : (x.sum:Int)=size (d m x) := by
  have h := tenCharge (f:=raw) (s:=10) (by intro i _ b;unfold raw;omega) v l c
  have e : chargeTerm raw 10 m (d m x) =
      fun i => 2*(5*d m x i*d m x i+i*d m x i)+(20*m-10)*d m x i :=
    funext (rawTerm m (d m x))
  rw [βcharge l,e,tenLin,chargeZero v l c,Int.mul_zero] at h
  unfold size
  omega

def checker (v : Vector) : Int := v 0+v 2+v 4+v 6+v 8

theorem chargeBG {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) : bg x=checker (d m x) := by
  have h := tenCharge (f:=parity) (s:=0) (by intro i _ b;unfold parity;omega) v l c
  rw [parity_β l,ite_eq_left (by omega)] at h
  have q := chargeZero v l c
  simp [ten,chargeTerm,parity] at h
  unfold checker
  unfold ten at q
  omega

def five (v : Vector) (i : Nat) := v i+v (i+5)

theorem shadeCharge {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) (k : Nat) :
    2*content k x=ten (chargeTerm (shade ((k+4)%5)) 2 m (d m x)) := by
  have h := tenCharge (f:=shade ((k+10*m+4)%5)) (s:=2)
    (by intro i _ b;unfold shade;omega) v l c
  rw [shade_β l k,show (k+10*m+4)%5=(k+4)%5 by omega] at h
  omega

theorem chargeContent {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) (k : Nat) (u : k<5) :
    content k x-content (k+1) x=five (d m x) k := by
  have a := shadeCharge v l c k
  have b := shadeCharge v l c (k+1)
  have q := chargeZero v l c
  unfold ten at q
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    simp [ten,chargeTerm,shade,five] at a b ⊢ <;> omega

theorem chargeCrank {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) (r : x.sum%5=4) :
    crank x=1+five (d m x) 1+five (d m x) 2-2*five (d m x) 4 := by
  have a := chargeContent v l c 1 (by decide)
  have b := chargeContent v l c 2 (by decide)
  have f := chargeContent v l c 4 (by decide)
  have e : content 5 x=content 0 x := period x 0
  obtain ⟨p,q,t,y,z,h,w,g,j,k,u,r⟩ := crank_spec x r
  rw [show 1+1=2 by decide] at a
  rw [show 2+1=3 by decide] at b
  rw [show 4+1=5 by decide] at f
  omega

#print axioms chargeSize
#print axioms chargeBG
#print axioms chargeCrank
end OPAC.Core.Charges
