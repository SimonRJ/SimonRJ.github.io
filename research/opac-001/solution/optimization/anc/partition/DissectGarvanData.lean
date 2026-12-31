import DissectGarvanBlock
import CrankSeriesAlgebra

/-! Coordinates for each term of Garvan's single sum. -/
namespace OPAC.Crank.JZ
noncomputable section
open Fibre
set_option maxHeartbeats 3000000

def exactList (d : Nat) (n : Int) := (xs d n).filter (fun a => decide ((a.sum:Int)=n))
theorem exactMem {a : Shape} {d : Nat} {n : Int} :
    a∈exactList d n ↔ Bare d a ∧ (a.sum:Int)=n := by
  simp only [exactList,List.mem_filter,xsMem,decide_eq_true_eq];grind

theorem exactSize (d : Nat) (n : Int) : ((exactList d n).length:Int)=P d n := by
  rw [P,blockSpec _ _ (by intro n h;unfold unit;split <;> omega),calcBlock,exactList]
  generalize xs d n=l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,step,unit,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem cumulative (n : Int) (l : 0≤n) : G 1 unit n=1 := by
  suffices h : ∀ k : Nat, ∀ i : Int, 0≤i → i<k → G 1 unit i=1 from h (n.toNat+1) n l (by omega)
  intro k
  induction k with
  | zero => intros;omega
  | succ k ih =>
    intro i a b
    rw [Gstep _ _ (by decide) _ a]
    by_cases e : i=0
    · rw [Gneg _ _ (by omega),e];rfl
    rw [ih _ (by omega) (by omega),unit,ite_eq_right e];rfl

theorem cumSize (d : Nat) (n : Int) : ((xs d n).length:Int)=G 1 (P d) n := by
  rw [P,Gblock _ _ _ (by decide),blockSpec _ _ (fun _ h => Gneg _ _ h),calcBlock]
  rw [byTerms _ (g:=fun _ => 1) (by
    intro x hx;exact cumulative _ (by have := (xsMem.mp hx).2;omega)),totalConst,Int.mul_one]

def rim (m : Nat) (n : Int) :=
  if m=0 then [] else (exactList m (n-m)).map (fun a => Data.edge m a true)

def middle (u m : Nat) (n : Int) := (xs u (n-energy u m)).flatMap fun a =>
    (xs (u+m) (n-energy u m-a.sum)).map fun b =>
      Data.core u a (u+m) b (n-energy u m-a.sum-b.sum).toNat

def coords (m : Nat) (n : Int) :=
  rim m n ++ (List.range n.toNat).flatMap (fun j => middle (j+1) m n)

theorem rimSize (m : Nat) (n : Int) :
    ((rim m n).length:Int)=if m=0 then 0 else P m (n-m) := by
  unfold rim
  split
  · rfl
  · rw [List.length_map,exactSize]

theorem middleSize (u m : Nat) (n : Int) : ((middle u m n).length:Int)=H u m n := by
  rw [middle,lenFlat,H,R,PP,Gblock _ _ _ (by decide),
    blockSpec _ _ (fun _ h => Gneg _ _ h),calcBlock]
  apply byTerms;intro a _
  rw [List.length_map,cumSize]

theorem coordSize (m : Nat) (n : Int) : ((coords m n).length:Int)=F m n := by
  rw [coords,List.length_append,Int.natCast_add,rimSize,lenFlat,F]
  simp only [middleSize]

theorem rimND (m : Nat) (n : Int) : (rim m n).Nodup := by
  unfold rim
  split
  · simp
  apply ndmap ((xsND _ _).filter _);intros;grind

theorem midND (u m : Nat) (n : Int) : (middle u m n).Nodup := by
  apply Dissect.ndFlat _ _ (xsND _ _)
  · intro a;apply ndmap (xsND _ _);intros;grind
  · intro a b x h g
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨z,_,e⟩ := List.mem_map.mp g
    exact (Data.core.inj e).2.1.symm

theorem coordsND (m : Nat) (n : Int) : (coords m n).Nodup := by
  refine List.nodup_append.mpr ⟨rimND _ _,Dissect.ndFlat _ _ List.nodup_range
    (fun _ => midND _ _ _) ?_,?_⟩
  · intro i j x hi hj
    obtain ⟨a,_,e⟩ := List.mem_flatMap.mp hi
    obtain ⟨b,_,q⟩ := List.mem_flatMap.mp hj
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp e
    obtain ⟨z,_,v⟩ := List.mem_map.mp q
    have := (Data.core.inj v).1;omega
  · intro x hx y hy e;subst y
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp hy
    obtain ⟨a,_,w⟩ := List.mem_flatMap.mp g
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp w
    unfold rim at hx;split at hx <;> simp at hx

theorem energyEq (u m : Nat) : energy u m=↑(u*(u+m)+u+(u+m):Nat) := by
  simp only [energy,Int.natCast_add,Int.natCast_mul];omega

theorem coordMem (d : Data) (m : Nat) (n : Int) (h : 2≤n) :
    d ∈ coords m n ↔ d.ok ∧ (d.size:Int)=n ∧ d.load=m := by
  cases d with
  | edge u a b =>
    have e : 0<m → Bare m a → (a.sum:Int)=n-m → 2≤m := by
      intro l t s
      have x := (xsMem (d:=m) (n:=n-m) (x:=a)).mpr ⟨t,Int.le_of_eq s⟩
      by_cases z : m≤1
      · rw [xsSmall _ z (by omega)] at x;simp at x;rw [x,List.sum_nil] at s;omega
      omega
    cases b <;> by_cases w : m=0 <;>
      simp [coords,rim,w,middle,Data.ok,Data.size,Data.load,exactMem] <;> grind
  | core u a v b e =>
    have ee : (Data.core u a v b e).ok ∧ ((Data.core u a v b e).size:Int)=n ∧
        (Data.core u a v b e).load=m →
        ∃ j ∈ List.range n.toNat, Data.core u a v b e ∈ middle (j+1) m n := by
      rintro ⟨⟨l,t,p,q⟩,s,g⟩
      change (v:Int)-u=m at g
      have eq : v=u+m := by omega
      subst v
      simp only [Data.size,Int.natCast_add,Int.natCast_mul] at s
      have w : 0≤(u:Int)*(u+m) := Int.mul_nonneg (by omega) (by omega)
      refine ⟨u-1,List.mem_range.mpr (by omega),?_⟩
      rw [Nat.sub_add_cancel l,middle,List.mem_flatMap]
      refine ⟨a,xsMem.mpr ⟨t,?_⟩,List.mem_map.mpr ⟨b,xsMem.mpr ⟨q,?_⟩,?_⟩⟩
      · unfold energy;omega
      · unfold energy;omega
      · congr 1;unfold energy;omega
    constructor
    · intro x
      have y : Data.core u a v b e ∉ rim m n := by unfold rim;split <;> simp
      obtain ⟨j,_,w⟩ := List.mem_flatMap.mp ((List.mem_append.mp x).resolve_left y)
      obtain ⟨f,t,r⟩ := List.mem_flatMap.mp w
      obtain ⟨z,q,k⟩ := List.mem_map.mp r
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Data.core.inj k
      obtain ⟨a1,a2⟩ := xsMem.mp t
      obtain ⟨b1,b2⟩ := xsMem.mp q
      refine ⟨⟨by omega,a1,by omega,b1⟩,?_,by rw [Data.load];omega⟩
      simp only [Data.size,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
      simp only [energy,Int.natCast_add,Int.natCast_one] at b2 ⊢;omega
    · exact fun x => List.mem_append.mpr (.inr (List.mem_flatMap.mpr (ee x)))

#print axioms coordSize
#print axioms coordMem
