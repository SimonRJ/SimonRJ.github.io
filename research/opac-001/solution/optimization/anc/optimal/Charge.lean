import Tail
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
def negQ (hp : 3≤p) (h : Int) (o : Cycle p) (i : Int) := ind (q hp h i o<0)

theorem negData (hp : 3≤p) (h : Int) (o : Cycle p) (i : Int) (v : q hp h i o<0) :
    rep hp o (i+h) ≤ i+h-p ∧ i+h+1≤rep hp o (i+h+1) := by
  have := gap (repSpec hp o (i+h)).2.1
  unfold q bit at v
  split at v <;> split at v <;> omega

def pay (hp : 3≤p) (h : Int) (o : Cycle p) (a i : Int) :=
  ind (q hp h i o<0 ∧ rep hp o (i+h)=a)

theorem edgeBound (hp : 3≤p) (h : Int) (o : Cycle p) (a b : Int)
    (mb : b∈o.xs) (step : (b-a)%p=1%p) (k : List Int) (nd : k.Nodup) :
    Fibre.total k (pay hp h o a) ≤ up p (b-a) := by
  let P := fun i => q hp h i o<0 ∧ rep hp o (i+h)=a
  have size : Fibre.total k (pay hp h o a)=((k.filter (fun i => decide (P i))).length:Int) := by
    change Fibre.total k (fun i => ind (P i))=_
    clear nd
    induction k with
    | nil => simp [Fibre.total]
    | cons i k ih =>
      by_cases e : P i <;> simp [Fibre.total,List.filter,ind,e] at * <;> omega
  rw [size]
  let m := (up p (b-a)).toNat
  let g := fun j : Nat => a+((j:Int)+1)*p-h
  have sub : (k.filter (fun i => decide (P i))) ⊆ (List.range m).map g := by
    intro i u
    obtain ⟨v,r⟩ := of_decide_eq_true (List.mem_filter.mp u).2
    obtain ⟨c,d⟩ := negData hp h o i v
    rw [r] at c
    have e := (repSpec hp o (i+h)).2.1
    rw [r] at e
    have z : b%p=(i+h+1)%p := by
      calc
        _ = (a+(b-a))%p := by rw [show a+(b-a)=b by omega]
        _ = _ := by rw [Int.add_emod,step,e,←Int.add_emod]
    rw [←(repSpec hp o (i+h+1)).2.2 b mb z] at d
    let t := (i+h-a)/p
    have l : t*p=i+h-a := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm))
    have j : 1≤t := (Int.le_ediv_iff_mul_le (by omega : 0<p)).mpr (by rw [Int.one_mul];omega)
    have y : t≤(b-a-1)/p := (Int.le_ediv_iff_mul_le (by omega : 0<p)).mpr (by omega)
    refine List.mem_map.mpr ⟨(t-1).toNat,List.mem_range.mpr (by unfold m up;omega),?_⟩
    unfold g
    rw [show ((t-1).toNat:Int)+1=t by omega]
    omega
  have len := (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset sub
  rw [List.length_map,List.length_range] at len
  unfold m up at *
  omega

theorem allEdges (hp : 3≤p) (h : Int) (o : Cycle p) (k : List Int) (nd : k.Nodup) :
    Fibre.total k (negQ hp h o) ≤ excess o := by
  have point (i : Int) : negQ hp h o i=Fibre.total o.xs (fun a => pay hp h o a i) := by
    rw [onePoint (noRepeats o) (repSpec hp o (i+h)).1]
    · simp [negQ,pay]
    · intro a _ e;exact no (fun w => e w.2.symm)
  rw [funext point,totalSwap k o.xs (fun i a => pay hp h o a i)]
  let f := fun a => Fibre.total k (pay hp h o a)
  let path := fun (a b : Int) (xs : List Int) => List.zipWith (fun x y => y-x) (a::xs) (xs++[b])
  have go (b : Int) (mb : b∈o.xs) (xs : List Int) (a : Int)
      (sub : xs⊆o.xs) (r : Moves p 1 (path a b xs)) :
      Fibre.total (a::xs) f ≤ Variation.A p (path a b xs) := by
    induction xs generalizing a with
    | nil =>
      have g := edgeBound hp h o a b mb (r _ (by simp [path])) k nd
      simpa [Fibre.total,f,Variation.A,path] using g
    | cons t xs ih =>
      have u : path a b (t::xs)=(t-a)::path t b xs := rfl
      rw [u] at r ⊢
      have x : f a≤up p (t-a) := edgeBound hp h o a t (sub (by simp)) (r _ (by simp)) k nd
      have y := ih t (fun _ m => sub (List.mem_cons_of_mem _ m)) (fun _ m => r _ (List.mem_cons_of_mem _ m))
      simp only [Fibre.total,Variation.A,List.map_cons,List.sum_cons] at y ⊢
      omega
  have s := o.step
  unfold excess
  cases e : o.xs with
  | nil => simp [cyclic,Variation.A,Fibre.total]
  | cons a xs =>
    rw [e] at s
    exact go a (by simp [e]) xs a (by rw [e];simp) s

theorem capCharge (hp : 3≤p) (h : Int) (o : Cycle p) (fit : Fits o (p+1))
    (k : List Int) (nd : k.Nodup) : Fibre.total k (negQ hp h o) ≤ exceptional o := by
  have cross (i j : Int) (v : q hp h i o<0) (w : q hp h j o<0) :
      p+1+j-i ≤ rep hp o (j+h+1)-rep hp o (i+h) := by
    have := (negData hp h o i v).1
    have := (negData hp h o j w).2
    omega
  by_cases u : ∃ i∈k, q hp h i o<0
  · obtain ⟨i,m,v⟩ := u
    rw [onePoint nd m]
    · have x := cross i i v v
      have a : ¬Fits o (p-1) := fun f => by
        have := f _ (repSpec hp o (i+h)).1 _ (repSpec hp o (i+h+1)).1
        omega
      simp [exceptional,a,negQ,ind,v]
    · intro j _ e
      apply no
      intro w
      have := cross i j v w
      have := cross j i w v
      have := fit _ (repSpec hp o (i+h)).1 _ (repSpec hp o (j+h+1)).1
      have := fit _ (repSpec hp o (j+h)).1 _ (repSpec hp o (i+h+1)).1
      omega
  · unfold negQ;rw [byTerms k (g:=fun _ => 0) (fun i m => no (fun v => u ⟨i,m,v⟩)),totalConst,Int.mul_zero]
    unfold exceptional;split <;> omega

theorem pointLower (hp : 3≤p) (eq : p=2*h+1) (os : List (Cycle p)) (i : Int) :
    defect (fun j => count os (q hp h j)) (count os flag) i ≤
      count os (fun o => negQ hp h o i) := by
  have localQ (o : Cycle p) : 0≤negQ hp h o i ∧ -q hp h i o ≤ negQ hp h o i ∧
      (i=0 → flag o ≤ q hp h i o + 2*negQ hp h o i) := by
    have bound : -1≤q hp h i o ∧ q hp h i o≤1 := by
      unfold q bit;split <;> split <;> omega
    have m : i=0 → o.marked=true → q hp h i o≠0 := by
      rintro rfl g
      have z := (repSpec hp o (-h)).2.2 _ (repSpec hp o (h+1)).1 (by
        rw [(repSpec hp o (h+1)).2.1,show h+1= -h+p by omega,Int.add_emod_right])
      simpa only [q,bit,Int.zero_add,z,credit] using markedCredit hp eq o g
    unfold negQ ind flag
    split <;> split <;> grind
  have g : 0≤count os (fun o => negQ hp h o i) ∧
      -count os (q hp h i)≤count os (fun o => negQ hp h o i) ∧
      (i=0 → count os flag≤count os (q hp h i)+2*count os (fun o => negQ hp h o i)) := by
    induction os with
    | nil => simp [count]
    | cons o os ih =>
      have := localQ o
      simp only [count_cons];grind
  simp only [defect]
  split
  · subst i;have := g.2.2 rfl;omega
  · omega

theorem globalLower {B : Int → Int} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : finite B) (eq : A.n=expand n 1 B) (N : Nat) (f : Cycle (modulus n) → Int)
    (bound : ∀ o∈extracted l, Fibre.total (span N) (negQ hp n o) ≤ f o) :
    Fibre.total (span N) (defect B A.s) ≤ count (extracted l) f := by
  have a (i : Int) := pointLower hp (h:=n) (by unfold modulus period;omega) (extracted l) i
  simp only [fixedWords l,qData l hp fin eq] at a
  have t := totalLE (span N) a
  change _ ≤ Fibre.total (span N) (fun i => Fibre.total (extracted l) (fun o => negQ hp n o i)) at t
  rw [totalSwap (span N) (extracted l) (fun i o => negQ hp n o i)] at t
  refine Int.le_trans t ?_
  generalize extracted l=os at *
  clear t a
  induction os with
  | nil => simp [Fibre.total,count]
  | cons o os ih =>
    have z := ih (fun y m => bound y (by simp [m]))
    have := bound o (by simp)
    rw [count_cons]
    exact Int.add_le_add this z
