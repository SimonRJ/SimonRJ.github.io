import TailMixed

/-! Application of mixed-radix encoding to the rank inequalities.
The remaining central range is sublinear, with a freely chosen positive
integer parameter q. -/
namespace OPAC.Tail
open OPAC.Port
namespace Radix

theorem tailUnique {x y : Shape} (u : IsPart x) (v : IsPart y)
    (h : width x=width y) (g : x.tail=y.tail) : x=y := by
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons b z => exact False.elim (Nat.ne_of_gt v.1 h.symm)
  | cons a x =>
    cases y with
    | nil => exact False.elim (Nat.ne_of_gt u.1 h)
    | cons b z => exact List.cons.injEq _ _ _ _ |>.mpr ⟨h,g⟩

theorem shapeUnique {n : Nat} {x y : Shape} (u : x∈parts n) (v : y∈parts n)
    (h : width x.tail=width y.tail) (g : x.tail.tail=y.tail.tail) : x=y := by
  obtain ⟨a,b⟩ := (partsEq _ _).mp u
  obtain ⟨c,d⟩ := (partsEq _ _).mp v
  have shape {z : Shape} (p : IsPart z) :
      IsPart z.tail ∧ width z+z.tail.sum=z.sum := by
    cases z with
    | nil => exact ⟨trivial,rfl⟩
    | cons i l => exact ⟨(cap p.2.2).1,(List.sum_cons).symm⟩
  obtain ⟨i,r⟩ := shape a
  obtain ⟨j,s⟩ := shape c
  have e := tailUnique i j h g
  rw [e] at r
  exact tailUnique a c (by omega) e

theorem encodeInv {n q t b c : Nat} (p : 0<q) (g : capacity n q≤t) (u : b≤1) (v : c≤1)
    {x y : Shape} (h : x∈parts n) (l : y∈parts n)
    (e : encode n t q b x=encode n t q c y) : b=c ∧ x=y := by
  obtain ⟨_,a,j,r⟩ := encodeSpec p g u h
  obtain ⟨_,d,k,s⟩ := encodeSpec p g v l
  rw [e,d] at a
  rw [e,k] at j
  rw [e] at r
  have w : width x.tail=width y.tail := by omega
  obtain ⟨o,f⟩ := scanInv p _ j (by
    intro i z i'
    rw [← s i z (by omega),r i z (by omega)])
  obtain ⟨m,_,m'⟩ := shapeData h
  obtain ⟨t,_,t'⟩ := shapeData l
  obtain ⟨bit,low⟩ := seedInv t' m' o
  rw [← w] at t
  refine ⟨bit.symm,shapeUnique h l w (countUnique m t ?_)⟩
  intro i z i'
  by_cases small : i≤3
  · exact (low i z small).symm
  by_cases block : i≤rounds n q+3
  · exact (f i (by omega) block).symm
  have h' := (r i (by omega) (by omega)).symm.trans (s i (by omega) (by omega))
  simpa only [mapped,ite_eq_right small,ite_eq_right block,
    ite_eq_right (show ¬i<4 by omega)] using h'

theorem doubleCount {n q t : Nat} (p : 0<q) (g : capacity n q≤t) :
    2*P n≤(targets t).length := by
  have d (b : Nat) (l : b≤1) : ((parts n).map (encode n t q b)).Nodup := by
    apply ndMap (ndParts _)
    intro x vx y vy e
    exact (encodeInv p g l l vx vy e).2
  have u : ((parts n).map (encode n t q 0) ++ (parts n).map (encode n t q 1)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨d 0 (by decide),d 1 (by decide),?_⟩
    intro a ha b hb
    obtain ⟨x,vx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,vy,rfl⟩ := List.mem_map.mp hb
    intro e
    exact Nat.zero_ne_one (encodeInv p g (by decide) (by decide) vx vy e).1
  have l := u.length_le_of_subset (l₂:=targets t) (by
    intro y h
    rcases List.mem_append.mp h with a|a
    · obtain ⟨x,v,rfl⟩ := List.mem_map.mp a
      exact (encodeSpec p g (b:=0) (by decide) v).1
    · obtain ⟨x,v,rfl⟩ := List.mem_map.mp a
      exact (encodeSpec p g (b:=1) (by decide) v).1)
  rw [List.length_append,List.length_map,List.length_map] at l
  rw [P,Nat.two_mul]
  exact l

def overhead (n q : Nat) := capacity n q-n

theorem overheadMono {n N : Nat} (q : Nat) (h : n≤N) :
    overhead n q≤overhead N q := by
  have a : n.log2≤N.log2 := by
    by_cases b : n=0
    · simp [b]
    · have v := (Nat.log2_lt b).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self)
      omega
  have c := Nat.div_le_div_right (c:=q) h
  have d : rounds n q≤rounds N q := Nat.mul_le_mul_left q (by omega)
  have s := Nat.pow_le_pow_left (Nat.add_le_add_right d 3) 2
  unfold overhead capacity
  dsimp only
  omega

end Radix

theorem mixedDrop {N m q : Nat} (p : 0<q) (h : 39≤N) (r : m≤N-3)
    (b : Radix.overhead N q≤m+4) : ordinary N (m+1)≤ordinary N m := by
  by_cases d : N+3≤3*m
  · exact outerThirds N m h d r
  have u := Radix.overheadMono q (n:=N-2*m-5) (N:=N) (by omega)
  unfold Radix.overhead at u b
  exact firstDropOfBound N m (N-2*m-5) (Nat.le_refl _) (by omega)
    (Radix.doubleCount p (by omega))

def NarrowRanks (N : Nat) := ∀ m : Nat, 3*m<N+3 →
  (∀ q : Nat, 0<q → m+4<Radix.overhead N q) → ordinary N (m+1)≤ordinary N m

theorem narrowReduction (N : Nat) (hyp : 1000<N → NarrowRanks N) :
    39≤N → RankDecreasing N := by
  intro h
  apply thirdRanks _ _ h
  intro b m v
  by_cases t : ∀ q : Nat, 0<q → m+4<Radix.overhead N q
  · exact hyp b m v t
  simp at t
  obtain ⟨q,p,l⟩ := t
  exact mixedDrop p h (by omega) l

theorem narrowAction (N p : Nat) (ok : admissible N p)
    (hyp : 1000<N → NarrowRanks N) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionAll N p ok (narrowReduction N hyp)

#print axioms Radix.encodeInv
#print axioms Radix.doubleCount
#print axioms mixedDrop
#print axioms narrowReduction
#print axioms narrowAction
end OPAC.Tail
