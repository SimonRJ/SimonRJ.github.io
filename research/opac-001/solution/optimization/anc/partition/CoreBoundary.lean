import CoreTheta
namespace OPAC.Core.Charges
open Frozen List

/-- A lattice occurrence in the nine-factor quotient before division
by [5]. The last shape accounts for the remaining Euler denominator. -/
abbrev Term := Point × Shape
def legal (n : Nat) (t : Term) :=
  t.1.1.sum=1 ∧ IsPart t.2 ∧
  5*(t.1.1.Q+t.1.2.energy+2*t.2.sum)=(n:Int)+1

def term (i : Nat) (z : Pair) : Term := (pointOf z.2,atRunner z.1 i)
def only (i : Nat) (s : Shape) : Runners :=
  (List.range 10).map (fun j => if j=i then s else [])
theorem atOnly (i : Nat) (s : Shape) (j : Nat) (u : j<10) :
    atRunner (only i s) j = if j=i then s else [] := by
  rw [atRunner,only,List.getElem?_map,List.getElem?_range u]
  rfl
theorem validOnly (i : Nat) {s : Shape} (v : IsPart s) : ValidQ (only i s) := by
  refine ⟨by simp [only],?_⟩
  intro x m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  split
  · exact v
  · exact True.intro

theorem cleared (i : Nat) (z : Pair) :
    clear (except i) z=(only i (atRunner z.1 i),z.2) := by
  refine Prod.ext ?_ rfl
  change splice (except i) z.1 emptyQ=only i (atRunner z.1 i)
  apply List.map_congr_left
  intro j m
  have e : atRunner emptyQ j=[] := by
    rw [atRunner,emptyQ,List.getElem?_replicate,ite_eq_left (List.mem_range.mp m)]
    rfl
  by_cases a : j=i
  · simp [a,except]
  · simp [a,except,e]

theorem weightOnly (i : Nat) (u : i<10) (s : Shape) :
    weight (only i s)=s.sum := by
  have e (l : List Nat) (d : l.Nodup) :
      weight (l.map fun j => if j=i then s else [])=if i∈l then s.sum else 0 := by
    induction l with
    | nil => simp [weight]
    | cons a l ih =>
      obtain ⟨n,g⟩ := List.nodup_cons.mp d
      have w := ih g
      simp only [weight,List.map_cons,List.sum_cons] at w ⊢
      rw [w]
      by_cases h : a=i
      · subst a;simp [n]
      · simp [h,Ne.symm h]
  exact (e _ List.nodup_range).trans (ite_eq_left (List.mem_range.mpr u))

theorem blank_spec (i : Nat) (u : i<10) {n : Nat} (h : n%5=4) {z : Pair}
    (m : z∈blank (except i) n) :
    legal n (term i z) ∧ statistics (term i z).1=tagOf z ∧ z.1=only i (term i z).2 ∧
    z.2 ∈ cores z.2.sum ∧ z.2.sum%5=4 := by
  obtain ⟨⟨⟨g,v,c,_⟩,k⟩,b⟩ := (blank_iff _ h).mp m
  have a : z.1=only i (atRunner z.1 i) := by rw [cleared] at b;exact congrArg Prod.fst b.symm
  have t := g.2 _ (runner_mem g.1 i u)
  rw [mass,a,weightOnly _ u] at k
  have m0 := (coreSpec z.2.sum z.2).mpr ⟨⟨v,rfl⟩,c⟩
  have r : z.2.sum%5=4 := by omega
  obtain ⟨⟨w,e⟩,s⟩ := from_core r m0
  exact ⟨⟨w,t,by dsimp [term];omega⟩,s,a,m0,r⟩

theorem term_injective {i : Nat} (u : i<10) {n : Nat} (h : n%5=4) {z w : Pair}
    (a : z∈blank (except i) n) (b : w∈blank (except i) n)
    (e : term i z=term i w) : z=w := by
  obtain ⟨_,_,g,v,p⟩ := blank_spec i u h a
  obtain ⟨_,_,t,r,q⟩ := blank_spec i u h b
  have eq : z.1=w.1 := by rw [g,t,e]
  have k := ((blank_iff _ h).mp a).1.2
  have l := ((blank_iff _ h).mp b).1.2
  rw [mass,eq] at k
  rw [mass] at l
  have s : w.2.sum=z.2.sum := by omega
  rw [s] at r
  exact Prod.ext eq (injective p v r (congrArg Prod.fst e))

theorem term_onto {i : Nat} (u : i<10) {n : Nat} {t : Term} (h : legal n t) :
    ∃ z∈blank (except i) n, term i z=t := by
  obtain ⟨s,v,k⟩ := h
  have z : 1≤t.1.1.Q+t.1.2.energy := by
    have o : 0≤size (vectorOf t.1) := by
      let v := vectorOf t.1
      obtain ⟨m,w⟩ := levelBound v
      obtain ⟨a,p,c,e⟩ := reconstructSpec (v:=v) ((ten_join ..).trans t.1.1.zero) w
      have g : size (d m (reconstruct m v))=size v := tenCongr (by intro i u;rw [e i u])
      rw [←show size (d m (reconstruct m v))=size (vectorOf t.1) from g,←chargeSize a p c]
      omega
    rw [vectorOf,size_lattice _ _ s] at o
    omega
  obtain ⟨x,m,e⟩ := onto (n:=n-10*t.2.sum) (p:=t.1) ⟨s,by omega⟩
  obtain ⟨⟨v0,y⟩,c⟩ := (coreSpec ..).mp m
  have f : atRunner (only i t.2) i=t.2 := by rw [atOnly _ _ i u,ite_eq_left rfl]
  refine ⟨(only i t.2,x),?_,?_⟩
  · rw [blank_iff _ (by omega : n%5=4),cleared]
    have w : mass (only i t.2,x)=n := by
      change x.sum+10*weight (only i t.2)=n
      rw [weightOnly _ u];omega
    exact ⟨⟨⟨validOnly _ v,v0,c,by rw [w];omega⟩,w⟩,by simp [f]⟩
  · exact Prod.ext e f

def series (n : Nat) := (blank (except 0) n).map (term 0)

theorem series_mem {n : Nat} (h : n%5=4) (t : Term) :
    t∈series n ↔ legal n t := by
  rw [series,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    exact (blank_spec 0 (by decide) h m).1
  · exact term_onto (by decide)

theorem term_nd {i n : Nat} (u : i<10) (h : n%5=4) :
    ((blank (except i) n).map (term i)).Nodup := by
  apply List.pairwise_map.mpr
  have d : (blank (except i) n).Nodup := List.Pairwise.filter _ (objects_unique _)
  exact List.Pairwise.imp_of_mem (fun a b ne e => ne (term_injective u h a b e)) d

theorem coefficients {i n : Nat} (u : i<10) (h : n%5=4) :
    ((blank (except i) n).map tagOf).Perm ((series n).map fun t => statistics t.1) := by
  have p : ((blank (except i) n).map (term i)).Perm (series n) := by
    apply (List.perm_ext_iff_of_nodup (term_nd u h) (term_nd (by decide : 0<10) h)).mpr
    intro t
    change t∈_ ↔ t∈series n
    rw [series_mem h,List.mem_map]
    constructor
    · rintro ⟨z,m,rfl⟩
      exact (blank_spec i u h m).1
    · exact term_onto u
  have a := p.map (fun t => statistics t.1)
  rw [List.map_map] at a
  have e : (blank (except i) n).map (fun z => statistics (term i z).1)=
      (blank (except i) n).map tagOf :=
    List.map_congr_left (fun z m => (blank_spec i u h m).2.1)
  rw [←e];exact a

def LatticePositivity :=
  ∀ n : Nat, n%5=4 → ∀ j : Int, ∃ c : Int → Nat, ∀ i : Int,
    ((series n).map fun t => statistics t.1).count (j,i) =
      c i+c (i-1)+c (i-2)+c (i-3)+c (i-4)

theorem boundary (P : LatticePositivity) (m : Mask) :
    (∃ row, Action m row) ↔ number m≤9 := by
  apply one_runner_suffices _ m
  intro i u n h j
  obtain ⟨c,e⟩ := P n h j
  exact ⟨c,fun k => ((coefficients u h).count_eq (j,k)).trans (e k)⟩

#print axioms coefficients
#print axioms boundary
end OPAC.Core.Charges
