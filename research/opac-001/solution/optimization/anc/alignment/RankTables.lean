import Variants
/-! The finite tables of the rank sections as kernel computations on the proved recurrences. -/
namespace OPAC.Engine
open OPAC.PartitionDP OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem tableNumbers :
    ∀ x∈([(5,4,1,1),(5,9,2,2),(5,14,3,3),(5,19,6,10),(5,24,11,21),(5,29,17,63),(5,34,26,138),
      (7,5,1,1),(7,12,3,3),(7,19,6,6),(7,26,12,28),(7,33,25,85)] : List (Nat×Nat×Int×Int)),
      Tail.sNum x.2.1=x.2.2.1 ∧ Tail.cNum x.2.1 x.1 0=x.2.2.2 := by decide +kernel

/-- The table of central coefficients below `39`: `(p,N,s(N),c_{-h})`. -/
theorem smallTable :
    ∀ x∈([(5,4,1,1),(5,9,2,2),(5,14,3,3),(5,19,6,10),(5,24,11,21),(5,29,17,63),(5,34,26,138),
      (7,5,1,1),(7,12,3,3),(7,19,6,6),(7,26,12,28),(7,33,25,85)] : List (Nat×Nat×Int×Int)),
      (Tail.s x.2.1:Int)=x.2.2.1 ∧ Tail.centred x.2.1 x.1 0=x.2.2.2 := by
  intro x m
  have ok : (x.1=5 ∨ x.1=7) ∧ 4≤x.2.1 := by
    revert x;decide
  obtain ⟨a,b⟩ := tableNumbers x m
  rw [Tail.sNumSpec] at a
  have c := Tail.cNumSpec x.2.1 x.1 0 ok.1 ok.2
  exact ⟨a,by rw [←b,c];rfl⟩

/-- The blocks for rank at size nine: intervals at `-2,0,2` and exceptional copies at
`-5,0,5`, all with multiplicity one, one fixed diagram on each central copy. -/
theorem nineDeck :
    ((deck ((lists true 9).map List.length) 9 2).1.filter (fun b => 0<b.count)).map
      (fun b => (b.i,b.bent,b.count,b.fixed))=
      [(-5,true,1,0),(-2,false,1,0),(0,false,1,1),(0,true,1,1),(2,false,1,0),(5,true,1,0)] := by
  decide +kernel

/-- The least total variation of an ordinary rank action at size nine is `72`. -/
theorem nineVariation :
    ∃ (F : Bij (Part 9) (Part 9)) (_ : Variation.Perm.Laws (Crank.rankWorld 9) 2 F),
      Cost (Crank.rankWorld 9) F=72 ∧
      ∀ {G}, Variation.Perm.Laws (Crank.rankWorld 9) 2 G → 72≤Cost (Crank.rankWorld 9) G := by
  obtain ⟨F,l,a,_,_,lo⟩ := rankEndToEnd (n:=9) (h:=2) (k:=1) (.inl ⟨rfl,rfl⟩)
  have c := a.2.2.2
  have v : 2*(modulus 2-1)*(((Crank.rankWorld 9).all.length:Int)/modulus 2+rankE (modulus 2) 9)=72 := by
    decide +kernel
  rw [v] at c
  refine ⟨F,l,c,?_⟩
  intro G u
  have := (lo u).2.2.1
  rwa [v] at this
#print axioms smallTable
#print axioms nineDeck
#print axioms nineVariation

/-! Recognition of the partition terms in the signed appendix. -/
def triangle (m : Int) : Int := m*(m-1)/2
def parity (m : Int) : Int := if m%2=0 then 1 else -1
theorem triangleFlip (m : Int) : triangle (1-m)=triangle m := by
  unfold triangle;congr 1;rw [show 1-m-1= -m by omega,Int.mul_neg,Int.sub_mul,Int.mul_sub];omega
/-- Signed terms at power `i` and energy `N` in the reduced interval, for a finite list of
`(rank,size)` pairs and indices `-M≤m≤0`. -/
noncomputable def reduced (l : List (Int×Int)) (k : Int) (M : Nat) (i N : Int) : Int :=
  Fibre.total l fun x => Fibre.total (List.range (M+1)) fun a =>
    parity (-(a:Int))*ind (triangle (-(a:Int))+x.2=N ∧ x.1+k*(-(a:Int))≤i ∧ i<x.1+k*(1+a))
/-- The bilateral theta terms with `-M≤m≤M+1`. -/
noncomputable def bilateral (l : List (Int×Int)) (k : Int) (M : Nat) (i N : Int) : Int :=
  Fibre.total l fun x => Fibre.total (List.range (M+1)) fun a =>
    parity (-(a:Int))*ind (triangle (-(a:Int))+x.2=N ∧ x.1+k*(-(a:Int))=i)+
    parity (1+(a:Int))*ind (triangle (1+(a:Int))+x.2=N ∧ x.1+k*(1+(a:Int))=i)
/-- Multiplication by `1-z` turns the reduced interval into the whole theta sum. -/
theorem recognition (l : List (Int×Int)) {k : Int} (pos : 0<k) (M : Nat) (i N : Int) :
    reduced l k M i N-reduced l k M (i-1) N=bilateral l k M i N := by
  unfold reduced bilateral
  rw [←totalSub]
  apply byTerms
  intro x _
  rw [←totalSub]
  apply byTerms
  intro a _
  have t := triangleFlip (-(a:Int))
  rw [show 1- -(a:Int)=1+a by omega] at t
  have q : parity (1+(a:Int))= -parity (-(a:Int)) := by
    unfold parity;split <;> split <;> omega
  have w : k*(-(a:Int))<k*(1+a) := Int.mul_lt_mul_of_pos_left (by omega) pos
  rw [t,q,Int.neg_mul,←Int.mul_sub,←Int.sub_eq_add_neg,←Int.mul_sub]
  congr 1
  by_cases c : triangle (-(a:Int))+x.2=N
  · simp only [c,true_and];unfold ind;repeat' split
    all_goals omega
  · simp [c,ind]
#print axioms recognition
end OPAC.Engine
