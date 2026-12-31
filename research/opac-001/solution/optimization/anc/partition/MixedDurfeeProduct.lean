import MixedGeometric

/-!
The full Durfee-square expansion for R(x^r,t)/(1-x^r).
factors (q+z) q d and factors (q-z) q d expand the positive and
negative powers of x^r at h=1,...,d; geom z is the separate h=0
factor. Here q=2*p*p and z=2*p*r are both doubled exponents.
-/
namespace OPAC.Durfee
open Dissect
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def block (p r : Int) (d : Nat) :=
  let q := 2*p*p
  let z := 2*p*r
  shiftS (q*d*d)
    (conv (conv (factors (q+z) q d) (factors (q-z) q d)) (geom z))

theorem sumProper {X Y : Type} (P : X → Prop) (Q : Y → Prop) (v : X → Int) (w : Y → Int)
    (a : properS P v) (b : properS Q w) :
    properS (fun x : X × Y => P x.1 ∧ Q x.2) (fun x => v x.1+w x.2) := by
  constructor
  · exact fun x h => Int.add_nonneg (a.1 x.1 h.1) (b.1 x.2 h.2)
  · intro N
    apply ((a.2 N).prod (b.2 N)).sub
    rintro ⟨x,y⟩ ⟨⟨u,z⟩,g⟩
    change v x+w y≤N at g
    have := a.1 x u
    have := b.1 y z
    exact ⟨⟨u,by dsimp;omega⟩,⟨z,by dsimp;omega⟩⟩

def restricted (d : Nat) (x : MarkedCode) :=
  (span d x.1.1 ∧ span d x.1.2) ∧ 0≤x.2

theorem blockExact (p r : Int) (h : 0<r ∧ 2*r<p) (d : Nat) (N : Int) :
    block p r d N = gen (restricted d) (monoEnergy p r) (fun _ => 1) N := by
  let q := 2*p*p
  let z := 2*p*r
  have pz : 0<z := (mockPos _ _ h).1
  have mq : 0<q-z := by unfold q z; have := mockPos p r h;grind
  have qs : 0<q := by omega
  have ps : 0<q+z := by omega
  have a := priceProper (q+z) q ps qs d
  have b := priceProper (q-z) q mq qs d
  change conv (conv (factors (q+z) q d) (factors (q-z) q d)) (geom z) (N-q*d*d)=_
  rw [vectorProduct _ _ ps qs,vectorProduct _ _ mq qs,geom,
      genConv _ _ _ _ _ _ a b,
      genConv _ _ _ _ _ _ (sumProper _ _ _ _ a b) (geomProper z pz)]
  unfold gen
  apply extEval
  intro x
  by_cases g : restricted d x
  · have a : x.1.1.length=d := g.1.1
    have e : monoEnergy p r x =
        q*d*d + (price (q+z) q x.1.1 + price (q-z) q x.1.2 + z*x.2) := by
      simp only [monoEnergy,size,a,diff,price,q,z,Int.natCast_add,Int.natCast_mul]
      grind
    unfold restricted at *
    simp [g,atN,e]
    grind
  · unfold restricted at *
    simp [g]

theorem squareBound (p r : Int) (h : 0<r ∧ 2*r<p) (x : MarkedCode) (g : allowed x) :
    (x.1.1.length:Int) ≤ monoEnergy p r x := by
  have y : mockFactor (markedDecode x) := ⟨(backward _ g.1).1,g.2⟩
  have w := mockLower p r h _ y
  obtain ⟨_,a,b⟩ := stats _ g.1
  have e : x.1.1.length≤x.1.1.length*x.1.1.length := by
    have := Nat.zero_le x.1.1.length
    cases x.1.1.length with
    | zero => decide
    | succ d => rw [Nat.succ_mul];omega
  have := g.2
  simp only [markedDecode,mockEnergy,a,b] at w
  unfold monoEnergy
  unfold size at *
  omega

theorem splitBlocks (p r : Int) (h : 0<r ∧ 2*r<p) (N : Int) :
    gen allowed (monoEnergy p r) (fun _ => 1) N =
      total (List.range (N.toNat+1)) (fun d => block p r d N) := by
  let l := enum ((denominatorProper p r h).2 N)
  have m (x : MarkedCode) : x∈l ↔ allowed x ∧ monoEnergy p r x≤N := enumMem _ _
  have nd : l.Nodup := Pick.noRepeat _
  let f (x : MarkedCode) := atN N (monoEnergy p r x) 1
  let g (x : MarkedCode) (d : Nat) := if d=x.1.1.length then f x else 0
  have part (d : Nat) : block p r d N = total l (fun x => g x d) := by
    rw [blockExact p r h d N,gen,←evaluate _ l nd]
    · apply totalBy
      intro x hx
      have e : x.1.1.length=x.1.2.length := ((m x).mp hx).1.1
      have a : 0≤x.2 := ((m x).mp hx).1.2
      simp only [restricted,span,g,f];grind
    · intro x v
      have a : restricted d x ∧ monoEnergy p r x=N := by unfold atN at v;grind
      exact (m x).mpr ⟨⟨a.1.1.1.trans a.1.1.2.symm,a.1.2⟩,Int.le_of_eq a.2⟩
  rw [evalGen _ _ _ _ l nd (fun x hx => ((m _).mp hx).1)
      (fun x a b => (m _).mpr ⟨a,Int.le_of_eq b⟩)]
  rw [totalBy (List.range (N.toNat+1)) (g:=fun d => total l (fun x => g x d))
    (fun d _ => part d),←swapTotal l (List.range (N.toNat+1)) g]
  apply totalBy
  intro x hx
  obtain ⟨v,t⟩ := (m _).mp hx
  have := squareBound p r h x v
  have z : x.1.1.length ∈ List.range (N.toNat+1) := List.mem_range.mpr (by omega)
  exact (oneTotal _ _ z List.nodup_range (fun _ => f x)).symm

theorem durfeeProduct (p r : Int) (h : 0<r ∧ 2*r<p) (N : Int) :
    mockSeries p r false N =
      total (List.range (N.toNat+1)) (fun d => block p r d N) := by
  rw [denominator p r h false,←splitBlocks _ _ h]
  simp


theorem correction (p r : Int) (h : 0<r ∧ 2*r<p) (N : Int) :
    mockSeries p r true N = mockSeries p r false N - unitS N := by
  let l := enum ((mockProper p r h).2 N.toNat)
  let x : MockInput := ([],0)
  have nd : l.Nodup := Pick.noRepeat _
  have mem (z : MockInput) : z ∈ l ↔ mockFactor z ∧ mockEnergy p r z≤N.toNat :=
    enumMem _ _
  have hx : x∈l := by
    apply (mem _).mpr
    simp [x,mockFactor,mockEnergy,IsPart,Valid,rank];omega
  have eq (b : Bool) : mockSeries p r b N =
      total l (fun z => atN N (mockEnergy p r z) (mockMultiplicity b z)) :=
    evalGen _ _ _ _ l nd (fun z hz => ((mem z).mp hz).1)
      (fun z a b => (mem z).mpr ⟨a,by omega⟩)
  have t : mockSeries p r false N - mockSeries p r true N=unitS N := by
    rw [eq,eq,totalSub]
    rw [←oneTotal _ _ hx nd (fun _ => unitS N)]
    apply totalBy
    intro z _
    by_cases a : z=x
    · subst z
      simp [x,mockMultiplicity,mockEnergy,rank,atN,unitS,eq_comm]
    · have u : z≠([],0) := a
      simp [mockMultiplicity,u,a]
  omega

theorem correctedProduct (p r : Int) (h : 0<r ∧ 2*r<p) (N : Int) :
    mockSeries p r true N =
      total (List.range (N.toNat+1)) (fun d => block p r d N) - unitS N := by
  rw [correction _ _ h,durfeeProduct _ _ h]

#print axioms blockExact
#print axioms durfeeProduct
#print axioms correctedProduct
end
end OPAC.Durfee
