import MixedMock

/-!
The specialized first-family identity at an arbitrary doubled weight.
A partition term has unrestricted theta index m, rank partition x, and
geometric index j ≥ 0. It therefore represents the coefficient of
j(x^r;t) R(x^r,t)/(1-x^r) for x=q^p and t=q^(p*p).
-/
namespace OPAC.Dissect
open Lattice (T Q)

abbrev MockPart := Int × Shape × Int
def mockPart (p r N : Int) (z : MockPart) :=
  IsPart z.2.1 ∧ 0≤z.2.2 ∧
  p*p*(T z.1+2*(z.2.1.sum:Int))+2*p*r*(rank z.2.1+z.1+z.2.2)=N
instance (p r N : Int) : DecidablePred (mockPart p r N) :=
  fun z => by unfold mockPart;infer_instance

theorem finiteMockPart (p r N : Int) (h : 0<r ∧ 2*r<p) : Small (mockPart p r N) := by
  let L := (N+2*p*r+1).natAbs
  refine ⟨(box L).flatMap (fun m => (shapes L).flatMap fun x =>
    (box L).map (fun j => (m,x,j))),?_⟩
  rintro ⟨m,x,j⟩ ⟨v,l,e⟩
  change p*p*(T m+2*(x.sum:Int))+2*p*r*(rank x+m+j)=N at e
  change 0≤j at l
  have a := triangleBounds m
  have b := cutSpec (xs:=x) v
  have q : -(T m+2*(x.sum:Int)) ≤ rank x+m+1 := by
    change -(T m+2*(x.sum:Int)) ≤ (width x:Int)-x.length+m+1
    omega
  have t := mockBound p r h (T m+2*(x.sum:Int)) (rank x+m+1) (by omega) q
  have w := Int.mul_nonneg (show 0≤2*p*r-1 by have := mockPos p r h;omega) l
  have z : T m+2*(x.sum:Int)+j ≤ N+2*p*r := by grind
  have g : N+2*p*r+1 ≤ (L:Int) := by unfold L;omega
  exact List.mem_flatMap.mpr ⟨m,boxSpec (by omega) (by omega),
    List.mem_flatMap.mpr ⟨x,shapesSpec v (by omega),
    List.mem_map.mpr ⟨j,boxSpec (by omega) (by omega),rfl⟩⟩⟩

namespace Special
abbrev Raw := Sum MockPart (Int × Int)
def valid (p r N : Int) : Raw → Prop
| .inl z => mockPart p r N z
| .inr z => mockCone p r N z

def encode : Raw → Cell
| .inl (m,x,j) => .f (rank x+m+j) m false x
| .inr (a,b) => .h .q a b false
def decode : Cell → Raw
| .f i m _ x => .inl (m,x,i-rank x-m)
| .h _ a b _ => .inr (a,b)

def active : Raw → Prop
| .inl (m,_,j) => j<1-2*m
| .inr _ => True
instance (x : Raw) : Decidable (active x) := by
  rcases x with ⟨m,x,j⟩|⟨a,b⟩ <;> simp only [active] <;> infer_instance

def shade (x : Raw) := Cell.color (encode x)
def grade (x : Raw) := (Cell.index (encode x),Cell.energy (encode x))

theorem link (p r N : Int) (x : Raw) :
    (valid p r N x ∧ active x) ↔
    Cell.valid 1 (encode x) ∧ p*p*(grade x).2+2*p*r*(grade x).1=N := by
  rcases x with ⟨m,x,j⟩|⟨a,b⟩ <;>
    simp [valid,active,grade,encode,mockPart,mockCone,Cell.valid,Network.copies,Cell.index,
      Cell.energy,Intervals.reduced,Tiles.legal,Tiles.degree,Tiles.family,Tiles.height,
      Tiles.definite] <;> grind

def activeMatch (p r N : Int) : Match (fun z => valid p r N z ∧ active z) shade := by
  apply combine _ _ grade
  rintro ⟨i,E⟩
  by_cases e : p*p*E+2*p*r*i=N
  · refine transport _ (Cell.slice 1 i E) _ Cell.color encode decode ?_ ?_ (Cell.first i E)
    · rintro x ⟨g,h⟩
      have v := ((link p r N x).mp g).1
      refine ⟨⟨v,congrArg Prod.fst h,congrArg Prod.snd h⟩,?_,rfl⟩
      rcases x with ⟨m,x,j⟩|⟨a,b⟩ <;> simp [encode,decode] <;> omega
    · rintro y ⟨v,a,b⟩
      have q : encode (decode y)=y := by
        cases y with
        | f i m c x =>
          have hc : c=false ∨ (1:Int)=3 := v.1.2
          have := hc.resolve_right (by decide)
          simp [decode,encode,this];omega
        | h t a b c =>
          cases t <;> simp [Cell.valid,Tiles.legal,Tiles.family] at v
          simp [decode,encode,v]
      have w : grade (decode y)=(i,E) := by simp [grade,q,a,b]
      exact ⟨⟨(link p r N _).mpr ⟨by rw [q];exact v,by rw [w];exact e⟩,w⟩,q⟩
  · refine ⟨id,?_⟩
    rintro x ⟨g,h⟩
    have q := ((link p r N x).mp g).2
    rw [h] at q
    exact False.elim (e q)

-- Outside the reduced interval, swap theta indices m and 1-m while
-- keeping the total power constant by shifting the geometric index.
def flip : Raw → Raw
| .inl (m,x,j) => .inl (1-m,x,j+2*m-1)
| .inr z => .inr z

theorem flipSpec (p r N : Int) (x : Raw) (h : valid p r N x) (q : ¬active x) :
    valid p r N (flip x) ∧ ¬active (flip x) ∧ flip (flip x)=x ∧
      shade (flip x)%2≠shade x%2 := by
  rcases x with ⟨m,x,j⟩|⟨a,b⟩
  · simp [valid,mockPart,active,flip,shade,encode,Cell.color,Lattice.mirror] at *
    grind
  · exact False.elim (q trivial)

def matched (p r N : Int) : Match (valid p r N) shade := by
  obtain ⟨f,h⟩ := activeMatch p r N
  refine ⟨fun z => if active z then f z else flip z,?_⟩
  intro x v
  by_cases q : active x
  · obtain ⟨⟨a,b⟩,w,t⟩ := h x ⟨v,q⟩
    simp only [ite_eq_left q,ite_eq_left b]
    exact ⟨a,w,t⟩
  · obtain ⟨a,b,w,t⟩ := flipSpec p r N x v q
    simp only [ite_eq_right q,ite_eq_right b]
    exact ⟨a,w,t⟩

#print axioms matched
end Special

noncomputable section
def mockJRank (p r N : Int) (h : 0<r ∧ 2*r<p) :=
  total (enum (finiteMockPart p r N h)) (fun z => sigma z.1)

namespace Special

def items (p r N : Int) (h : 0<r ∧ 2*r<p) : List Raw :=
  (enum (finiteMockPart p r N h)).map Sum.inl ++
  (enum (finiteMockCone p r N h)).map Sum.inr

theorem itemsMem (p r N : Int) (h : 0<r ∧ 2*r<p) (x : Raw) :
    x ∈ items p r N h ↔ valid p r N x := by
  cases x <;> simp [items,enumMem,valid]

theorem itemsND (p r N : Int) (h : 0<r ∧ 2*r<p) : (items p r N h).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ (R:=fun x y => x≠y) ?_ (Pick.noRepeat _),
          List.Pairwise.map _ (R:=fun x y => x≠y) ?_ (Pick.noRepeat _),?_⟩
  · intros; simp_all
  · intros; simp_all
  · simp;grind

def weight (x : Raw) := sigma (shade x)

theorem zero (p r N : Int) (h : 0<r ∧ 2*r<p) : total (items p r N h) weight=0 := by
  obtain ⟨f,g⟩ := matched p r N
  have u (x : Raw) (v : x ∈ items p r N h) :
      f x ∈ items p r N h ∧ f (f x)=x ∧ weight (f x)= -weight x := by
    obtain ⟨a,b,c⟩ := g x ((itemsMem _ _ _ _ _).mp v)
    exact ⟨(itemsMem _ _ _ _ _).mpr a,b,by unfold weight sigma;split <;> split <;> omega⟩
  have a := permute (itemsND p r N h) f (fun x v => ⟨(u x v).1,(u x v).2.1⟩)
  have b := totalPerm a weight
  rw [List.map_map,List.map_congr_left (f:=weight ∘ f) (g:=fun x => -weight x)
    (fun x v => (u x v).2.2)] at b
  have neg (l : List Raw) :
      (l.map (fun x => -weight x)).sum = -(l.map weight).sum := by
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih];omega
  rw [neg] at b
  unfold total;omega

theorem minus (x : Int × Int) : weight (.inr x) = -mockSign x := by
  rcases x with ⟨a,b⟩
  simp [mockSign,weight,shade,encode,Cell.color,Tiles.parity,Tiles.definite,sigma]
  split <;> split <;> split <;> omega

end Special

open Special (weight)
theorem mockSpecialization (p r N : Int) (h : 0<r ∧ 2*r<p) :
    mockQ p r N h = mockJRank p r N h := by
  have z := Special.zero p r N h
  have a : (weight ∘ Sum.inl) = (fun x : MockPart => sigma x.1) := by
    funext x;rcases x with ⟨m,x,j⟩;rfl
  have b : ∀ l : List (Int × Int),
      (l.map (weight ∘ Sum.inr)).sum = -(l.map mockSign).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,ih,Function.comp_apply,Special.minus]
      omega
  simp only [Special.items,total,List.map_append,List.sum_append,List.map_map,a,b] at z
  unfold mockQ mockJRank total
  omega

#print axioms mockSpecialization
end
end OPAC.Dissect
