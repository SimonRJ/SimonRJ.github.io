import CrankCoords
import ModifiedRank
import Slots
/-!
Berkovich--Garvan pseudo-conjugation on the actual partition subtype.
There are no hypotheses on a coefficient sequence in these constructions.
-/
namespace OPAC.Crank
open Port Fibre
variable {n : Nat}

abbrev Coords (n : Nat) := {d : Data // d.ok ∧ d.size=n}
def read (h : 2≤n) (x : Part n) : Coords n :=
  ⟨Data.encode x.val,by
    obtain ⟨g,_,s⟩ := Data.encodeSpec x.property.1 (by rw [x.property.2];exact h)
    exact ⟨g,s.trans x.property.2⟩⟩
def draw (d : Coords n) : Part n :=
  ⟨d.val.rows,(Data.rowsSpec d.property.1).1,
    (Data.rowsSpec d.property.1).2.2.trans d.property.2⟩
def swap (d : Coords n) : Coords n :=
  ⟨d.val.reflect,(Data.reflectSpec _ d.property.1).1,
    (Data.reflectSpec _ d.property.1).2.1.trans d.property.2⟩
theorem readDraw (h : 2≤n) (d : Coords n) : read h (draw d)=d :=
  Subtype.ext (Data.rowsSpec d.property.1).2.1
theorem drawRead (h : 2≤n) (x : Part n) : draw (read h x)=x :=
  Subtype.ext (Data.encodeSpec x.property.1 (by rw [x.property.2];exact h)).2.1
def coordinates (h : 2≤n) : Bij (Part n) (Coords n) :=
  ⟨read h,draw,drawRead h,readDraw h⟩
def I (h : 2≤n) (x : Part n) := draw (swap (read h x))
theorem readI (h : 2≤n) (x : Part n) : read h (I h x)=swap (read h x) :=
  readDraw h _
theorem twice (h : 2≤n) (x : Part n) : I h (I h x)=x := by
  rw [I,readI,show swap (swap (read h x))=read h x from
    Subtype.ext (Data.reflectSpec _ (read h x).property.1).2.2.1,drawRead]
theorem negates (h : 2≤n) (x : Part n) : crank (I h x).val= -crank x.val := by
  rw [←loadCrank,←loadCrank]
  change (read h (I h x)).val.load = -(read h x).val.load
  rw [readI]
  exact (Data.reflectSpec _ (read h x).property.1).2.2.2

theorem rowColumn (h : 2≤n) (x : Part n) :
    ((I h x).val = [n] ↔ x.val=List.replicate n 1) ∧
    ((I h x).val = List.replicate n 1 ↔ x.val=[n]) := by
  have e (side : Bool) : (Data.edge n [] side).ok := ⟨h,by simp [Bare,Valid]⟩
  have f (y : Part n) (side : Bool) (k : y.val=(Data.edge n [] side).rows) :
      (I h y).val=(Data.edge n [] (!side)).rows := by
    change (Data.encode y.val).reflect.rows=_
    rw [k,(Data.rowsSpec (e side)).2.1];rfl
  exact ⟨⟨fun b => by simpa only [twice,Bool.not_true,Bool.not_false,Data.rows,add,List.nil_append] using f (I h x) true b, f x false⟩,
    ⟨fun b => by simpa only [twice,Bool.not_true,Bool.not_false,Data.rows,add,List.nil_append] using f (I h x) false b,f x true⟩⟩

def modified (p : Nat) (x : Part n) : Int :=
  if x.val=[n] then (n:Int)-p else
  if x.val=List.replicate n 1 then (p:Int)-n else crank x.val

theorem modifiedNegates (h : 2≤n) (p : Nat) (x : Part n) :
    modified p (I h x)= -modified p x := by
  have disj (u : x.val=[n]) (v : x.val=List.replicate n 1) : False := by
    have := congrArg List.length (u.symm.trans v)
    simp at this;omega
  unfold modified
  simp only [(rowColumn h x).1,(rowColumn h x).2,negates]
  by_cases e : x.val=[n]
  · rw [ite_eq_right (disj e),ite_eq_left e,ite_eq_left e];omega
  rw [ite_eq_right e,ite_eq_right e];split <;> omega

theorem unchanged (p : Nat) (x : Part n) (h : 2≤n) :
    modified p x % p=crank x.val % p := by
  have g (y : Part n) (r : y.val=[n]) : crank y.val=n := by
    rw [←loadCrank,r]
    have e : (Data.edge n [] true).ok := ⟨h,by simp [Bare,Valid]⟩
    change (Data.encode (Data.edge n [] true).rows).load=_
    rw [(Data.rowsSpec e).2.1];rfl
  unfold modified
  split
  · rename_i r;rw [g x r,Int.sub_emod];simp
  split
  · rename_i c
    have k := g (I h x) ((rowColumn h x).1.mpr c)
    rw [negates] at k
    rw [show (p:Int)-n= -(n:Int)+p by omega,Int.add_emod_right,show crank x.val= -(n:Int) by omega]
  · rfl

theorem fixed (h : 2≤n) (x : Part n) :
    I h x=x ↔ ∃ u a e, (read h x).val=Data.core u a u a e := by
  have c : I h x=x ↔ (read h x).val.reflect=(read h x).val := by
    constructor
    · intro k; change (swap (read h x)).val=_;rw [←readI,k]
    · intro k;rw [I,show swap (read h x)=read h x from Subtype.ext k,drawRead]
  rw [c]
  cases (read h x).val with
  | edge u a side => cases side <;> simp [Data.reflect]
  | core u a v b e => simp [Data.reflect];grind

/-- Coordinates directly underlying the fixed-point generating function.
Here the summation over the residual ones e is explicit. -/
abbrev FixedData (n : Nat) :=
  {d : Nat × Shape × Nat // 0<d.1 ∧ Bare d.1 d.2.1 ∧
    d.1*(d.1+2)+2*d.2.1.sum+d.2.2=n}
abbrev Fixed (h : 2≤n) := {x : Part n // I h x=x}
def fixedIn (h : 2≤n) (d : FixedData n) : Fixed h := by
  obtain ⟨⟨u,a,e⟩,p,g,s⟩ := d
  let c : Coords n := ⟨Data.core u a u a e,⟨p,g,p,g⟩,by
    change u*(u+2)+2*a.sum+e=n at s
    rw [Nat.mul_add] at s
    rw [Data.size];omega⟩
  exact ⟨draw c,(fixed _ _).mpr ⟨u,a,e,by rw [readDraw]⟩⟩

def values : Data → Nat × Shape × Nat
| .core u a _ _ e => (u,a,e)
| .edge u a _ => (u,a,0)
def fixedOut (h : 2≤n) (x : Fixed h) : FixedData n :=
  ⟨values (read h x.val).val,by
    obtain ⟨u,a,e,t⟩ := (fixed _ _).mp x.property
    obtain ⟨r,s⟩ := (read h x.val).property
    rw [t] at r s ⊢
    refine ⟨r.1,r.2.1,?_⟩
    simp only [Data.size,values,Nat.mul_add] at s ⊢
    omega⟩

def fixedParameters (h : 2≤n) : Bij (Fixed h) (FixedData n) where
  f := fixedOut h
  g := fixedIn h
  left x := by
    apply Subtype.ext
    change draw _=x.val
    apply (show ∀ a b : Part n, (read h a).val=(read h b).val → a=b from
      fun a b q => by have := congrArg draw (Subtype.ext q : read h a=read h b)
                      rwa [drawRead,drawRead] at this)
    rw [readDraw]
    obtain ⟨u,a,e,t⟩ := (fixed _ _).mp x.property
    change Data.core (values (read h x.val).val).1 (values (read h x.val).val).2.1
      (values (read h x.val).val).1 (values (read h x.val).val).2.1
      (values (read h x.val).val).2.2=_
    rw [t];rfl
  right d := by
    obtain ⟨⟨u,a,e⟩,p,g,s⟩ := d
    apply Subtype.ext
    simp only [fixedOut,fixedIn,readDraw,values]

#print axioms fixedParameters
#print axioms modifiedNegates
#print axioms unchanged
#print axioms twice
#print axioms negates
end OPAC.Crank
