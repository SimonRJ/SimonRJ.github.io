import Walk
import Dyson
import Lattice
namespace OPAC

-- A finite cover need not be disjoint or contained in the predicate.
def Small {α : Type} (P : α → Prop) := ∃ xs : List α, ∀ x, P x → x ∈ xs

def restrictList {α : Type} (p : α → Prop) [DecidablePred p]
    (l : List α) : List {x // p x} :=
  l.filterMap fun x => if h : p x then some ⟨x,h⟩ else none

theorem restricted {α : Type} {p : α → Prop} (s : Small p) :
    ∃ l : List {x // p x}, ∀ x, x ∈ l := by
  classical
  obtain ⟨l,c⟩ := s
  refine ⟨restrictList p l,?_⟩
  rintro ⟨x,h⟩
  exact List.mem_filterMap.mpr ⟨x,c x h,by simp [h]⟩

def box (r : Nat) := (List.range (2*r+1)).map fun (n : Nat) => (n:Int)-r
theorem boxSpec {r : Nat} {a : Int} (l : -(r:Int) ≤ a) (h : a ≤ r) : a ∈ box r :=
  List.mem_map.mpr ⟨(a+r).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem widthSum (x : Shape) : width x ≤ x.sum := by
  cases x <;> simp [width]

def shapes (n : Nat) := (List.range (n+1)).flatMap parts
theorem shapesSpec {x : Shape} {n : Nat} (v : IsPart x) (h : x.sum ≤ n) : x ∈ shapes n := by
  refine List.mem_flatMap.mpr ⟨x.sum,List.mem_range.mpr (by omega),?_⟩
  exact (spec _ _ _ _ (by omega)).mpr ⟨mono (xs:=x) v (widthSum x),rfl⟩

theorem triangleBounds (m : Int) :
    0 ≤ Lattice.T m ∧ -m ≤ Lattice.T m + 1 ∧ m ≤ Lattice.T m + 1 := by
  unfold Lattice.T
  by_cases a : m≤0
  · have := Int.mul_nonneg (show 0 ≤ -m by omega) (show 0 ≤ -m by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m-1 by omega)
    grind

theorem latticeBounds (a b : Int) :
    (a.natAbs:Int)+b.natAbs ≤ Lattice.D a b ∧
    (((0≤a ∧ 0≤b) ∨ (a<0 ∧ b<0)) → (a.natAbs:Int)+b.natAbs ≤ Lattice.Q a b) := by
  have f : ∀ z : Int, (z.natAbs:Int) ≤ z*z ∧ 0 ≤ z*z+z := by
    intro z
    by_cases e : z≤0
    · by_cases q : z=0
      · subst z;decide
      have eq : (z.natAbs:Int)= -z := by omega
      have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z-1 by omega)
      grind
    · have := Int.mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z-1 by omega)
      have eq : (z.natAbs:Int)=z := by omega
      grind
  have u := f a
  have v := f b
  unfold Lattice.D Lattice.Q
  constructor
  · grind
  rintro (⟨x,y⟩|⟨x,y⟩)
  · have := Int.mul_nonneg x y
    grind
  · have h := Int.mul_nonneg (show 0≤ -a-1 by omega) (show 0≤ -b-1 by omega)
    have ab := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -b by omega)
    grind

variable {X : Type}
structure Match (P : X → Prop) (c : X → Int) where
  run : X → X
  spec : ∀ x, P x → P (run x) ∧ run (run x)=x ∧ c (run x)%2≠c x%2

def matchSplice [DecidableEq X] (P : X → Prop) [DecidablePred P] (color : X → Int) (a b : X → X) (fin : Small P)
    (ha : ∀ x, P x → P (a x) ∧ a (a x)=x ∧ color (a x)%2≠color x%2)
    (hb : ∀ x, P x → P (b x) ∧ b (b x)=x ∧ (b x≠x → color (b x)%2≠color x%2)) :
    Match (fun x => P x ∧ b x=x) color := by
  have access (x : X) (h : P x ∧ b x=x) : Acc (Follows a b) x := by
    classical
    obtain ⟨l,u⟩ := restricted fin
    let s : Splice {x // P x} :=
      {nodes:=l, full:=u, a:=fun x => ⟨a x.val,(ha _ x.property).1⟩,
       b:=fun x => ⟨b x.val,(hb _ x.property).1⟩,
       aa:=fun x => Subtype.ext (ha _ x.property).2.1,
       bb:=fun x => Subtype.ext (hb _ x.property).2.1,
       sign:=fun x => decide (color x.val %2=1),
       flip:=by
         rintro ⟨x,h⟩
         have := (ha x h).2.2
         apply Bool.eq_iff_iff.mpr; simp;omega
       inner:=by
         rintro ⟨x,h⟩ ne
         have g : b x≠x := fun e => ne (Subtype.ext e)
         have := (hb x h).2.2 g
         apply Bool.eq_iff_iff.mpr; simp;omega}
    obtain ⟨y,p,_⟩ := s.splice (x:=⟨x,h.1⟩) (Subtype.ext h.2)
    exact Splice.reaches p (fun _ => rfl) (fun _ => rfl)
  let f (x : X) := if h : P x ∧ b x=x then follow a b x (access x h) else x
  refine ⟨f,?_⟩
  classical
  obtain ⟨l,u⟩ := restricted fin
  let s : Splice {x // P x} :=
    {nodes:=l, full:=u, a:=fun x => ⟨a x.val,(ha _ x.property).1⟩,
     b:=fun x => ⟨b x.val,(hb _ x.property).1⟩,
     aa:=fun x => Subtype.ext (ha _ x.property).2.1,
     bb:=fun x => Subtype.ext (hb _ x.property).2.1,
     sign:=fun x => decide (color x.val %2=1),
     flip:=by
       rintro ⟨x,h⟩
       have := (ha x h).2.2
       apply Bool.eq_iff_iff.mpr; simp;omega
     inner:=by
       rintro ⟨x,h⟩ ne
       have g : b x≠x := fun e => ne (Subtype.ext e)
       have := (hb x h).2.2 g
       apply Bool.eq_iff_iff.mpr; simp;omega}
  intro x hx
  have e (z : X) (h : P z ∧ b z=z) : ∃ y, s.Path ⟨z,h.1⟩ y ∧ f z=y.val := by
    have t := s.splice (x:=⟨z,h.1⟩) (Subtype.ext h.2)
    obtain ⟨y,p,_⟩ := t
    refine ⟨y,p,?_⟩
    simp only [f,dite_eq_left h]
    exact Splice.followSpec p (fun _ => rfl) (fun _ => rfl) _
  obtain ⟨y,p,h⟩ := e x hx
  have r := s.reverse p
  have q : P y.val ∧ b y.val=y.val := ⟨y.property,congrArg Subtype.val r.2⟩
  obtain ⟨z,t,j⟩ := e y.val q
  have eq := s.only (s.finishPath r.1 (Subtype.ext hx.2)) z t
  have op := s.opposite p
  change decide (color y.val%2=1) = !decide (color x%2=1) at op
  rw [h,j,← eq]
  exact ⟨q,rfl,by intro g;rw [g] at op;cases e : decide (color x%2=1) <;> simp [e] at op⟩
end OPAC
