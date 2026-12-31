import MixedFamily

/-!
Multiply the two sides by 1-z and splice out the interior of each
reduced interval. The lower endpoint retains m, and the upper endpoint
becomes 1-m. This recovers the whole bilateral theta sum, with no
restriction on the integer index. The right-hand terms retain a bit
for multiplication by 1-z.
-/
namespace OPAC.Mixed.Series

abbrev DoubleTerm := Bool × Term

def doubled (F : Family) (i n : Int) (x : DoubleTerm) :=
  slice F (power x.1 i) n x.2
def doubleSign (F : Family) (i : Int) (x : DoubleTerm) :=
  color F (power x.1 i) x.2 + if x.1 then 1 else 0

instance (F : Family) (i n : Int) : DecidablePred (doubled F i n) :=
  fun x => by unfold doubled;infer_instance

theorem finiteDouble {F : Family} (ok : OK F) (i n : Int) : Small (doubled F i n) := by
  obtain ⟨l,h⟩ := finiteSlice ok i n
  obtain ⟨r,w⟩ := finiteSlice ok (i-1) n
  refine ⟨l.map (Prod.mk false) ++ r.map (Prod.mk true),?_⟩
  rintro ⟨s,x⟩ a
  cases s
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,h _ a,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,w _ a,rfl⟩))

def doubleMatch {F : Family} (ok : OK F) (i n : Int) :
    Match (doubled F i n) (doubleSign F i) := by
  let f (s : Bool) := (coefficient ok (power s i) n)
  refine ⟨fun z => (z.1,(f z.1).run z.2),?_⟩
  rintro ⟨s,x⟩ g
  obtain ⟨v,r,w⟩ := (f s).spec x g
  exact ⟨v,by simp [r],by simp only [doubleSign];omega⟩

def inside (F : Family) (i : Int) : DoubleTerm → Prop
| (s,.f m x _) => Intervals.reduced F.k m (rank x) (power (!s) i)
| (_,.h _) => False

instance (F : Family) (i : Int) (z : DoubleTerm) : Decidable (inside F i z) := by
  rcases z with ⟨s,t⟩
  cases t <;> simp only [inside,Intervals.reduced] <;> infer_instance

def ends (F : Family) (i n : Int) (z : DoubleTerm) := doubled F i n z ∧ ¬inside F i z

def endMatch {F : Family} (ok : OK F) (i n : Int) :
    Match (ends F i n) (doubleSign F i) := by
  unfold ends
  apply removeMatched _ _ _ (fun _ h => h.1) (finiteDouble ok i n) (doubleMatch ok i n)
  refine ⟨fun z => (!z.1,z.2),?_⟩
  rintro ⟨s,t⟩ g
  cases t with
  | h => simp [inside] at g
  | f m x c =>
    cases s <;> simp [doubled,slice,inside,doubleSign,color,power] at * <;> grind

inductive BilateralTerm where
| f (m : Int) (x : Shape) (c : Bool)
| h (s : Bool) (l : Label)
deriving DecidableEq

def bilateralSlice (F : Family) (i n : Int) : BilateralTerm → Prop
| .f m x c => copies F c ∧ IsPart x ∧ rank x + F.k*m=i ∧
    scale F*Lattice.T m + 2*base F*x.sum=n
| .h s l => rhs F (power s i) n l

def bilateralSign (F : Family) (i : Int) : BilateralTerm → Int
| .f m _ _ => m
| .h s l => rhsSign F (power s i) l + if s then 1 else 0

def foldIndex : BilateralTerm → DoubleTerm
| .f m x c => if m≤0 then (false,.f m x c) else (true,.f (1-m) x c)
| .h s l => (s,.h l)

def unfoldIndex : DoubleTerm → BilateralTerm
| (s,.f m x c) => .f (if s then 1-m else m) x c
| (s,.h l) => .h s l

theorem endGo {F : Family} (ok : OK F) (i n : Int) (z : BilateralTerm)
    (g : bilateralSlice F i n z) :
    ends F i n (foldIndex z) ∧ unfoldIndex (foldIndex z)=z ∧
      doubleSign F i (foldIndex z)%2 = bilateralSign F i z%2 := by
  cases z with
  | h => exact ⟨⟨g,fun h => h⟩,rfl,rfl⟩
  | f m x c =>
    have pos : 0<F.k := by unfold OK at ok;omega
    obtain ⟨cp,v,r,w⟩ := g
    rw [foldIndex];split
    · rename_i q
      have a := Int.mul_pos pos (show 0<1-2*m by omega)
      simp [ends,doubled,slice,inside,Intervals.reduced,power,unfoldIndex,
            doubleSign,bilateralSign,color,cp,v,w]
      grind
    · rename_i q
      have a := Int.mul_pos pos (show 0<2*m-1 by omega)
      simp [ends,doubled,slice,inside,Intervals.reduced,power,unfoldIndex,
            doubleSign,bilateralSign,color,Lattice.mirror,cp,v,w]
      grind

theorem endBack {F : Family} (ok : OK F) (i n : Int) (z : DoubleTerm) (g : ends F i n z) :
    bilateralSlice F i n (unfoldIndex z) ∧ foldIndex (unfoldIndex z)=z := by
  rcases z with ⟨s,⟨m,x,c⟩|⟨l⟩⟩
  · obtain ⟨⟨cp,v,r,w⟩,e⟩ := g
    have pos : 0<F.k := by unfold OK at ok;omega
    have p : m≤0 := by
      exact ((Intervals.survive pos m (rank x) (power s i)).mp
        (by simp only [Intervals.reduced] at r;omega)).1
    have q : ¬ 1-m≤0 := by omega
    cases s <;> simp [Intervals.reduced,power,inside] at r e <;>
      simp [unfoldIndex,bilateralSlice,foldIndex,Lattice.mirror,p,q,cp,v,w] <;> grind
  · exact ⟨g.1,rfl⟩

theorem finiteBilateral {F : Family} (ok : OK F) (i n : Int) : Small (bilateralSlice F i n) := by
  obtain ⟨l,h⟩ := finiteDouble ok i n
  exact ⟨l.map unfoldIndex,fun z g => List.mem_map.mpr ⟨foldIndex z,
    h _ (endGo ok i n z g).1.1,(endGo ok i n z g).2.1⟩⟩

def bilateral {F : Family} (ok : OK F) (i N : Int) :
    Match (bilateralSlice F i (2*N)) (bilateralSign F i) :=
  transport _ _ _ _ foldIndex unfoldIndex (endGo ok i (2*N)) (endBack ok i (2*N))
    (endMatch ok i (2*N))

#print axioms finiteBilateral
#print axioms bilateral
end OPAC.Mixed.Series
