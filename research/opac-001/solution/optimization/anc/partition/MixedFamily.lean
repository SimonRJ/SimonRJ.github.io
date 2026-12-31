import Mixed
import Third

/-!
Put all five reduced-interval identities in the same format.
For the three common-base identities the copy bit is active at k=3.
-/
namespace OPAC.Mixed.Series
structure Family where
  k : Int
  common : Bool

def OK (s : Family) := s.k=1 ∨ s.k=2 ∨ (s.k=3 ∧ s.common=true)
def base (s : Family) := if s.common then 1 else d s.k
def scale (s : Family) := if s.common then 1 else s.k
def copies (s : Family) (c : Bool) := c=false ∨ s.k=3

inductive Label where
 | mix (b : Int) (t : Bool)
 | com (t : Tiles.Tag) (a b : Int) (c : Bool)
deriving DecidableEq

def rhs (s : Family) (i n : Int) : Label → Prop
| .mix b t => s.common=false ∧ Mixed.slice s.k i n (.h b t)
| .com t a b c => s.common=true ∧ Cell.slice s.k i n (.h t a b c)
def rhsSign (s : Family) (i : Int) : Label → Int
| .mix b t => Mixed.color s.k i (.h b t)
| .com t a b c => Cell.color (.h t a b c)

inductive Term where
| f (m : Int) (x : Shape) (c : Bool)
| h (l : Label)
deriving DecidableEq

def slice (s : Family) (i n : Int) : Term → Prop
| .f m x c => copies s c ∧ IsPart x ∧ Intervals.reduced s.k m (rank x) i ∧
    scale s*Lattice.T m + 2*base s*x.sum=n
| .h l => rhs s i n l

def color (s : Family) (i : Int) : Term → Int
| .f m _ _ => m
| .h l => rhsSign s i l

instance (s : Family) (i n : Int) (l : Label) : Decidable (rhs s i n l) := by
  cases l <;> simp only [rhs] <;> infer_instance
instance (s : Family) (i n : Int) (x : Term) : Decidable (slice s i n x) := by
  cases x <;> simp only [slice,copies,Intervals.reduced] <;> infer_instance

def toCommon (i : Int) : Term → Cell
| .f m x c => .f i m c x
| .h (.com t a b c) => .h t a b c
| .h (.mix ..) => .f i 0 false []

def fromCommon : Cell → Term
| .f _ m c x => .f m x c
| .h t a b c => .h (.com t a b c)

theorem commonGo {s : Family} (ok : OK s) (e : s.common=true) (i n : Int)
    (x : Term) (v : slice s i n x) : Cell.slice s.k i n (toCommon i x) ∧
    fromCommon (toCommon i x)=x ∧ Cell.color (toCommon i x)%2=color s i x%2 := by
  rcases x with ⟨m,x,c⟩ | ⟨⟨b,t⟩|⟨t,a,b,c⟩⟩
  · simp [slice,copies,scale,base,e] at v
    simp [Cell.slice,Cell.valid,Cell.index,Cell.energy,Cell.color,toCommon,fromCommon,
      color,Network.copies]
    unfold OK at ok
    grind
  · simp [slice,rhs,e] at v
  · exact ⟨v.2,rfl,rfl⟩

theorem commonBack {s : Family} (e : s.common=true) (i n : Int) (x : Cell)
    (v : Cell.slice s.k i n x) : slice s i n (fromCommon x) ∧ toCommon i (fromCommon x)=x := by
  cases x with
  | h => exact ⟨⟨e,v⟩,rfl⟩
  | f j m c x =>
    simp [Cell.slice,Cell.valid,Cell.index,Cell.energy,Network.copies] at v
    simp [slice,copies,scale,base,e,toCommon,fromCommon]
    grind

def toMix : Term → Mixed.Term
| .f m x _ => .f m x
| .h (.mix b t) => .h b t
| .h (.com ..) => .h 0 false
def fromMix : Mixed.Term → Term
| .f m x => .f m x false
| .h b t => .h (.mix b t)

theorem mixGo {s : Family} (ok : OK s) (e : s.common=false) (i n : Int)
    (x : Term) (v : slice s i n x) : Mixed.slice s.k i n (toMix x) ∧
    fromMix (toMix x)=x ∧ Mixed.color s.k i (toMix x)%2=color s i x%2 := by
  rcases x with ⟨m,x,c⟩ | ⟨⟨b,t⟩|⟨t,a,b,c⟩⟩
  · simp [slice,copies,scale,base,e] at v
    simp [Mixed.slice,Mixed.color,toMix,fromMix,color]
    unfold OK at ok
    grind
  · exact ⟨v.2,rfl,rfl⟩
  · simp [slice,rhs,e] at v

theorem mixBack {s : Family} (e : s.common=false) (i n : Int) (x : Mixed.Term)
    (v : Mixed.slice s.k i n x) : slice s i n (fromMix x) ∧ toMix (fromMix x)=x := by
  cases x with
  | h => exact ⟨⟨e,v⟩,rfl⟩
  | f => simp [Mixed.slice] at v; simp [slice,scale,base,e,copies,fromMix,toMix,v]

def coefficient {s : Family} (ok : OK s) (i n : Int) : Match (slice s i n) (color s i) := by
  cases e : s.common with
  | false =>
    have z : Mixed.OK s.k := by unfold OK at ok;unfold Mixed.OK;grind
    exact transport _ _ _ _ toMix fromMix (mixGo ok e i n) (mixBack e i n)
      (Mixed.coefficient z i n)
  | true =>
    have z : s.k=1 ∨ s.k=2 ∨ s.k=3 := by unfold OK at ok;grind
    exact transport _ _ _ _ (toCommon i) fromCommon (commonGo ok e i n) (commonBack e i n)
      (Cell.threeSignedIdentities _ i n z)

theorem finiteSlice {s : Family} (ok : OK s) (i n : Int) : Small (slice s i n) := by
  cases e : s.common with
  | false =>
    have z : Mixed.OK s.k := by unfold OK at ok;unfold Mixed.OK;grind
    obtain ⟨l,h⟩ := Mixed.finiteSlice z i n
    exact ⟨l.map fromMix,fun x v => List.mem_map.mpr ⟨toMix x,
      h _ (mixGo ok e i n x v).1,(mixGo ok e i n x v).2.1⟩⟩
  | true =>
    obtain ⟨l,h⟩ := Cell.smallObs s.k i n
    exact ⟨l.map (fromCommon ∘ Prod.snd),fun x v => List.mem_map.mpr ⟨(false,toCommon i x),
      h _ (commonGo ok e i n x v).1,(commonGo ok e i n x v).2.1⟩⟩

#print axioms coefficient
#print axioms finiteSlice
end OPAC.Mixed.Series
