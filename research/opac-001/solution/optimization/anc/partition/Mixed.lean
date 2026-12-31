import MixedFunctional

/-!
Arbitrary mixed-base coefficient involutions. The input on the product
side is the bilateral theta series after geometric cancellation, encoded
by the reduced interval. The energy parameter is twice the q-exponent.
-/
namespace OPAC.Mixed

theorem smallObs {k : Int} (ok : OK k) (i n : Int) : Small (obs k i n) := by
  obtain ⟨l,h⟩ := small ok i n
  exact ⟨l.map (ret k),fun z g => List.mem_map.mpr ⟨send k z,
    h _ (encode ok i n z g).1.1,(encode ok i n z g).2.1⟩⟩

theorem finiteSlice {k : Int} (ok : OK k) (i n : Int) : Small (slice k i n) := by
  obtain ⟨l,h⟩ := smallObs ok i n
  exact ⟨l.map Prod.snd,fun x g => List.mem_map.mpr ⟨(false,x),h _ g,rfl⟩⟩

def Solved (k i n : Int) := Match (slice k i n) (color k i)

-- Splice the translated coefficient out of the two-sided match.
def backward {k : Int} (ok : OK k) (i n : Int)
    (g : Solved k (i-1) (n+step k i)) : Solved k i n := by
  have rest : Match (fun y => obs k i n y ∧ ¬ (obs k i n y ∧ y.1=false)) (signed k i) := by
    obtain ⟨f,h⟩ := g
    refine ⟨fun y => (true,f y.2),?_⟩
    rintro ⟨s,x⟩ ⟨v,t⟩
    cases s
    · exact False.elim (t ⟨v,rfl⟩)
    · obtain ⟨w,r,z⟩ := h x v
      exact ⟨⟨w,by simp⟩,by simp [r],by simp [signed,power];omega⟩
  have keep := removeMatched _ (fun y => obs k i n y ∧ y.1=false) _ (fun _ h => h.1)
    (smallObs ok i n) (functional ok i n) rest
  apply transport _ _ _ _ (fun x => (false,x)) Prod.snd _ _ keep
  · exact fun x v => ⟨⟨v,rfl⟩,rfl,by simp [signed,power]⟩
  · rintro ⟨s,x⟩ ⟨v,rfl⟩
    exact ⟨v,rfl⟩

theorem nonneg {k i n : Int} (ok : OK k) {x : Term} (v : slice k i n x) : 0 ≤ n := by
  cases x with
  | f m x =>
    have := triangleBounds m
    obtain ⟨_,_,rfl⟩ := v
    rcases ok with rfl | rfl <;> unfold d <;> omega
  | h b t =>
    obtain ⟨p,l,r,rfl⟩ := v
    exact Int.le_trans p (heightBound ok p l r)

def negative {k : Int} (ok : OK k) (i n : Int) (h : n<0) : Solved k i n :=
  ⟨id,fun _ v => False.elim (Int.not_le.mpr h (nonneg ok v))⟩

theorem falling {k i : Int} (ok : OK k) (hi : i≤0) : step k i < 0 := by
  rcases ok with rfl | rfl <;> unfold step Lattice.T d <;> omega

-- First decrease the power to zero. From that point the energy drops
-- strictly at every translation. This is the quadratic descent in two stages.
def nonpositive {k : Int} (ok : OK k) (i n : Int) (hi : i≤0) : Solved k i n := by
  suffices g : ∀ l : Nat, ∀ i n : Int, i≤0 → n<l → Solved k i n by
    exact g (n.toNat+1) i n hi (by omega)
  intro l
  induction l with
  | zero => intro i n _ h;exact negative ok i n (by omega)
  | succ l ih =>
    intro i n p h
    have := falling ok p
    exact backward ok i n (ih _ _ (by omega) (by omega))

def coefficient {k : Int} (ok : OK k) (i n : Int) : Match (slice k i n) (color k i) := by
  suffices g : ∀ l : Nat, ∀ i n : Int, i≤l → Solved k i n by
    exact g i.toNat i n (by omega)
  intro l
  induction l with
  | zero => intro i n h;exact nonpositive ok i n (by omega)
  | succ l ih =>
    intro i n h
    exact backward ok i n (ih _ _ (by omega))

def first (i N : Int) : Match (slice 1 i (2*N)) (color 1 i) :=
  coefficient (Or.inl rfl) i (2*N)
def second (i N : Int) : Match (slice 2 i (2*N)) (color 2 i) :=
  coefficient (Or.inr rfl) i (2*N)

#print axioms finiteSlice
#print axioms coefficient
#print axioms first
#print axioms second
end OPAC.Mixed
