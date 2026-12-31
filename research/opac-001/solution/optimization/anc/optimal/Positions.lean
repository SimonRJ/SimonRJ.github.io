import BinaryWords
import Universal
/-! The elementary facts of the binary-word section: the range of the middle position, the
parity count, words with two ones, and the largest jump of a rotation. -/
namespace OPAC.Words
open OPAC.Fibre OPAC.Variation.Perm Classical
noncomputable section

/-- For sum `w` and first position `a` the middle positions form this range. -/
theorem middle {h a b w : Int} (_ : -h≤a) :
    (a<b ∧ b<w-a-b ∧ w-a-b≤h) ↔
      max (a+1) (w-a-h)≤b ∧ b≤min (h-1) ((w-a-1)/2) := by omega

/-- At sum zero the reflected triple is itself exactly for `b=0`, and otherwise exactly one
of the two has a positive middle position. -/
theorem middleZero {a b : Int} :
    ((-(-a-b),-b,-a)=(a,b,-a-b) ↔ b=0) ∧ (b≠0 → (0<b ↔ ¬0< -b)) := by
  constructor
  · simp only [Prod.mk.injEq];omega
  · omega

/-- The solutions of `2a+3b=t` are counted by the `b` in `[0,t/3]` with the parity of `t`. -/
theorem parityCount (t : Nat) :
    (∀ b : Nat, (∃ a : Nat, 2*a+3*b=t) ↔ b∈(List.range (t/3+1)).filter (fun b => b%2=t%2)) ∧
    (((List.range (t/3+1)).filter (fun b => b%2=t%2)).length:Int)=ways t := by
  constructor
  · intro b
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨a,e⟩;omega
    · rintro ⟨u,v⟩;exact ⟨(t-3*b)/2,by omega⟩
  · have g : ∀ n e : Nat, e<2 →
        ((List.range n).filter (fun b => b%2=e)).length=(n+1-e)/2 := by
      intro n e v
      induction n with
      | zero => simp;omega
      | succ n ih =>
        rw [List.range_succ,List.filter_append,List.length_append,ih]
        by_cases u : n%2=e
        · simp [u];omega
        · simp [u];omega
    rw [g _ _ (by omega)]
    unfold ways
    rw [ite_eq_right (by omega)]
    omega

/-! Words with two ones. -/
abbrev Pair (h : Nat) := {x : Int × Int // -(h:Int)≤x.1 ∧ x.1<x.2 ∧ x.2≤(h:Int)}
def pairSpace (h : Nat) : World (Pair h) where
  all := ((pairs (OPAC.Fibre.span h) (fun _ => OPAC.Fibre.span h)).filter
    (fun x => decide (-(h:Int)≤x.1 ∧ x.1<x.2 ∧ x.2≤(h:Int)))).attachWith _
      fun x m => by simpa using (List.mem_filter.mp m).2
  full x := (List.mem_attachWith _ x).mpr (List.mem_filter.mpr
    ⟨pairMem.mpr ⟨spanMem.mpr (by have := x.property;omega),spanMem.mpr (by have := x.property;omega)⟩,
      decide_eq_true x.property⟩)
  nodup := ndAttach ((ndPairs (ndSpan h) (fun _ => ndSpan h)).filter _) _
  wt x := x.val.1+x.val.2
  rev x := ⟨(-x.val.2,-x.val.1),by have := x.property;dsimp only;omega⟩
  inv x := by apply Subtype.ext;simp
  flip x := by dsimp only;omega

theorem residueRun {X : Type} {A : World X} {F : Bij X X} {h : Nat}
    (l : Variation.Perm.Laws A h F) (x : X) :
    ∃ i, A.wt (Fibre.run F.f x i)%modulus h=0 := by
  have p := room h
  refine ⟨((-A.wt x)%modulus h).toNat,?_⟩
  rw [stepRun l]
  have := Int.emod_nonneg (-A.wt x) (Int.ne_of_gt p)
  rw [Int.toNat_of_nonneg this,Int.add_emod,Int.emod_emod,←Int.add_emod]
  rw [show A.wt x+ -A.wt x=0 by omega];simp

/-- Every admissible action on words with two ones joins the two extreme words. -/
theorem twoSpread {h : Nat} (big : 1≤h) {F : Bij (Pair h) (Pair h)}
    (l : Variation.Perm.Laws (pairSpace h) h F) (b : Int) :
    Spread (pairSpace h) F b ↔ 2*(modulus h-2)≤b := by
  have m : modulus h=2*(h:Int)+1 := by unfold modulus period;omega
  constructor
  · intro s
    let top : Pair h := ⟨((h:Int)-1,h),by dsimp only;omega⟩
    obtain ⟨i,e⟩ := residueRun l top
    generalize q : Fibre.run F.f top i=z at e
    have fix : (pairSpace h).rev z=z := by
      have := z.property
      have w : z.val.1+z.val.2=0 := by
        change (z.val.1+z.val.2)%_=0 at e
        rw [m] at e
        obtain ⟨k,u⟩ := Int.dvd_of_emod_eq_zero e
        have : k=0 := by
          rcases Int.lt_trichotomy k 0 with t|t|t
          · have := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show 0≤2*(h:Int)+1 by omega)
            omega
          · exact t
          · have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤2*(h:Int)+1 by omega)
            omega
        subst k;omega
      apply Subtype.ext
      apply Prod.ext <;> simp only [pairSpace] <;> omega
    have r := reverseRun l top i
    rw [q,fix] at r
    -- twice `i` steps lead from the greatest word to the least, and the rest leads back
    have u : Fibre.run F.f top (i+i)=(pairSpace h).rev top := by rw [runAdd,q];exact r
    have back : Fibre.run F.f ((pairSpace h).rev top) (2*h*(i+i))=top := by
      rw [←u,←runAdd]
      exact (exactOrder l top _).mpr (by
        rw [show i+i+2*h*(i+i)=(2*h+1)*(i+i) by rw [Nat.add_mul];omega];simp)
    have := s ((pairSpace h).rev top) (2*h*(i+i))
    rw [back] at this
    simp only [pairSpace,top] at this
    omega
  · intro v x i
    have a := x.property
    have c := (Fibre.run F.f x i).property
    change (Fibre.run F.f x i).val.1+(Fibre.run F.f x i).val.2-(x.val.1+x.val.2)≤b
    omega
end
end OPAC.Words
#print axioms OPAC.Words.parityCount
