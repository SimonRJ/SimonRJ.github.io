import VariationOne
import VariationRepairs

/-! The sharp bounds, with their quantifiers over permutations and powers.
All statements here are about the given reflection on individual objects. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h a n k : Nat} {e : Int}

theorem oneNecessary (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    {F : Bij (Part n) (Part n)} (l : Laws (Crank.rankWorld n) h F) :
    1≤Exceptions l ∧ (Exceptions l=1 →
      ∀ b, Spread (Crank.rankWorld n) F b ↔ 2*(n:Int)-2≤b) := by
  have hp : 5≤modulus h := by unfold modulus period;omega
  have p := (inventories (n:=n) (by omega)).1
  have t := weightList l
  rw [rankScores] at t
  have s := inventorySupport p t
  constructor
  · have aux (os : List (Cycle (modulus h))) (u : ∀ o∈os, Ends ((n:Int)-1) o) :
        count os (hit (-((n:Int)-1)))≤count os exceptional := by
      induction os with
      | nil => simp [count]
      | cons o os ih =>
        have e := ih (fun y m => u y (List.mem_cons_of_mem _ m))
        have d : hit (-((n:Int)-1)) o≤exceptional o := by
          unfold hit exceptional
          split
          · rename_i q
            obtain ⟨x,m,y,r,w⟩ := endsWide hp (u o (by simp)) (.inl q)
            split
            · rename_i c;have := c x m y r;omega
            · omega
          · split <;> omega
        rw [count_cons,count_cons]
        omega
    have := aux _ s.ends
    rw [s.low] at this
    exact this
  · intro c b
    obtain ⟨o,m,lw,rw,_,_⟩ := oneExceptional hp s c
    constructor
    · intro u
      have := fromWords l u m _ lw _ rw
      omega
    · intro v x i
      have bounds (y : Part n) := p.ends ((Crank.rankWorld n).wt y)
        (by rw [←rankScores];exact List.mem_map.mpr ⟨y,(Crank.rankWorld n).full y,rfl⟩)
      have := bounds x
      have := bounds (Fibre.run F.f x i)
      omega

theorem allOtherLower (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2)
    (w : ∀ {G}, (q : Laws A h G) → Lower q e) : OtherLower A h a := by
  intro G g
  obtain ⟨i,d⟩ := inverseStep hs lo hi
  have q := powLaw g i
  have l : Laws A h (power G i) := ⟨fun x => (powRes g x i).trans d,q.cycle,q.flip⟩
  exact otherLower hs lo hi l w g

def Simultaneous (A : World X) (h : Nat) (e : Int) :=
  ∃ (F : Bij X X) (l : Laws A h F), Attains l e ∧
      ∀ a : Nat, 2≤a → a≤period h-2 → OtherSharp A h a (power F a)

theorem rankMinima (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    (∀ {F}, (l : Laws (Crank.rankWorld n) h F) → Lower l (rankE (modulus h) n)) ∧
    (∀ a : Nat, 2≤a → a≤period h-2 → OtherLower (Crank.rankWorld n) h a) ∧
    ((39≤n → Tail.RankDecreasing n) → Simultaneous (Crank.rankWorld n) h (rankE (modulus h) n)) := by
  refine ⟨rankLower prog,fun _ a b => allOtherLower (by omega) a b (rankLower prog),?_⟩
  intro q
  obtain ⟨F,l,r⟩ := rankOptimal prog q
  exact ⟨F,l,r,fun _ a b => otherSharp (by omega) a b l r.1⟩

theorem crankNecessary (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    (∀ {F}, (l : Laws (Crank.ordinary v) h F) → Lower l (crankE k)) ∧
    ∀ a : Nat, 2≤a → a≤period h-2 → OtherLower (Crank.ordinary v) h a :=
  ⟨crankLower v pos prog,fun _ a b => allOtherLower (by omega) a b (crankLower v pos prog)⟩

theorem crankMinima (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    (C : Int → Int) (f : finite C) (e : (Crank.adjusted v (period h)).n=expand h 1 C)
    (nn : ∀ i, 0≤C i) (endpt : 1≤C ((n:Int)-h-2)) (near : k=1 → 1≤C 1)
    (cap : (Tail.s n:Int)≤C 0+(if k=1 then 2 else 0)) :
    Simultaneous (Crank.ordinary v) h (crankE k) := by
  obtain ⟨F,l,r⟩ := crankAttain v pos prog (crankCoefficients v pos prog C f e nn endpt near cap)
  exact ⟨F,l,r,fun _ a b => otherSharp (by omega) a b l r.1⟩

#print axioms oneNecessary
#print axioms oneExists
#print axioms rankMinima
#print axioms crankNecessary
#print axioms crankMinima
#print axioms fourRepairs
end
end OPAC.Variation.Perm
