import Outside
namespace OPAC.Port
abbrev Mark := Base × Nat
def marks (s : Bool) (N t : Int) (y : Mark) :=
  base N y.1 ∧ y.2<deg s ∧ special s (y.1.1%p s) ∧ target s (residue s t y.1)
def marksC (s : Bool) (t : Int) (y : Mark) :=
  y.1.1+(offset s (y.1.1%p s)+hue s (residue s t y.1))
theorem smallMarks (s : Bool) (N t : Int) : Small (marks s N t) := by
  have l : Small (fun j => j<deg s) := ⟨List.range _,fun _ h => List.mem_range.mpr h⟩
  exact ((smallBase N).prod l).sub (fun _ g => ⟨g.1,g.2.1⟩)
def home : Mark ⊕ EndPt → Base := Sum.elim Prod.fst Prod.fst
def tag : Mark ⊕ EndPt → Mix := Sum.map Prod.snd Prod.snd
def insert (b : Base) : Mix → Mark ⊕ EndPt := Sum.map (Prod.mk b) (Prod.mk b)
set_option synthInstance.maxSize 512
instance (s : Bool) (N t : Int) (x : Mark) : Decidable (marks s N t x) := by unfold marks;infer_instance
local instance : DecidableEq Mix := instDecidableEqOfLawfulBEq
local instance : DecidableEq (Mark ⊕ EndPt) := instDecidableEqOfLawfulBEq
def jointEnds (s : Bool) (N t : Int) :
    Match (Sum.elim (marks s N t) (ends s N t)) (Sum.elim (marksC s t) (endsC s)) := by
  apply combine _ _ home
  rintro ⟨m,x⟩
  by_cases g : base N (m,x)
  · have e : balancedE s (m%p s) (residue s t (m,x)) := by
      cases s
      · simpa [residue,p] using E5 (five m) (five (t-rank x))
      · simpa [residue,p] using E7 (seven m) (seven (t-rank x))
    have w := ports (mixND s) e
    refine transport _ _ _ _ tag (insert (m,x)) ?_ ?_
      (congrMatch (d:=fun y => m+tint s (m%p s) (residue s t (m,x)) y)
        (fun _ => Iff.rfl) (by intros;omega) w)
    · rintro (⟨b,j⟩|⟨b,z⟩) ⟨u,r⟩ <;> change b=(m,x) at r <;> subst b <;>
        simp [tag,mix,takeE,insert,tint,marksC,endsC,marks,ends] at * <;> grind
    · rintro (j|z) <;> simp [tag,mix,takeE,insert,marks,ends,home,g]
  · apply vacuous
    rintro (⟨b,j⟩|⟨b,z⟩) ⟨u,r⟩ <;> change b=(m,x) at r <;> subst b <;> exact g u.1

def theta (s : Bool) (n t : Int) (h : good s n) :
    Match (marks s (2*(n+inc s)) t) (marksC s t) :=
  dropRight _ _ _ _ (smallMarks _ _ _) (smallEnds _ _ _) (jointEnds _ _ _) (endMatch s n t h)
#print axioms theta
end OPAC.Port
