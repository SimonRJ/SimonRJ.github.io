import DissectChart
import VariationUnused

/-!
The three offsets in [-3,3] determine a row. The row's certified
ticket is translated back by a signed diagonal shift, a common
energy shift for all characters at the same BG-rank.
-/
namespace OPAC.Core.Charges.Comp.LP
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def carry (p e : Bool) (k : Int) (y : Ticket) : Ticket :=
  (y.1,slide (tp p e y.1) (ta e y.1) k y.2.1, y.2.2)

theorem carry_inj (p e : Bool) (k : Int) {x y : Ticket} (q : carry p e k x=carry p e k y) : x=y := by
  rcases x with ⟨i,x,s⟩;rcases y with ⟨j,y,t⟩
  simp only [carry,Prod.mk.injEq] at q
  obtain ⟨rfl,h,rfl⟩ := q
  rw [slide_inj _ _ _ h]

theorem carry_free (p e : Bool) (k : Int) (y : Ticket) (h : free e y) : free e (carry p e k y) := by
  have d : Odd.D (carry p e k y).2.1=Odd.D y.2.1 := by simp only [Odd.D,carry,slide];omega
  unfold free;rw [d];exact h

def small (p e : Bool) (z : Obj) : Ticket :=
  carry p e (layer p z) (pick (book p e) (coord p z))

theorem small_bg (p e : Bool) (c : e=true → p=false) (z : Obj) (d : deficit z) (n : near p z) :
    let y := small p e z
    bg (tp p e y.1) (ta e y.1) y.2.1=bg (!p) true z.1 := by
  obtain ⟨h,r⟩ := chart p z d n
  obtain ⟨_,b,_,_⟩ := tests p e c _ h
  dsimp only [small,carry]
  rw [slide_bg,b]
  exact (congrArg (bg (!p) true) r |>.trans (slide_bg ..)).symm

theorem small_spec (p e : Bool) (c : e=true → p=false) (z : Obj) (d : deficit z) (n : near p z) :
    unused p e (bg (!p) true z.1) (wt z+1) (small p e z) ∧ ¬farMark (small p e z) := by
  obtain ⟨h,r⟩ := chart p z d n
  obtain ⟨f,b,w,_⟩ := tests p e c _ h
  apply free_sound _ _ _ _ _ (carry_free p e _ _ f) (small_bg p e c z d n)
  have u := (congrArg Five.energy r).trans (slide_en ..)
  dsimp only [small,carry,wt]
  rw [d.2,List.sum_nil,slide_en,b,u]
  unfold wt tt at w
  unfold tt
  split <;> try split
  all_goals split at w <;> try split at w
  all_goals omega

theorem small_inj (p e : Bool) (a : e=true → p=false) (x y : Obj) (d : deficit x) (b : near p x)
    (u : deficit y) (c : near p y) (q : small p e x=small p e y) : x=y := by
  have hx := small_bg p e a x d b
  dsimp only at hx
  rw [q,small_bg p e a y u c] at hx
  have l : layer p x=layer p y := by rw [layer,layer,hx]
  obtain ⟨g,r⟩ := chart p x d b
  obtain ⟨h,s⟩ := chart p y u c
  have i := (tests p e a _ g).2.2.2
  have j := (tests p e a _ h).2.2.2
  rw [small,small,l] at q
  rw [carry_inj _ _ _ q,j] at i
  rw [l,←i] at r
  exact Prod.ext (r.trans s.symm) (d.2.trans u.2.symm)

#print axioms small_spec
#print axioms small_inj
end OPAC.Core.Charges.Comp.LP
