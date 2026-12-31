import CoreInvariant
namespace OPAC.Core.Rim
open List

/-- Consecutive nonempty rows of a skew strip starting at the
top. Neighbouring changed rows overlap in precisely one column.
Thus the skew diagram is connected and contains no 2-by-2 square.
Both diagrams allow trailing zeros. -/
inductive Top : Nat → Shape → Shape → Prop
| single {a b : Nat} {l : Shape} (p : b<a) : Top (a-b) (a::l) (b::l)
| next {a b n : Nat} {l r : Shape} (p : b<a)
    (h : Top n ((b+1)::l) r) : Top (a-b+n) (a::(b+1)::l) (b::r)

inductive Strip : Nat → Shape → Shape → Prop
| start {n : Nat} {x y : Shape} (h : Top n x y) : Strip n x y
| skip {n a : Nat} {x y : Shape} (h : Strip n x y) : Strip n (a::x) (a::y)

def pad (h : Nat) (x : Shape) := x++zeros (h-x.length)
def Removal (n : Nat) (x y : Shape) := ∃ h : Nat, x.length≤h ∧ y.length≤h ∧
  Strip n (pad h x) (pad h y)

theorem firstPositive {a n : Nat} {l y : Shape} (h : Top n (a::l) y) : 0<a := by
  cases h <;> omega

theorem top_bead {a n : Nat} {l y : Shape} (h : Top n (a::l) y) :
    0<n ∧ y.length=l.length+1 ∧ ∃ b, a+l.length=b+n ∧ (beads y).Perm (b::beads l) := by
  generalize e : a::l=x at h
  induction h generalizing a l with
  | @single i j t p =>
    cases e
    exact ⟨by omega,rfl,j+t.length,by omega,by rw [beads]⟩
  | @next i j k t r p h ih =>
    cases e
    obtain ⟨u,v,b,e,q⟩ := ih rfl
    refine ⟨by omega,by simp [v],b,by simp;omega,?_⟩
    rw [beads,v,beads,show j+(t.length+1)=j+1+t.length by omega]
    exact (List.Perm.cons _ q).trans (.swap ..)

theorem slide {x y : Shape} {n : Nat} (h : Strip n x y) :
    0<n ∧ x.length=y.length ∧ ∃ b l, (beads x).Perm ((b+n)::l) ∧ (beads y).Perm (b::l) := by
  induction h with
  | @start x y h =>
    cases x with
    | nil => cases h
    | cons a l =>
      obtain ⟨p,e,b,w,q⟩ := top_bead h
      exact ⟨p,e.symm,b,beads l,by rw [beads,w],q⟩
  | @skip a x y h ih =>
    obtain ⟨p,e,b,l,q,g⟩ := ih
    refine ⟨p,by simp [e],b,(a+y.length)::l,?_,?_⟩
    · rw [beads,e];exact (List.Perm.cons _ q).trans (.swap ..)
    · rw [beads];exact (List.Perm.cons _ g).trans (.swap ..)

theorem lower_head {x : Shape} {a b : Nat} (d : Desc (beads (a::x)))
    (h : b<a+x.length) (u : b∉beads x) :
    ∃ y, Top (a+x.length-b) (a::x) y ∧ Desc (beads y) ∧ (beads y).Perm (b::beads x) := by
  induction x generalizing a with
  | nil => exact ⟨[b],Top.single (by simp at h;omega),by simp [Desc,beads],by simp [beads]⟩
  | cons c x ih =>
    rw [beads] at d
    obtain ⟨p,q⟩ := List.pairwise_cons.mp d
    have ht := p (c+x.length) (by simp [beads])
    simp only [beads,List.mem_cons,not_or] at u
    by_cases e : c+x.length<b
    · have k : (c::x).length≤b := by simp;omega
      refine ⟨(b-(c::x).length)::c::x,?_,?_,?_⟩
      · rw [show a+(c::x).length-b=a-(b-(c::x).length) by omega]
        exact Top.single (by omega)
      · rw [beads,Nat.sub_add_cancel k]
        apply List.pairwise_cons.mpr
        refine ⟨?_,q⟩
        intro t m
        rw [beads,List.mem_cons] at m
        rcases m with rfl|m
        · exact e
        · rw [beads] at q
          exact Nat.lt_trans ((List.pairwise_cons.mp q).1 _ m) e
      · rw [beads,Nat.sub_add_cancel k]
    · obtain ⟨r,f,v,g⟩ := ih q (by omega) u.2
      have j := firstPositive f
      obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
      have l := (top_bead f).2.1
      have z : c<a := by simp at ht;omega
      refine ⟨c::r,?_,?_,?_⟩
      · rw [show a+((c+1)::x).length-b=a-c+(c+1+x.length-b) by simp;omega]
        exact Top.next z f
      · rw [beads,l]
        refine List.pairwise_cons.mpr ⟨?_,v⟩
        intro t m
        rcases List.mem_cons.mp (g.mem_iff.mp m) with rfl|m
        · omega
        · rw [beads] at q
          have := (List.pairwise_cons.mp q).1 _ m
          omega
      · rw [beads,l,beads,show c+(x.length+1)=c+1+x.length by omega]
        exact (List.Perm.cons _ g).trans (.swap ..)

#print axioms slide
#print axioms lower_head
end OPAC.Core.Rim
