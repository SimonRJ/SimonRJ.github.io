import CoordinatesExec
namespace OPAC.Engine
def orientKey (k : Key) (s : Bool) := if k.w=0 ∧ k.paired=false then false else s
def norm (z : Place) := {z with rev:=orientKey z.key z.rev}
def reflectP (z : Place) := {z with rev:=orientKey z.key (!z.rev)}
def position (h : Nat) (l : List Block) (b : Block) (w : Int) (a : Nat) :=
  let t := canonical b w a
  Place.mk t.1 t.2.1 ((offsetOf h t.1 t.2.2.1 b.bent l).1+t.2.2.2)
def mate (b : Block) (a : Nat) :=
  if b.i=0 ∧ b.fixed≤a then (if (a-b.fixed)%2=0 then a+1 else a-1) else a
theorem mateOk (b : Block) (a : Nat) (u : proper b) (g : a<b.count) :
    mate b a < b.count ∧ mate (mirror b) (mate b a)=a := by
  unfold proper at u
  simp only [mate,mirror,Int.neg_eq_zero]
  by_cases t : b.i=0 ∧ b.fixed≤a
  · by_cases q : (a-b.fixed)%2=0
    · simp [t,q,show (a+1-b.fixed)%2=1 by omega,show b.fixed≤a+1 by omega];omega
    · simp [t,q,show (a-1-b.fixed)%2=0 by omega,show b.fixed≤a-1 by omega];omega
  · simp [t,g]

theorem normalPos (h : Nat) (l : List Block) (b : Block) (w : Int) (a : Nat) :
    norm (position h l b w a)=position h l b w a := by
  suffices ∀ z : Place, (z.key.w=0 → z.key.paired=false → z.rev=false) → norm z=z by
    apply this
    simp only [position,canonical,Int.natAbs_eq_zero]
    intro e;subst w
    by_cases t : b.i=0
    · by_cases j : b.fixed≤a ∧ (a-b.fixed)%2=1
      · simp [t,j.1,j.2,show b.fixed≤a-1 by omega]
      · simp [t];grind
    · by_cases g : b.i<0 <;> simp [t,g]
  rintro ⟨k,r,i⟩ u
  simp only [norm,orientKey];split
  · congr 1;symm;rename_i g;exact u g.1 g.2
  · rfl

theorem reflectTwice (x : Place) : reflectP (reflectP x)=norm x := by
  cases x;simp only [reflectP,norm,orientKey];split <;> simp

theorem reflPos (h : Nat) (l : List Block) (b : Block) (w : Int) (a : Nat) :
    position h l (mirror b) (-w) (mate b a)=reflectP (position h l b w a) := by
  by_cases t : b.i=0 ∧ b.fixed≤a
  · have u := t.1
    by_cases p : (a-b.fixed)%2=0
    · have j : (a+1-b.fixed)%2=1 := by omega
      have k : a+1-1=a := by omega
      rcases (show w<0 ∨ w=0 ∨ 0<w by omega) with e|e|e
      · simp [position,mirror,canonical,mate,t,p,j,e,show w≠0 by omega,
          show ¬0<w by omega,reflectP,orientKey]
      · subst w
        simp [position,mirror,canonical,mate,t,p,j,reflectP,orientKey,show b.fixed≤a+1 by omega]
      · simp [position,mirror,canonical,mate,t,p,j,e,show w≠0 by omega,
          show ¬w<0 by omega,reflectP,orientKey,show b.fixed≤a+1 by omega]
    · have j : (a-1-b.fixed)%2=0 := by omega
      have k : a-1+1=a := by omega
      have d : (a-b.fixed)%2=1 := by omega
      rcases (show w<0 ∨ w=0 ∨ 0<w by omega) with e|e|e
      · simp [position,mirror,canonical,mate,t,p,j,e,show w≠0 by omega,
          show ¬0<w by omega,reflectP,orientKey]
      · subst w
        simp [position,mirror,canonical,mate,t,d,j,reflectP,orientKey,show b.fixed≤a-1 by omega]
      · simp [position,mirror,canonical,mate,t,p,j,k,e,show w≠0 by omega,
          show ¬w<0 by omega,reflectP,orientKey,show b.fixed≤a-1 by omega]
  · have s : mate b a=a := by simp [mate,t]
    rw [s]
    rcases (show w<0 ∨ w=0 ∨ 0<w by omega) with e|e|e
    · simp [position,mirror,canonical,t,e,show w≠0 by omega,show ¬0<w by omega,reflectP,orientKey]
    · subst w
      rcases (show b.i<0 ∨ b.i=0 ∨ 0<b.i by omega) with q|q|q
      · simp [position,mirror,canonical,q,show b.i≠0 by omega,show ¬0<b.i by omega,reflectP,orientKey]
      · simp [position,mirror,canonical,q,show ¬b.fixed≤a by omega,reflectP,orientKey]
      · simp [position,mirror,canonical,q,show b.i≠0 by omega,show ¬b.i<0 by omega,reflectP,orientKey]
    · simp [position,mirror,canonical,t,e,show w≠0 by omega,show ¬w<0 by omega,reflectP,orientKey]
end OPAC.Engine
