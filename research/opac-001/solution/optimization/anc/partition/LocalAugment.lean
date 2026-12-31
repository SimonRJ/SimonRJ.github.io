import LocalResidual
/-! Certifying a failed residual search. A complete solution would force
    an injection of reachable vertices into a proper subset. -/
namespace OPAC.Local.Residual
open Pick Lift
variable {A B : Type}
set_option maxHeartbeats 1200000
theorem injectionImpossible (s : List A) (P : A → Prop) (r : A) (h : P r)
    (f : ∀ x, P x → x∈s) (R : A → A → Prop)
    (step : ∀ x, P x → ∃ y, P y ∧ y≠r ∧ R x y)
    (inj : ∀ x y z, R x z → R y z → x=y) : False := by
  classical
  let t := unique (s.filter (fun x => decide (P x)))
  have nd : t.Nodup := noRepeat _
  have mem (x : A) : x∈t ↔ P x := by
    simp [t]
    exact fun g => f x g
  let g (x : A) := if u : P x then (step x u).choose else r
  have a (x : A) (u : x∈t) : g x∈t ∧ g x≠r ∧ R x (g x) := by
    have q := (mem x).mp u
    rw [mem]
    unfold g
    rw [dite_eq_left q]
    exact (step x q).choose_spec
  have d : (t.map g).Nodup := List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hx hy ne e => ne (inj _ _ _ ((a _ hx).2.2) (e.symm ▸ (a _ hy).2.2))) nd)
  have u : (r::t.map g).Nodup := List.nodup_cons.mpr ⟨by
    rintro e;obtain ⟨x,m,b⟩ := List.mem_map.mp e;exact (a x m).2.1 b,d⟩
  have lt := u.length_le_of_subset (l₂:=t) (by
    intro y v
    rcases List.mem_cons.mp v with rfl|z
    · exact (mem _).mpr h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp z
    exact (a _ m).1)
  simp at lt;omega

variable {l : Edges A B} {p q : PredE A B} {M N : B → Option A}

def canGrow (l : Edges A B) (p q : PredE A B) (M : B → Option A) (r : A) :=
  ∃ a b, Reach (allowed l p q) M r a ∧ allowed l p q a b ∧ M b=none

theorem reachFree (g : Partial l p q M) (h : Partial l p q N) (v : complete l p N)
    (r : A) (u : left l p r) (w : ¬ occupied M r) : canGrow l p q M r := by
  let P := Reach (allowed l p q) M r
  have live (x : A) (e : P x) : left l p x := by
    cases e with
    | start => exact u
    | follow _ _ z => exact (g.sound _ _ z).2.2.1
  apply Classical.byContradiction
  intro fail
  let R (x y : A) := ∃ b, N b=some x ∧ M b=some y
  apply injectionImpossible (l.map Prod.fst) P r .start _ R
  · intro a t
    obtain ⟨b,y⟩ := v.1 a (live _ t)
    have z := h.sound _ _ y
    cases m : M b with
    | none => exact False.elim (fail ⟨a,b,t,z,m⟩)
    | some x => exact ⟨x,.follow t z m,by rintro rfl;exact w ⟨b,m⟩,b,y,m⟩
  · rintro x y z ⟨b,i,j⟩ ⟨c,a,d⟩
    have e := g.single _ _ _ j d
    subst c
    exact Option.some.inj (i.symm.trans a)
  · intro a t
    obtain ⟨b,y⟩ := (live a t).1
    exact List.mem_map.mpr ⟨(a,b),y,rfl⟩

theorem rightCovered (g : Partial l p q M) (h : Partial l p q N) (v : complete l p N)
    (full : ∀ a, left l p a → occupied M a) : complete l p M := by
  refine ⟨full,?_⟩
  intro b u
  apply Classical.byContradiction
  intro free
  let R (x y : B) := ∃ a, N x=some a ∧ M y=some a
  apply injectionImpossible (l.map Prod.snd) (right l p) b u _ R
  · intro x t
    obtain ⟨a,y⟩ := v.2 x t
    obtain ⟨z,w⟩ := full a (h.sound _ _ y).2.2.1
    exact ⟨z,(g.sound _ _ w).2.2.2,by rintro rfl;exact free ⟨_,w⟩,a,y,w⟩
  · rintro x y z ⟨i,f,j⟩ ⟨a,c,d⟩
    have e := Option.some.inj (j.symm.trans d)
    subst a;exact h.single _ _ _ f c
  · intro x t
    obtain ⟨a,e⟩ := t.1
    exact List.mem_map.mpr ⟨(a,x),e,rfl⟩

theorem assign [DecidableEq B] {M : B → Option A} {a b} (g : Partial l p q M)
    (fresh : ¬occupied M a) (e : (allowed l p q) a b) : Partial l p q (put M b a) := by
  constructor
  · intro u v t h k
    by_cases hu : u=b <;> by_cases hv : v=b
    · exact hu.trans hv.symm
    · simp [put,hu] at h
      simp [put,hv] at k
      exact False.elim (fresh ⟨v,h.symm ▸ k⟩)
    · simp [put,hv] at k
      simp [put,hu] at h
      exact False.elim (fresh ⟨u,k.symm ▸ h⟩)
    · exact g.single u v t (by simpa [put,hu] using h) (by simpa [put,hv] using k)
  · intro z t h
    by_cases hz : z=b
    · simp [put,hz] at h
      exact hz.symm ▸ h ▸ e
    · exact g.sound z t (by simpa [put,hz] using h)

theorem shorten {M : B → Option A} {r a}
    (h : Reach (allowed l p q) M r a) : ∃ n, Walk (allowed l p q) M r n a := by
  induction h with
  | start => exact ⟨0,.start⟩
  | follow _ e g ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,.step hk e g⟩

-- Move the vacancy to a reachable vertex. A changed right vertex was
-- previously matched to a vertex reached within the given number of steps.
theorem move [DecidableEq B] {M : B → Option A} {r} (g : Partial l p q M)
    (free : ¬occupied M r) (n : Nat) (z : A) (h : Walk (allowed l p q) M r n z) :
    ∃ N, Partial l p q N ∧ ¬occupied N z ∧
      (∀ u, occupied M u ∨ u=r → u≠z → occupied N u) ∧
      (∀ b, N b ≠ M b → ∃ t k, M b = some t ∧ k ≤ n ∧ Walk (allowed l p q) M r k t) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases h with
    | start =>
      exact ⟨M,g,free,by rintro u (hu|rfl) ne; exact hu; contradiction,by simp⟩
    | @step k a b z t e hz =>
      obtain ⟨N,gn,fresh,keep,changed⟩ := ih k (by omega) a t
      by_cases eq : N b=M b
      · have nz := eq.trans hz
        refine ⟨put N b a,assign gn fresh e,?_,?_,?_⟩
        · rintro ⟨w,hw⟩
          by_cases q : w=b
          · simp [put,q] at hw
            exact fresh ⟨b,hw.symm ▸ nz⟩
          · have u := gn.single w b z (by simpa [put,q] using hw) nz
            contradiction
        · intro u hu ne
          by_cases q : u=a
          · exact ⟨b,by simp [put,q]⟩
          obtain ⟨w,hw⟩ := keep u hu q
          have wb : w≠b := by
            intro d; subst w
            exact ne (Option.some.inj (hw.symm.trans nz))
          exact ⟨w,by simpa [put,wb] using hw⟩
        · intro w hw
          by_cases q : w=b
          · subst w; exact ⟨z,k+1,hz,by omega,.step t e hz⟩
          obtain ⟨y,j,m,le,u⟩ := changed w (by simpa [put,q] using hw)
          exact ⟨y,j,m,by omega,u⟩
      · obtain ⟨y,j,m,le,u⟩ := changed b eq
        have ey := Option.some.inj (m.symm.trans hz)
        subst y
        obtain ⟨P,gp,fp,kp,cp⟩ := ih j (by omega) z u
        refine ⟨P,gp,fp,kp,?_⟩
        intro w hw
        obtain ⟨y,l,v,hl,t'⟩ := cp w hw
        exact ⟨y,l,v,by omega,t'⟩

theorem grow [DecidableEq B] (g : Partial l p q M) (r : A) (free : ¬occupied M r)
    (e : canGrow l p q M r) :
    ∃ N, Partial l p q N ∧ ∀ a, occupied M a ∨ a=r → occupied N a := by
  obtain ⟨a,b,h,e,empty⟩ := e
  obtain ⟨n,w⟩ := shorten h
  obtain ⟨N,gn,fresh,keep,changed⟩ := move g free n a w
  have nb : N b=none := by
    by_cases eq : N b=M b
    · exact eq.trans empty
    obtain ⟨t,_,m,_⟩ := changed b eq
    rw [empty] at m; contradiction
  refine ⟨put N b a,assign gn fresh e,?_⟩
  intro u hu
  by_cases q : u=a
  · exact ⟨b,by simp [put,q]⟩
  obtain ⟨v,hv⟩ := keep u hu q
  have ne : v≠b := by intro d; subst v; rw [nb] at hv; contradiction
  exact ⟨v,by simpa [put,ne] using hv⟩

#print axioms grow
#print axioms reachFree
#print axioms rightCovered
end OPAC.Local.Residual
