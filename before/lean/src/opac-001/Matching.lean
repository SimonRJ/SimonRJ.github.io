import Support
namespace OPAC.Lift
variable {A B I : Type} (L : Lift A B I)
structure Good (M : B → Option A) : Prop where
  single : ∀ y z a, M y = some a → M z = some a → y=z
  sound : ∀ b a, M b = some a → L.edge a b

def occupied (M : B → Option A) (a : A) := ∃ b, M b = some a

def put [DecidableEq B] (M : B → Option A) (b : B) (a : A) (z : B) :=
  if z=b then some a else M z

theorem assign [DecidableEq B] {M : B → Option A} {a b} (g : Good L M)
    (fresh : ¬occupied M a) (e : L.edge a b) : Good L (put M b a) := by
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

inductive Walk (E : A → B → Prop) (M : B → Option A) (r : A) : Nat → A → Prop
  | start : Walk E M r 0 r
  | step {n a b z} : Walk E M r n a → E a b → M b = some z → Walk E M r (n+1) z

theorem shorten {M : B → Option A} {r a}
    (h : Reach L.edge M r a) : ∃ n, Walk L.edge M r n a := by
  induction h with
  | start => exact ⟨0,.start⟩
  | follow _ e g ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,.step hk e g⟩

-- Move the vacancy to a reachable vertex. A changed right vertex was
-- previously matched to a vertex reached within the given number of steps.
theorem move [DecidableEq B] {M : B → Option A} {r} (g : Good L M)
    (free : ¬occupied M r) (n : Nat) (z : A) (h : Walk L.edge M r n z) :
    ∃ N, Good L N ∧ ¬occupied N z ∧
      (∀ u, occupied M u ∨ u=r → u≠z → occupied N u) ∧
      (∀ b, N b ≠ M b → ∃ t k, M b = some t ∧ k ≤ n ∧ Walk L.edge M r k t) := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    cases h with
    | start =>
      exact ⟨M,g,free,by rintro u (hu|rfl) ne; exact hu; contradiction,by simp⟩
    | @step k a b z t e hz =>
      obtain ⟨N,gn,fresh,keep,changed⟩ := ih k (by omega) a t
      by_cases eq : N b=M b
      · have nz := eq.trans hz
        refine ⟨put N b a,assign L gn fresh e,?_,?_,?_⟩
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

theorem extend [DecidableEq B] {M : B → Option A} (g : Good L M)
    (i : I) (r : A) (free : ¬occupied M r) :
    ∃ N, Good L N ∧ ∀ u, occupied M u ∨ u=r → occupied N u := by
  obtain ⟨a,b,h,e,empty⟩ := L.escape M g.single r (fun y eq => free ⟨y,eq⟩) i
  obtain ⟨n,w⟩ := shorten L h
  obtain ⟨N,gn,fresh,keep,changed⟩ := move L g free n a w
  have nb : N b=none := by
    by_cases eq : N b=M b
    · exact eq.trans empty
    obtain ⟨t,_,m,_⟩ := changed b eq
    rw [empty] at m; contradiction
  refine ⟨put N b a,assign L gn fresh e,?_⟩
  intro u hu
  by_cases q : u=a
  · exact ⟨b,by simp [put,q]⟩
  obtain ⟨v,hv⟩ := keep u hu q
  have ne : v≠b := by intro d; subst v; rw [nb] at hv; contradiction
  exact ⟨v,by simpa [put,ne] using hv⟩

theorem cover (i : I) (xs : List A) :
    ∃ M, Good L M ∧ ∀ x ∈ xs, occupied M x := by
  classical
  induction xs with
  | nil =>
    exact ⟨fun _ => none,⟨by simp,by simp⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨M,g,c⟩ := ih
    by_cases h : occupied M x
    · exact ⟨M,g,by simpa [h] using c⟩
    obtain ⟨N,gn,k⟩ := extend L g i x h
    refine ⟨N,gn,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|z
    · exact k _ (.inr rfl)
    · exact k _ (.inl (c y z))

def inverse : Lift B A I where
  nodes := L.nodes.map L.f
  full := fun y => List.mem_map.mpr ⟨L.g y,L.full _,L.right _⟩
  f := L.g
  g := L.f
  left := L.right
  right := L.left

theorem perfect (i : I) :
    ∃ f : A → B, (∀ a, L.edge a (f a)) ∧
      (∀ a a', f a = f a' → a = a') ∧ (∀ b, ∃ a, f a = b) := by
  classical
  obtain ⟨M,g,all⟩ := cover L i (L.nodes.map Prod.fst)
  have occ (a : A) := all a (List.mem_map.mpr ⟨(a,i),L.full _,rfl⟩)
  let f := fun a => Classical.choose (occ a)
  have hf (a) : M (f a)=some a := Classical.choose_spec (occ a)
  have inj : ∀ a a', f a=f a' → a=a' := by
    intro a a' e
    exact Option.some.inj ((hf a).symm.trans ((congrArg M e).trans (hf a')))
  refine ⟨f,fun a => g.sound _ _ (hf a),inj,?_⟩
  intro b
  by_cases ex : ∃ a, f a = b
  · exact ex
  obtain ⟨_,_,_,_,bad⟩ := L.inverse.escape (fun a => some (f a))
    (fun a a' _ h k => inj _ _ (Option.some.inj (h.trans k.symm)))
    b (fun a e => ex ⟨a,Option.some.inj e⟩) i
  contradiction

#print axioms move
#print axioms perfect
end OPAC.Lift
