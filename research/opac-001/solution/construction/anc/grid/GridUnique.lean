import GridMass
namespace OPAC.Grid

/- The characterization compares arbitrary integer arrays on pairs of
   geometric prefixes. It only constrains entries up to depth d.
   At a positive fork the child count differs from X*Y/M by strictly
   less than one, with the direction specified by the two steps. -/
structure Rounded (d : Nat) (a b : Weight) (Q : Word → Word → Nat) : Prop where
  rows : ∀ u : Word, u.length≤d → Q u []=a u
  cols : ∀ v : Word, v.length≤d → Q [] v=b v
  rule : ∀ (u v : Word) (i j : Bool), u.length<d → v.length<d →
    let M := Q u v
    let X := Q (i::u) v
    let Y := Q u (j::v)
    let C := Q (i::u) (j::v)
    if M=0 then C=0 else
      if i=j then C*M≤X*Y ∧ X*Y<C*M+M else X*Y≤C*M ∧ C*M<X*Y+M

-- The entries count exactly the source leaves with the given pair of
-- prefixes. Witnesses for these finite cardinalities are proof data.
def realizes (d : Nat) (a : Weight) (F : Word → Word) (Q : Word → Word → Nat) : Prop :=
  (∀ w : Word, w.length=d → a w=1 → (F w).length=d) ∧
  ∀ u v : Word, u.length≤d → v.length≤d →
    ∃ S : List Word, S.Nodup ∧
      (∀ w : Word, w ∈ S ↔ w.length=d ∧ a w=1 ∧ u <:+ w ∧ v <:+ F w) ∧
      S.length=Q u v

variable {a b : Weight} {Q : Word → Word → Nat} {F : Word → Word}
    {d : Nat} {u v : Word}

theorem crossRounded (d : Nat) (e : a []=b []) : Rounded d a b (cross a b) := by
  refine ⟨fun _ _=>baseEdge _ _ _,fun v _=>leftEdge e v,?_⟩
  intro u v i j _ _
  dsimp only
  split
  · rename_i z;rw [fork,z,zero]
  · exact forkError _ _ _ _ _ _ (by omega)

private theorem determined {m x y c : Nat} {i j : Bool}
    (w : if m=0 then c=0 else
      if i=j then c*m≤x*y ∧ x*y<c*m+m else x*y≤c*m ∧ c*m<x*y+m) :
    c=corner (i==j) m x y := by
  by_cases z : m=0
  · rw [ite_eq_left z] at w
    rw [z,zero,w]
  rw [ite_eq_right z] at w
  unfold corner
  by_cases r : i=j
  · rw [ite_eq_left r] at w
    rw [ite_eq_left (by simp [r])]
    exact (Nat.div_eq_of_lt_le w.1 (by rw [Nat.add_mul,Nat.one_mul];omega)).symm
  · rw [ite_eq_right r] at w
    rw [ite_eq_right (by simp [r])]
    symm
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,Nat.one_mul];omega)

theorem uniqueMass (q : Rounded d a b Q) (u v : Word) (l : u.length≤d) (r : v.length≤d) :
    Q u v=cross a b u v := by
  match u,v with
  | [],v =>
    have e := (q.rows [] (by simp)).symm.trans (q.cols [] (by simp))
    rw [q.cols v r,leftEdge e]
  | i::u,[] => rw [q.rows _ l,baseEdge]
  | i::u,j::v =>
    have L : u.length<d := by simp at l;omega
    have R : v.length<d := by simp at r;omega
    rw [determined (q.rule u v i j L R),fork,
      uniqueMass q u v (by omega) (by omega),
      uniqueMass q (i::u) v l (by omega),uniqueMass q u (j::v) (by omega) r]
termination_by u.length+v.length
decreasing_by all_goals simp <;> omega

theorem uniqueImage (x : Tree d a) (y : Tree d b)
    (q : Rounded d a b Q) (f : realizes d a F Q)
    (l : u.length=d) (h : a u=1) : F u=send a b d u := by
  have e := (q.rows [] (by simp)).symm.trans (q.cols [] (by simp))
  obtain ⟨L,_,M⟩ := imageLaw x y e l h
  have K : (send a b d u).length≤d := by omega
  obtain ⟨S,_,spec,N⟩ := f.2 u (send a b d u) (by omega) K
  rw [uniqueMass q u (send a b d u) (by omega) K,M] at N
  cases S with
  | nil => contradiction
  | cons w S =>
    obtain ⟨E,_,U,V⟩ := (spec w).mp List.mem_cons_self
    have P := U.eq_of_length (l.trans E.symm)
    subst w
    exact (V.eq_of_length (L.trans (f.1 u l h).symm)).symm

-- No bijectivity or target membership is assumed of the candidate F.
theorem characterization (x : Tree d a) (y : Tree d b) (e : a []=b []) (F : Word → Word) :
    (∃ Q, Rounded d a b Q ∧ realizes d a F Q) ↔
      ∀ u : Word, u.length=d → a u=1 → F u=send a b d u := by
  constructor
  · rintro ⟨Q,q,f⟩ u l h
    exact uniqueImage x y q f l h
  · intro c
    refine ⟨_,crossRounded d e,?_,?_⟩
    · intro w l z
      rw [c w l z];exact (imageLaw x y e l z).1
    · intro u v l r
      obtain ⟨S,s,t,n⟩ := overlap x y e l r
      refine ⟨S,s,fun w=>?_,n⟩
      rw [t,paired]
      constructor
      · rintro ⟨L,A,U,V⟩
        exact ⟨L,A,U,by rwa [c w L A]⟩
      · rintro ⟨L,A,U,V⟩
        exact ⟨L,A,U,by rwa [← c w L A]⟩

#print axioms crossRounded
#print axioms uniqueMass
#print axioms uniqueImage
#print axioms characterization
end OPAC.Grid
