import CrossLaws
namespace OPAC.Grid
variable {a b : Weight} {u v w : Word} {d : Nat}

/- Words are stored in reverse order. Thus a geometric prefix is a list
   suffix. The witnesses below live in Prop and play no role in send. -/
def paired (a b : Weight) (d : Nat) (u v w : Word) : Prop :=
  w.length=d ∧ a w=1 ∧ u <:+ w ∧ v <:+ send a b d w

private theorem shorter (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (k : a u=1) (r : w.length≤d)
    (g : cross a b u w=1) (j : v <:+ w) : cross a b u v=1 := by
  obtain ⟨t,rfl⟩ := j
  induction t with
  | nil => exact g
  | cons i t ih =>
    rw [List.cons_append,List.length_cons] at r
    rw [List.cons_append] at g
    have s := (sums x y e u (t++v) (by omega) (by omega)).2 (by omega)
    have m := rowCap x y e (u:=u) (v:=t++v) (by omega) (by omega)
    apply ih (by omega)
    cases i <;> omega

theorem leafPrefix (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (r : v.length≤d) :
    cross a b u v=1 ↔ a u=1 ∧ v <:+ send a b d u := by
  constructor
  · intro g
    have m := rowCap x y e (u:=u) (v:=v) (by omega) r
    have n := x.small u l
    have k : a u=1 := by omega
    obtain ⟨L,_,C⟩ := imageLaw x y e l k
    have s := List.drop_suffix (d-v.length) (send a b d u)
    have h := shorter x y e l k (by omega) C s
    have q := unique x y e l k r (by rw [List.length_drop,L];omega) g h
    exact ⟨k,q.symm ▸ s⟩
  · rintro ⟨k,s⟩
    obtain ⟨L,_,C⟩ := imageLaw x y e l k
    exact shorter x y e l k (by omega) C s

private theorem child (s : u <:+ w) (l : u.length<w.length) :
    (false::u) <:+ w ∨ (true::u) <:+ w := by
  induction w with
  | nil => simp at l
  | cons b w ih =>
    have h : u <:+ w := (List.suffix_cons_iff.mp s).resolve_left (fun h=>by simp [h] at l)
    by_cases m : u.length=w.length
    · rw [h.eq_of_length m]
      cases b <;> simp
    · rcases ih h (by simp at l;omega) with t|t
      · exact .inl (t.trans (List.suffix_cons b w))
      · exact .inr (t.trans (List.suffix_cons b w))

private theorem apart (f : (false::u) <:+ w) (g : (true::u) <:+ w) : False := by
  rw [List.suffix_iff_eq_drop,List.length_cons] at f g
  have := f.trans g.symm
  cases this

-- The cross weight equals the number of qualifying source leaves.
-- No count or enumeration procedure for that set is needed.
theorem overlap {u : Word} (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) :
    ∃ T : List Word, T.Nodup ∧ (∀ w, w ∈ T ↔ paired a b d u v w) ∧
      T.length=cross a b u v := by
  by_cases h : u.length=d
  · have s (w : Word) : paired a b d u v w ↔ w=u ∧ cross a b u v=1 := by
      rw [leafPrefix x y e h r]
      constructor
      · rintro ⟨w1,w2,j,k⟩
        have := j.eq_of_length (by omega)
        subst w;exact ⟨rfl,w2,k⟩
      · rintro ⟨rfl,k,V⟩;exact ⟨h,k,by simp,V⟩
    have M := rowCap x y e (u:=u) (v:=v) l r
    have N := x.small u h
    by_cases g : cross a b u v=1
    · exact ⟨[u],by simp,fun w=>by simp [s,g],by simp [g]⟩
    · exact ⟨[],by simp,fun w=>by simp [s,g],by simp;omega⟩
  · have lt : u.length<d := by omega
    obtain ⟨P,p,m,hp⟩ := overlap x y e (u:=false::u) (by simp;omega) r
    obtain ⟨Q,q,n,hq⟩ := overlap x y e (u:=true::u) (by simp;omega) r
    refine ⟨P++Q,List.nodup_append.mpr ⟨p,q,?_⟩,?_,?_⟩
    · rintro w a' _ b' rfl
      exact apart ((m w).mp a').2.2.1 ((n w).mp b').2.2.1
    · intro w
      rw [List.mem_append,m,n]
      constructor
      · rintro (⟨L,A,S,T⟩|⟨L,A,S,T⟩)
        all_goals exact ⟨L,A,(List.suffix_cons _ _).trans S,T⟩
      · rintro ⟨L,A,S,T⟩
        rcases child S (by omega) with t|t
        · exact .inl ⟨L,A,t,T⟩
        · exact .inr ⟨L,A,t,T⟩
    · rw [List.length_append,hp,hq,(sums x y e u v l r).1 lt]
termination_by d-u.length
decreasing_by all_goals simp;omega

theorem overlapCount (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) {T : List Word}
    (g : T.Nodup) (f : ∀ w, w ∈ T ↔ paired a b d u v w) :
    T.length=cross a b u v := by
  obtain ⟨S,s,t,c⟩ := overlap x y e l r
  have m := g.length_le_of_subset (show T ⊆ S from fun z h => (t z).mpr ((f z).mp h))
  have n := s.length_le_of_subset (show S ⊆ T from fun z h => (f z).mpr ((t z).mp h))
  omega

-- The deviation from the proportional product at each nonempty fork
-- is strictly less than one, with a prescribed sign. The statement
-- clears the denominator, so it needs no real-valued arithmetic.
theorem forkError (a b : Weight) (i j : Bool) (u v : Word)
    (positive : 0<cross a b u v) :
    let M := cross a b u v
    let X := cross a b (i::u) v
    let Y := cross a b u (j::v)
    let C := cross a b (i::u) (j::v)
    if i=j then C*M≤X*Y ∧ X*Y<C*M+M else X*Y≤C*M ∧ C*M<X*Y+M := by
  rw [fork]
  dsimp only
  generalize cross a b u v=m at positive ⊢
  generalize cross a b (i::u) v=x
  generalize cross a b u (j::v)=y
  by_cases q : i=j
  · simp only [q,beq_self_eq_true,ite_true,corner]
    exact ⟨Nat.div_mul_le_self (x*y) m,Nat.lt_div_mul_add positive⟩
  · rw [ite_eq_right q,show (i==j)=false by simp [q]]
    have L := Nat.div_mul_le_self (x*y+m-1) m
    have U := Nat.lt_div_mul_add (a:=x*y+m-1) positive
    simp only [corner,Bool.false_eq_true,ite_false];omega

#print axioms leafPrefix
#print axioms overlap
#print axioms overlapCount
#print axioms forkError
end OPAC.Grid
