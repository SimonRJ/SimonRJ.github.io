import Ports
/-! Parity of alternating paths and the ordered decoration convention. -/
namespace OPAC.Local
variable {X : Type}

inductive Counted (s : Splice X) : X → X → Nat → Prop
  | last (x : X) (e : s.b (s.a x)=s.a x) : Counted s x (s.a x) 1
  | step (x y : X) (n : Nat) (e : s.b (s.a x)≠s.a x)
      (w : Counted s (s.b (s.a x)) y n) : Counted s x y (n+2)

theorem oddPath (s : Splice X) {x y : X} (w : s.Path x y) :
    x≠y ∧ ∃ n, Counted s x y (2*n+1) := by
  constructor
  · rintro rfl
    have h := s.opposite w
    cases h' : s.sign x <;> simp [h'] at h
  induction w with
  | last _ e => exact ⟨0,.last _ e⟩
  | step _ _ e _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,by rw [show 2*(n+1)+1=2*n+1+2 by omega]; exact .step _ _ _ e h⟩

variable [DecidableEq X]
theorem zipOrder (c : X → Int) (l r : List X) (a : l.Nodup) (b : r.Nodup)
    (e : l.length=r.length) (g : ∀ x ∈ l, ∀ y ∈ r, c x%2≠c y%2)
    (x y : X) (h : (x,y)∈l.zip r) :
    (zipPorts c l r a b e g).run x=y := by
  induction l generalizing r with
  | nil => simp at h
  | cons u l ih =>
    cases r with
    | nil => simp at h
    | cons v r =>
      simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
      rw [zipPorts]
      rcases h with ⟨rfl,rfl⟩|h
      · simp [congrMatch,merge]
      · have left : x∈l := (List.of_mem_zip h).1
        have s : x≠u := by rintro rfl;exact (List.nodup_cons.mp a).1 left
        have t : x≠v := by rintro rfl;exact g x (by simp [left]) x (by simp) rfl
        simp only [congrMatch,merge,s,t,or_self,ite_false]
        exact ih _ _ _ _ _ h

def column (l : List X) (ok : X → Bool) (c : X → Int) (i : Int) :=
  l.filter (fun x => ok x && c x%2 == i)

theorem portOrder (l : List X) (ok : X → Bool) (c : X → Int)
    (a : l.Nodup) (b : Balanced l ok c) (x y : X)
    (h : (x,y)∈(column l ok c 0).zip (column l ok c 1)) :
    (ports a b).run x=y ∧ (ports a b).run y=x := by
  have e : (ports a b).run x=y := by
    unfold ports congrMatch
    exact zipOrder _ _ _ _ _ _ _ _ _ h
  have t : x∈l ∧ ok x=true := by
    have m := (List.of_mem_zip h).1
    simp [column] at m
    exact ⟨m.1,m.2.1⟩
  exact ⟨e,by rw [←e]; exact ((ports a b).spec _ t).2.1⟩


omit [DecidableEq X] in
theorem swapped (l : List X) (ok : X → Bool) (c : X → Int) :
    column l ok (fun x => c x+1) 0=column l ok c 1 ∧
    column l ok (fun x => c x+1) 1=column l ok c 0 := by
  have f (i : Int) (h : i=0 ∨ i=1) :
      column l ok (fun x => c x+1) i=column l ok c (1-i) := by
    unfold column
    apply congrArg (fun p => l.filter p)
    funext x;apply Bool.eq_iff_iff.mpr
    simp;omega
  exact ⟨f 0 (.inl rfl),f 1 (.inr rfl)⟩

omit [DecidableEq X] in
theorem oppositeBalance (l : List X) (ok : X → Bool) (c : X → Int)
    (b : Balanced l ok c) : Balanced l ok (fun x => c x+1) := by
  change (column _ _ _ 0).length=(column _ _ _ 1).length
  rw [(swapped l ok c).1,(swapped l ok c).2]
  exact b.symm

omit [DecidableEq X] in
theorem pairAt (l r : List X) (i : Nat) (u : i<l.length) (v : i<r.length) :
    (l[i],r[i])∈l.zip r := by
  exact List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip];omega,List.getElem_zip⟩

theorem samePairing (l : List X) (ok : X → Bool) (c : X → Int)
    (a : l.Nodup) (b : Balanced l ok c) (x : X) (e : x∈l) (v : ok x=true) :
    (ports a b).run x=(ports a (oppositeBalance _ _ _ b)).run x := by
  let L := column l ok c 0
  let R := column l ok c 1
  have w : L.length=R.length := b
  have q (i : Nat) (u : i<L.length) (t : i<R.length) :
      (R[i],L[i])∈(column l ok (fun y => c y+1) 0).zip
        (column l ok (fun y => c y+1) 1) := by
    rw [(swapped l ok c).1,(swapped l ok c).2]
    exact pairAt R L i t u
  have m : x∈L ∨ x∈R := by simp [L,R,column,e,v];omega
  rcases m with d|d
  · obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp d
    have t : i<R.length := by omega
    exact (portOrder _ _ _ a b _ _ (pairAt L R i u t)).1.trans
      (portOrder _ _ _ a (oppositeBalance _ _ _ b) _ _ (q i u t)).2.symm
  · obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp d
    have u : i<L.length := by omega
    exact (portOrder _ _ _ a b _ _ (pairAt L R i u t)).2.trans
      (portOrder _ _ _ a (oppositeBalance _ _ _ b) _ _ (q i u t)).1.symm

#print axioms samePairing
#print axioms oddPath
#print axioms portOrder
end OPAC.Local
