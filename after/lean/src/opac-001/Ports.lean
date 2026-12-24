import Third
namespace OPAC
variable {X Y : Type}
def vacuous {P : X → Prop} {c : X → Int} (h : ∀ x, ¬P x) : Match P c :=
  ⟨id,fun x g => (h x g).elim⟩

def merge {P Q : X → Prop} [DecidablePred P] {c : X → Int} (a : Match P c) (b : Match Q c)
    (h : ∀ x, P x → ¬Q x) : Match (fun x => P x ∨ Q x) c := by
  obtain ⟨f,u⟩ := a
  obtain ⟨g,v⟩ := b
  refine ⟨fun x => if P x then f x else g x,?_⟩
  rintro x (s|s)
  · obtain ⟨l,r,w⟩ := u x s
    simp only [ite_eq_left s,ite_eq_left l]
    exact ⟨.inl l,r,w⟩
  · obtain ⟨l,r,w⟩ := v x s
    simp only [ite_eq_right (show ¬P x from fun p => h _ p s),ite_eq_right (show ¬P (g x) from fun p => h _ p l)]
    exact ⟨.inr l,r,w⟩

def zipPorts [DecidableEq X] (c : X → Int) (l r : List X) (a : l.Nodup) (b : r.Nodup)
    (e : l.length=r.length) (g : ∀ x ∈ l, ∀ y ∈ r, c x%2≠c y%2) :
    Match (fun x => x∈l ∨ x∈r) c := by
  cases l with
  | nil => cases r <;> simp at e;exact vacuous (by simp)
  | cons x l =>
    cases r with
    | nil => simp at e
    | cons y r =>
      simp only [List.nodup_cons,List.length_cons,Nat.succ.injEq] at a b e
      have ne := g x (by simp) y (by simp)
      have d : x≠y := by intro t;subst y;contradiction
      have t : Match (fun z => z=x ∨ z=y) c := by
        refine ⟨fun z => if z=x then y else x,?_⟩
        rintro z (rfl|rfl) <;> simp [d,Ne.symm d,ne,Ne.symm ne]
      have u := zipPorts c l r a.2 b.2 e (fun j v k w => g j (by simp [v]) k (by simp [w]))
      refine congrMatch (by intro z;simp;grind) (fun _ _ _ _ h => h) (merge t u ?_)
      rintro z (rfl|rfl) (m|m)
      · exact a.1 m
      · exact g z (by simp) z (by simp [m]) rfl
      · exact g z (by simp [m]) z (by simp) rfl
      · exact b.1 m

termination_by structural l

def Balanced (l : List X) (ok : X → Bool) (c : X → Int) :=
  (l.filter (fun x => ok x && c x%2 == 0)).length =
  (l.filter (fun x => ok x && c x%2 == 1)).length

def ports [DecidableEq X] {l : List X} {ok : X → Bool} {c : X → Int} (nd : l.Nodup)
    (v : Balanced l ok c) : Match (fun x => x∈l ∧ ok x=true) c := by
  have z := zipPorts c _ _ (List.Pairwise.filter _ nd) (List.Pairwise.filter _ nd) v
    (by simp;intros;omega)
  exact congrMatch (by intro x;simp;grind) (fun _ _ _ _ h => h) z

theorem Small.sub {P Q : X → Prop} (s : Small P) (h : ∀ x,Q x → P x) : Small Q := by
  obtain ⟨l,t⟩ := s
  exact ⟨l,fun x v => t x (h x v)⟩

theorem Small.prod {P : X → Prop} {Q : Y → Prop} (a : Small P) (b : Small Q) :
    Small (fun x : X × Y => P x.1 ∧ Q x.2) := by
  obtain ⟨l,t⟩ := a
  obtain ⟨r,u⟩ := b
  exact ⟨l.flatMap (fun x => r.map (Prod.mk x)), fun (x,y) h =>
    List.mem_flatMap.mpr ⟨x,t x h.1,List.mem_map.mpr ⟨y,u y h.2,rfl⟩⟩⟩

theorem Small.sum {P : X → Prop} {Q : Y → Prop} (a : Small P) (b : Small Q) :
    Small (Sum.elim P Q) := by
  obtain ⟨l,t⟩ := a
  obtain ⟨r,u⟩ := b
  refine ⟨l.map Sum.inl ++ r.map Sum.inr,?_⟩
  rintro (x|y) h
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,t _ h,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,u _ h,rfl⟩))

instance {U V : Type} (P : U → Prop) (Q : V → Prop) [DecidablePred P] [DecidablePred Q] : DecidablePred (Sum.elim P Q) := by rintro (x|y);exact ‹DecidablePred P› x;exact ‹DecidablePred Q› y
def dropRight [Inhabited X] [DecidableEq (X ⊕ Y)] (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q] (a : X → Int) (b : Y → Int)
    (s : Small P) (t : Small Q) (all : Match (Sum.elim P Q) (Sum.elim a b)) (rest : Match Q b) :
    Match P a := by
  obtain ⟨f,h⟩ := rest
  have g := removeMatched (Sum.elim P Q) (Sum.elim P (fun _ => False)) (Sum.elim a b)
    (by rintro (x|x) <;> simp) (s.sum t) all
    ⟨Sum.map id f,by rintro (x|x) <;> simp;exact h x⟩
  exact transport _ _ _ _ Sum.inl (Sum.elim id (fun _ => default))
    (by intro x v;simp [v]) (by rintro (x|x) <;> simp) g
end OPAC
