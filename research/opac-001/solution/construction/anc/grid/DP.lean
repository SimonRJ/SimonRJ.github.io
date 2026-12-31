import GridState
namespace OPAC.Grid
namespace DP

/-! Tabulation by remaining area, width, residue, first-row flag.
    For positive area and width, every viable step decreases their sum. At zero area or zero width the count is
    independent of fuel. Thus one table suffices for every legal suffix,
    including those padded beyond the original word length. -/

abbrev Row := Array (Array (Nat × Nat))
abbrev Table := Array Row

def rowGet (row : Row) (s : State) : Nat :=
  let cell := ((row[s.b]?.getD #[])[s.r]?).getD (0,0)
  if s.first then cell.2 else cell.1

def get (t : Table) (s : State) := rowGet (t[s.n]?.getD #[]) s

private def cell (p : Nat) (lower : Table) (row : Row) (s : State) :=
  if s.n=0 ∨ s.b=0 then (if accept s then 1 else 0) else
    rowGet row (advance p s false) + if s.b≤s.n then get lower (advance p s true) else 0

private def column (p n b : Nat) (lower : Table) (row : Row) :=
  Array.ofFn fun r : Fin p =>
    (cell p lower row ⟨n,b,r.val,false⟩,cell p lower row ⟨n,b,r.val,true⟩)

private def columns (p n : Nat) (lower : Table) (count : Nat) : Row :=
  count.fold (fun b _ row => row.push (column p n b lower row)) #[]

private def rows (p N count : Nat) : Table :=
  count.fold (fun n _ t => t.push (columns p n t (N+1))) #[]

def table (p n : Nat) := rows p n (n+2)

def enough (f : Nat) (s : State) := s.n=0 ∨ s.b=0 ∨ s.n+s.b≤f
private def correct (p : Nat) (v : State → Nat) (s : State) :=
  ∀ f, enough f s → v s=mass p f s

variable {p n N : Nat} {s : State}

private theorem residue (h : 0<p) (a : Int) : (a%p).toNat<p :=
  (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))

private theorem zeroWidth (p : Nat) (sn : 0<s.n) (sb : s.b=0) (f : Nat) :
    mass p f s=0 := by
  induction f generalizing s with
  | zero => simp [mass,accept,show s.n≠0 by omega]
  | succ f ih =>
    have z := ih (s:=dead) (by decide) rfl
    simp [mass,advance,sb,show s.n≠0 by omega,z]

private theorem terminal (p : Nat) (e : s.n=0 ∨ s.b=0) (f : Nat) :
    mass p f s=(if accept s then 1 else 0) := by
  by_cases a : s.n=0
  · induction f with
    | zero => rfl
    | succ f ih =>
      have z := zeroWidth p (s:=dead) (by decide) rfl f
      have q : ¬(0<s.b ∧ s.b≤s.n) := by omega
      rw [mass,show advance p s false=s by simp [advance,a],ih,
        show advance p s true=dead by simp [advance,q],z,Nat.add_zero]
  · rw [zeroWidth p (by omega) (e.resolve_left a)]
    simp [accept,a]

private theorem cellCorrect (h : 0<p) (lower : Table) (row : Row)
    (prior : ∀ y : State, y.n<n → y.b≤N → y.r<p → correct p (get lower) y)
    (before : ∀ y : State, y.n=n → y.b<s.b → y.r<p → correct p (rowGet row) y)
    (sn : s.n=n) (sb : s.b≤N) (sr : s.r<p) : correct p (cell p lower row) s := by
  intro f a
  unfold cell
  split
  · rename_i e
    exact (terminal p e f).symm
  rename_i t
  unfold enough at a
  cases f with
  | zero => omega
  | succ f =>
    rw [mass]
    have e : advance p s false=⟨s.n,s.b-1,s.r,s.first⟩ := by
      simp [advance,show s.n≠0 by omega,show s.b≠0 by omega]
    rw [before _ (by rw [e];exact sn) (by rw [e];dsimp;omega)
      (by rw [e];exact sr) f (by rw [e];unfold enough;dsimp;omega)]
    split
    · rename_i m
      have j : advance p s true=
          ⟨s.n-s.b,s.b,(((s.r:Int)+1-(if s.first then (s.b:Int) else 0))%p).toNat,false⟩ := by
        simp [advance,show 0<s.b by omega,m]
      rw [prior _ (by rw [j];dsimp;omega) (by rw [j];exact sb)
        (by rw [j];exact residue h _) f (by rw [j];unfold enough;dsimp;omega)]
    · rename_i m
      rw [show advance p s true=dead by simp [advance,m],
        zeroWidth p (s:=dead) (by decide) rfl]

private theorem columnsCorrect (h : 0<p) (lower : Table)
    (prior : ∀ y : State, y.n<n → y.b≤N → y.r<p → correct p (get lower) y)
    (m : Nat) (l : m≤N+1) :
    (columns p n lower m).size=m ∧
    ∀ s : State, s.n=n → s.b<m → s.r<p → correct p (rowGet (columns p n lower m)) s := by
  induction m with
  | zero => exact ⟨rfl,fun _ _ a => False.elim (by omega)⟩
  | succ m ih =>
    let row := columns p n lower m
    have w : columns p n lower (m+1)=row.push (column p n m lower row) := by
      unfold columns;rw [Nat.fold_succ];rfl
    obtain ⟨L,U⟩ := ih (by omega)
    change row.size=m at L
    rw [w,Array.size_push,L]
    refine ⟨rfl,?_⟩
    intro s sn sb sr
    by_cases e : s.b=m
    · have c := cellCorrect (s:=s) h lower row prior (by rw [e];exact U) sn (by omega) sr
      intro f a
      rw [← c f a]
      unfold rowGet
      rw [Array.getElem?_push,ite_eq_left (e.trans L.symm)]
      cases s with
      | mk y b r flag =>
        dsimp only at sn e sr
        subst y b
        cases flag <;> simp [column,sr]
    · intro f a
      rw [← U _ sn (by omega) sr f a]
      unfold rowGet
      rw [Array.getElem?_push,ite_eq_right (show s.b≠row.size by omega)]

private theorem rowsCorrect (h : 0<p) (N m : Nat) :
    (rows p N m).size=m ∧
    ∀ s : State, s.n<m → s.b≤N → s.r<p → correct p (get (rows p N m)) s := by
  induction m with
  | zero => exact ⟨rfl,fun _ a => False.elim (by omega)⟩
  | succ m ih =>
    let lower := rows p N m
    have w : rows p N (m+1)=lower.push (columns p m lower (N+1)) := by
      unfold rows;rw [Nat.fold_succ];rfl
    obtain ⟨L,U⟩ := ih
    change lower.size=m at L
    rw [w,Array.size_push,L]
    refine ⟨rfl,?_⟩
    intro s sn sb sr f a
    unfold get
    rw [Array.getElem?_push,L]
    split
    · rename_i e
      exact (columnsCorrect h lower U (N+1) (Nat.le_refl _)).2 _ e (by omega) sr f a
    · exact U _ (by omega) sb sr f a

theorem tableCorrect (h : 0<p) (sn : s.n≤n+1) (sb : s.b≤n) (sr : s.r<p)
    {f : Nat} (a : enough f s) : get (table p n) s=mass p f s :=
  (rowsCorrect h n (n+2)).2 s (by omega) sb sr f a

private def reached (p n k : Nat) (s : State) :=
  s.n≤n+1 ∧ s.b≤n ∧ s.r<p ∧ enough (2*n+1-k) s

private theorem step {k : Nat} (h : 0<p) (v : reached p n k s) (b : Bool) :
    reached p n (k+1) (advance p s b) := by
  unfold reached enough at v ⊢
  cases b with
  | false =>
    simp only [advance,Bool.false_eq_true,ite_false]
    split
    · omega
    split
    · simp [dead,h]
    dsimp only;omega
  | true =>
    simp only [advance,ite_true]
    split
    · dsimp only
      exact ⟨by omega,by omega,residue h _,by omega⟩
    · simp [dead,h]

theorem capEq (h : 0<p) (n : Nat) (r : Int) (w : List Bool) :
    get (table p n) (walk p (root p n r) w)=cap p n r w := by
  have b : reached p n w.length (walk p (root p n r) w) := by
    induction w with
    | nil =>
      dsimp only [reached,enough,walk,root,List.length_nil]
      exact ⟨by omega,by omega,residue h _,by omega⟩
    | cons a w ih => exact step h ih a
  exact tableCorrect h b.1 b.2.1 b.2.2.1 b.2.2.2

#print axioms tableCorrect
#print axioms capEq
-- Supply the same table to the source and target residues.
@[noinline] def query (p n : Nat) (d : Table) (r : Int) (w : List Bool) :=
  get d (walk p (root p n r) w)
theorem queryEq {p n : Nat} (hp : p=5 ∨ p=7) : query p n (table p n) = cap p n :=
  funext fun r => funext (capEq (by omega) n r)
#print axioms queryEq
end DP

-- Expand before eta-expansion so a partial application captures the table.
@[macro_inline] def tableCap (p n : Nat) (r : Int) : List Bool → Nat :=
  DP.query p n (DP.table p n) r
theorem tableEq {p n : Nat} (hp : p=5 ∨ p=7) (r : Int) : tableCap p n r=cap p n r :=
  funext (DP.capEq (by omega) n r)
#print axioms tableEq
end OPAC.Grid
