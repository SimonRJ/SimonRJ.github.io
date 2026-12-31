import Std
namespace OPAC
abbrev Shape := List Nat
def Valid : Nat → Shape → Prop
| _, [] => True
| b, x::xs => 0 < x ∧ x ≤ b ∧ Valid x xs

def enumP : Nat → Nat → Nat → List Shape
| 0,_,_ => []
| _+1,0,_ => [[]]
| _+1,_+1,0 => []
| f+1,n+1,b+1 =>
  (if b ≤ n then (enumP f (n-b) (b+1)).map ((b+1)::·) else []) ++ enumP f (n+1) b

theorem spec (f n b : Nat) (xs : Shape) (h : n+b < f) :
    xs ∈ enumP f n b ↔ Valid b xs ∧ xs.sum = n := by
  induction f generalizing n b xs with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero =>
      cases xs with
      | nil => simp [Valid,enumP]
      | cons x xs => simp [Valid,enumP]; omega
    | succ n =>
      cases b with
      | zero => cases xs <;> simp [Valid,enumP] <;> omega
      | succ b =>
        rw [enumP,List.mem_append,ih _ _ _ (by omega)]
        by_cases e : b ≤ n
        · rw [ite_eq_left e,List.mem_map]
          cases xs with
          | nil => simp [Valid]
          | cons x xs =>
            simp only [List.cons.injEq, List.sum_cons, Valid]
            constructor
            · rintro (⟨ys,hy,rfl,rfl⟩|⟨⟨hx,hb,hv⟩,hs⟩)
              · have hh := (ih _ _ _ (by omega)).mp hy
                exact ⟨⟨by omega,Nat.le_refl _,hh.1⟩,by omega⟩
              · exact ⟨⟨hx,by omega,hv⟩,hs⟩
            · rintro ⟨⟨hx,hb,hv⟩,hs⟩
              by_cases z : b+1=x
              · subst x
                exact .inl ⟨xs,(ih _ _ _ (by omega)).mpr ⟨hv,by omega⟩,rfl,rfl⟩
              · exact .inr ⟨⟨hx,by omega,hv⟩,hs⟩
        · rw [ite_eq_right e]
          cases xs with
          | nil => simp [Valid]
          | cons x xs =>
            simp only [List.not_mem_nil,false_or,Valid,List.sum_cons]
            constructor <;> rintro ⟨⟨hx,hb,hv⟩,hs⟩ <;> exact ⟨⟨hx,by omega,hv⟩,hs⟩

theorem consUnique (b : Nat) (l : List Shape) (h : l.Nodup) :
    (l.map (b::·)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    exact ⟨by simpa using h.1, ih h.2⟩

theorem unique (f n b : Nat) (h : n+b < f) : (enumP f n b).Nodup := by
  induction f generalizing n b with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp [enumP]
    | succ n =>
      cases b with
      | zero => simp [enumP]
      | succ b =>
        rw [enumP]
        split
        · refine List.nodup_append.mpr ⟨consUnique _ _ (ih _ _ (by omega)),ih _ _ (by omega),?_⟩
          intro a ha c hc eq
          obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
          subst c
          have hv := ((spec _ _ _ _ (by omega)).mp hc).1
          simp [Valid] at hv
          omega
        · simpa using ih (n+1) b (by omega)

def parts (n : Nat) := enumP (2*n+1) n n
def rank (xs : Shape) : Int := Int.ofNat (xs.headD 0) - Int.ofNat xs.length
def rankMod (p : Nat) (xs : Shape) : Nat := (rank xs % (p:Int)).toNat
abbrev Rows := List (List Shape)
def Ordered (p : Nat) (rows : Rows) : Prop :=
  ∀ row ∈ rows, row.map (rankMod p) = List.range p

structure Certificate (p n : Nat) (rows : Rows) : Prop where
  covers : ∀ xs, xs ∈ rows.flatten ↔ Valid n xs ∧ xs.sum = n
  disjoint : rows.flatten.Nodup
  ranks : Ordered p rows

def before (a b : Shape) := b.lex a (fun x y => decide (x < y))
def arrange : Nat → List Shape → List Shape
| 0,xs => xs
| _+1,[] => []
| f+1,a::l => arrange f (l.filter (before · a)) ++ a :: arrange f (l.filter fun x => !before x a)

theorem permArr (f : Nat) (l : List Shape) : (arrange f l).Perm l := by
  induction f generalizing l with
  | zero => simp [arrange]
  | succ f ih =>
    cases l with
    | nil => simp [arrange]
    | cons a l =>
      rw [arrange]
      apply List.Perm.trans ((ih _).append ((ih _).cons a))
      exact (List.perm_middle).trans ((List.filter_append_perm (before · a) l).cons a)
theorem certify (p n : Nat) (rows : Rows)
    (h : arrange 55 rows.flatten = parts n)
    (g : rows.all (fun r => r.map (rankMod p) == List.range p) = true) :
    Certificate p n rows := by
  have perm := permArr 55 rows.flatten
  rw [h] at perm
  exact ⟨fun xs => perm.mem_iff.symm.trans (spec _ _ _ _ (by omega)),
    perm.nodup_iff.mp (unique _ _ _ (by omega)),
    fun row hr => eq_of_beq ((List.all_eq_true.mp g) row hr)⟩
#print axioms certify
end OPAC
