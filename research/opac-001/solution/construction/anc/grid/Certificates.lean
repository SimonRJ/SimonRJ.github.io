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
end OPAC
