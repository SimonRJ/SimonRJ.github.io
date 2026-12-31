import Truncation
namespace Strip.Series
open Poly
def period (h : Nat) := 2*(2*h+1)
abbrev Code := Nat × Nat × Nat
def width (h : Nat) (c : Code) := c.1 + period h * c.2.2
def pos (h : Nat) (c : Code) := place h (↑(width h c)+1) c.2.1
def digits (h : Nat) : Nat → List (Nat × Nat)
| 0 => []
| j+1 => digits h j ++ (List.range (remaining h (j+1)).toNat).map (j,·)
def codes (h : Nat) : List Code :=
  (digits h (period h)).flatMap fun (j,t) => (List.range 1024).map fun q => (j,t,q)
theorem digitTerms (h i j : Nat) :
    terms (num h i j) = (digits h j).map (fun x => i*x.1) := by
  induction j with
  | zero => simp [num,terms,digits]
  | succ j ih =>
    simp only [num,terms,digits,ih,List.map_append,List.map_map,Function.comp_def]
    rw [show (fun _ : Nat => i*j) = Function.const Nat (i*j) from rfl,List.map_const,List.length_range]
private theorem bindPerm {α β : Type} (l : List α) (f g : α → List β)
    (p : ∀ x, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => simp only [List.flatMap_cons];exact (p x).append ih
theorem hookTerms (h i : Nat) (hp : h=2 ∨ h=3) :
    (terms (factor h i)).Perm ((codes h).map fun c => i*width h c) := by
  rw [factor,ite_eq_right (by omega),terms,digitTerms,List.flatMap_map,codes,List.map_flatMap]
  apply bindPerm
  rintro ⟨j,t⟩
  apply ((binaryExpansion (i*2*(2*h+1)) 10).map (i*j+·)).trans
  simp only [List.map_map,Function.comp_def,width,period,Nat.mul_add i j,Nat.mul_assoc]
  exact List.Perm.refl _
theorem memDigits (h k j t : Nat) :
    (j,t) ∈ digits h k ↔ j<k ∧ (t:Int)<remaining h (j+1) := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    simp only [digits,List.mem_append,ih,List.mem_map,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (a|⟨u,b,rfl,rfl⟩) <;> omega
    · intro a
      by_cases e : k=j
      · subst k;exact Or.inr ⟨t,by omega,rfl,rfl⟩
      · left;omega
theorem memCodes (h j t q : Nat) :
    (j,t,q) ∈ codes h ↔ j<period h ∧ (t:Int)<remaining h (j+1) ∧ q<1024 := by
  simp only [codes,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,m,c,l,e⟩
    cases e
    exact ⟨((memDigits ..).mp m).1,((memDigits ..).mp m).2,l⟩
  · rintro ⟨u,v,w⟩
    exact ⟨(j,t),(memDigits ..).mpr ⟨u,v⟩,q,w,rfl⟩
private theorem periodic (h j q : Nat) (hp : h=2 ∨ h=3) :
    remaining h (↑(width h (j,0,q))+1) = remaining h (j+1) := by
  rcases hp with rfl|rfl <;> simp [remaining,skipSize,spare,width,period] <;> omega
theorem validCode {h : Nat} (hp : h=2 ∨ h=3) {c : Code} (m : c ∈ codes h) :
    0 ≤ pos h c ∧ pos h c < ↑(width h c)+1 ∧ ¬ active h (↑(width h c)+1) (pos h c) := by
  obtain ⟨j,t,q⟩ := c
  apply sound (by omega) (by omega)
  exact ⟨by omega,(periodic h j q hp).symm ▸ ((memCodes ..).mp m).2.1⟩
theorem uniqueCode {h : Nat} (hp : h=2 ∨ h=3) {a b : Code}
    (ma : a ∈ codes h) (mb : b ∈ codes h)
    (e : width h a = width h b) (f : pos h a = pos h b) : a=b := by
  obtain ⟨j,t,q⟩ := a
  obtain ⟨k,u,r⟩ := b
  unfold pos at f
  rw [e] at f
  have z : (t:Int)=u := distinct (by omega) f
  have x := ((memCodes ..).mp ma).1
  have y := ((memCodes ..).mp mb).1
  rcases hp with rfl|rfl <;> simp [width,period] at e x y ⊢ <;> omega
theorem completeCode {h s : Nat} (hp : h=2 ∨ h=3) (small : s<period h*1024)
    {x : Int} (hx : 0≤x ∧ x<↑s+1) (no : ¬active h (↑s+1) x) :
    ∃ c ∈ codes h, width h c=s ∧ pos h c=x := by
  obtain ⟨u,hu,e⟩ := covers (by omega) hx no
  let j := s % period h
  let q := s / period h
  have w : width h (j,u.toNat,q)=s := Nat.mod_add_div s (period h)
  refine ⟨(j,u.toNat,q), (memCodes ..).mpr ⟨Nat.mod_lt _ (by unfold period;omega),?_,?_⟩,w,?_⟩
  · rw [←periodic h j q hp,show width h (j,0,q)=s from w]
    omega
  · exact (Nat.div_lt_iff_lt_mul (by unfold period;omega)).mpr (by rw [Nat.mul_comm];exact small)
  · unfold pos
    rw [w]; change place h (↑s+1) (↑u.toNat)=x; rw [Int.toNat_of_nonneg hu.1]
    exact e
private theorem injectMap {α β : Type} {l : List α} (n : l.Nodup)
    (f : α → β) (e : ∀ x y, f x=f y → x=y) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {x y} a b => a (e x y b)) n
private theorem pairs {α β γ : Type} {l : List α} {r : List β}
    (a : l.Nodup) (b : r.Nodup) (f : α → β → γ)
    (e : ∀ x y u v, f x y=f u v → x=u ∧ y=v) :
    (l.flatMap fun x => r.map (f x)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨s,t⟩ := List.nodup_cons.mp a
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨injectMap b _ (fun y v h => (e x y x v h).2),ih t,?_⟩
    intro m i n j h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨u,hu,k⟩ := List.mem_flatMap.mp j
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
    exact s ((e x y u v h).1.symm ▸ hu)
theorem noRepeat (h : Nat) : (codes h).Nodup := by
  have d (k : Nat) : (digits h k).Nodup := by
    induction k with
    | zero => simp [digits]
    | succ k ih =>
      rw [digits,List.nodup_append]
      refine ⟨ih,injectMap List.nodup_range _ (by simp),?_⟩
      intro x a y b e
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
      subst x
      have := ((memDigits ..).mp a).1
      omega
  exact pairs (d (period h)) List.nodup_range (fun x q => (x.1,x.2,q))
    (by rintro ⟨j,t⟩ y ⟨k,u⟩ v; simp [and_assoc])
def decks (h : Nat) : Nat → List (List Code)
| 0 => [[]]
| d+1 => (decks h d).flatMap fun l => (codes h).map fun c => c::l
def mass (h : Nat) : Nat → List Code → Nat
| _, [] => 0
| d, c::l => mass h (d-1) l + d*width h c
theorem deckNodup (h d : Nat) : (decks h d).Nodup := by
  induction d with
  | zero => simp [decks]
  | succ d ih =>
    exact pairs ih (noRepeat h) (fun l c => c::l) (by simp [and_comm])
theorem deckTerms (h d : Nat) (hp : h=2 ∨ h=3) :
    (terms (product h d)).Perm ((decks h d).map (mass h d)) := by
  induction d with
  | zero => simp [product,terms,decks,mass]
  | succ d ih =>
    rw [product,terms,decks,List.map_flatMap]
    apply (ih.flatMap_right _).trans
    rw [List.flatMap_map]
    apply bindPerm
    intro l
    apply ((hookTerms h (d+1) hp).map (mass h d l+·)).trans
    simp only [List.map_map,Function.comp_def,mass,Nat.add_sub_cancel]
    exact .refl _
def census (h : Nat) : Nat → List (Nat × List Code)
| 0 => [(0,[])]
| d+1 => census h d ++ (decks h (d+1)).map (d+1,·)
def weight (h : Nat) (a : Nat × List Code) := a.1^2 + mass h a.1 a.2
theorem censusMem (h d k : Nat) (l : List Code) :
    (k,l) ∈ census h d ↔ k≤d ∧ l ∈ decks h k := by
  induction d with
  | zero =>
    cases k <;> simp [census,decks]
  | succ d ih =>
    rw [census,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (⟨a,b⟩|⟨u,v,e⟩)
      · exact ⟨by omega,b⟩
      · cases e;exact ⟨by omega,v⟩
    · rintro ⟨a,b⟩
      by_cases z : k=d+1
      · subst k;exact .inr ⟨l,b,rfl⟩
      · exact .inl ⟨by omega,b⟩
theorem censusNodup (h d : Nat) : (census h d).Nodup := by
  induction d with
  | zero => simp [census]
  | succ d ih =>
    rw [census,List.nodup_append]
    refine ⟨ih,injectMap (deckNodup ..) _ (by simp),?_⟩
    intro x a y b e
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
    subst x
    have := ((censusMem ..).mp a).1
    omega
theorem censusTerms (h d : Nat) (hp : h=2 ∨ h=3) :
    (terms (series h d)).Perm ((census h d).map (weight h)) := by
  induction d with
  | zero => simp [series,terms,census,weight,mass]
  | succ d ih =>
    rw [series,terms,census,List.map_append]
    apply ih.append
    simp only [terms,List.replicate_succ,List.replicate_zero,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,weight]
    simpa only [List.map_map,Function.comp_def] using (deckTerms h (d+1) hp).map ((d+1)^2+·)
theorem exactCount (h d n : Nat) (hp : h=2 ∨ h=3) :
    coefficient (series h d) n = ((census h d).map (weight h)).count n :=
  (censusTerms h d hp).count_eq n
#print axioms exactCount
#print axioms censusNodup
#print axioms validCode
#print axioms completeCode
#print axioms uniqueCode
end Strip.Series
