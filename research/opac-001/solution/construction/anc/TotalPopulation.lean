import ResidualPopulation
namespace Strip.Series
open Poly
/-! The unrestricted product. Two binary expansions give each hook length a pair (a,b) of arm and leg. -/
abbrev Arm := Nat × Nat
def arms : List Arm := (List.range 1024).flatMap fun a => (List.range 1024).map (a,·)
def armSize (c : Arm) := c.1+c.2
def armHook (c : Arm) : Hook := (armSize c,c.1)
theorem armDigit (c : Arm) : toDigit (armHook c)=pair c.1 c.2 := by
  simp [toDigit,armHook,armSize,pair]
theorem memArms (a b : Nat) : (a,b) ∈ arms ↔ a<1024 ∧ b<1024 := by
  simp [arms]
theorem bindPermG {α β : Type} (l : List α) (f g : α → List β)
    (p : ∀ x, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih => simp only [List.flatMap_cons];exact (p x).append ih
theorem injectG {α β : Type} {l : List α} (n : l.Nodup)
    (f : α → β) (e : ∀ x y, f x=f y → x=y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {x y} a b => a (e x y b)) n)
theorem pairsG {α β γ : Type} {l : List α} {r : List β}
    (a : l.Nodup) (b : r.Nodup) (f : α → β → γ)
    (e : ∀ x y u v, f x y=f u v → x=u ∧ y=v) :
    (l.flatMap fun x => r.map (f x)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨s,t⟩ := List.nodup_cons.mp a
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨injectG b _ (fun y v h => (e x y x v h).2),ih t,?_⟩
    intro m i n j h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨u,hu,k⟩ := List.mem_flatMap.mp j
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp k
    exact s ((e x y u v h).1.symm ▸ hu)
theorem armsNodup : arms.Nodup :=
  pairsG List.nodup_range List.nodup_range Prod.mk (by simp)
theorem armTerms (i : Nat) : (terms (factor 0 i)).Perm (arms.map fun c => i*armSize c) := by
  rw [factor,ite_eq_left rfl,terms,arms,List.map_flatMap]
  apply ((binaryExpansion i 10).flatMap_right _).trans
  rw [List.flatMap_map]
  apply bindPermG
  intro a
  apply ((binaryExpansion i 10).map (i*a+·)).trans
  simp only [List.map_map,Function.comp_def,armSize,Nat.mul_add]
  exact .refl _
def fullDecks : Nat → List (List Arm)
| 0 => [[]]
| d+1 => (fullDecks d).flatMap fun l => arms.map fun c => c::l
def fullMass : Nat → List Arm → Nat
| _, [] => 0
| d, c::l => fullMass (d-1) l + d*armSize c
theorem fullCost (d : Nat) (l : List Arm) : cost d (l.map armHook)=fullMass d l := by
  induction l generalizing d with
  | nil => rfl
  | cons c l ih => simp [cost,fullMass,ih,armHook]
theorem fullTerms (d : Nat) : (terms (product 0 d)).Perm ((fullDecks d).map (fullMass d)) := by
  induction d with
  | zero => simp [product,terms,fullDecks,fullMass]
  | succ d ih =>
    rw [product,terms,fullDecks,List.map_flatMap]
    apply (ih.flatMap_right _).trans
    rw [List.flatMap_map]
    apply bindPermG
    intro l
    apply ((armTerms (d+1)).map (fullMass d l+·)).trans
    simp only [List.map_map,Function.comp_def,fullMass,Nat.add_sub_cancel]
    exact .refl _
theorem fullNodup (d : Nat) : (fullDecks d).Nodup := by
  induction d with
  | zero => simp [fullDecks]
  | succ d ih => exact pairsG ih armsNodup (fun l c => c::l) (by simp [and_comm])
theorem fullCons (d : Nat) (c : Arm) (l : List Arm) :
    c::l ∈ fullDecks (d+1) ↔ c ∈ arms ∧ l ∈ fullDecks d := by
  constructor
  · intro a
    obtain ⟨r,u,b⟩ := List.mem_flatMap.mp a
    obtain ⟨x,v,e⟩ := List.mem_map.mp b
    cases e;exact ⟨v,u⟩
  · rintro ⟨a,b⟩;exact List.mem_flatMap.mpr ⟨l,b,List.mem_map.mpr ⟨c,a,rfl⟩⟩
theorem fullLength {d : Nat} {l : List Arm} (m : l ∈ fullDecks d) : l.length=d := by
  induction d generalizing l with
  | zero => simp [fullDecks] at m;subst l;rfl
  | succ d ih =>
    obtain ⟨r,u,b⟩ := List.mem_flatMap.mp m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp b
    rw [List.length_cons,ih u]
/-- A digit of a partition with no restriction on its position. -/
def free (x : Hook) := 0 ≤ x.2 ∧ x.2 < (x.1:Int)+1
theorem armFree (c : Arm) : free (armHook c) := by simp only [free,armHook,armSize];omega
theorem armInj (c e : Arm) (h : armHook c=armHook e) : c=e := by
  simp only [armHook,armSize,Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)
theorem fullComplete (xs : List Hook) (ok : ∀ x ∈ xs, free x)
    (small : cost xs.length xs<1024) : ∃ l ∈ fullDecks xs.length, l.map armHook=xs := by
  induction xs with
  | nil => exact ⟨[],by simp [fullDecks],rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons,cost,Nat.add_sub_cancel] at small
    have t : x.1 ≤ (xs.length+1)*x.1 := Nat.le_mul_of_pos_left x.1 (Nat.succ_pos xs.length)
    have v := ok x (by simp)
    unfold free at v
    obtain ⟨l,u,e⟩ := ih (fun y i => ok y (by simp [i])) (by omega)
    refine ⟨(x.2.toNat,x.1-x.2.toNat)::l,(fullCons ..).mpr ⟨(memArms ..).mpr ⟨by omega,by omega⟩,u⟩,?_⟩
    rw [List.map_cons,e];congr 1
    apply Prod.ext <;> simp only [armHook,armSize] <;> omega
def fullCensus : Nat → List (Nat × List Arm)
| 0 => [(0,[])]
| d+1 => fullCensus d ++ (fullDecks (d+1)).map (d+1,·)
def fullWeight (a : Nat × List Arm) := a.1^2 + fullMass a.1 a.2
def fullDecode (a : Nat × List Arm) := (a.1,a.2.map armHook)
theorem fullMem (d k : Nat) (l : List Arm) : (k,l) ∈ fullCensus d ↔ k≤d ∧ l ∈ fullDecks k := by
  induction d with
  | zero => cases k <;> simp [fullCensus,fullDecks]
  | succ d ih =>
    rw [fullCensus,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (⟨a,b⟩|⟨u,v,e⟩)
      · exact ⟨by omega,b⟩
      · cases e;exact ⟨by omega,v⟩
    · rintro ⟨a,b⟩
      by_cases z : k=d+1
      · subst k;exact .inr ⟨l,b,rfl⟩
      · exact .inl ⟨by omega,b⟩
theorem fullCensusNodup (d : Nat) : (fullCensus d).Nodup := by
  induction d with
  | zero => simp [fullCensus]
  | succ d ih =>
    rw [fullCensus,List.nodup_append]
    refine ⟨ih,injectG (fullNodup _) _ (by simp),?_⟩
    intro x a y b e
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp b
    subst x
    have := ((fullMem ..).mp a).1
    omega
theorem fullCensusTerms (d : Nat) : (terms (series 0 d)).Perm ((fullCensus d).map fullWeight) := by
  induction d with
  | zero => simp [series,terms,fullCensus,fullWeight,fullMass]
  | succ d ih =>
    rw [series,terms,fullCensus,List.map_append]
    apply ih.append
    simp only [terms,List.replicate_succ,List.replicate_zero,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,fullWeight]
    simpa only [List.map_map,Function.comp_def] using (fullTerms (d+1)).map ((d+1)^2+·)
theorem fullUnique (a b : Nat × List Arm) (e : fullDecode a=fullDecode b) : a=b := by
  obtain ⟨k,l⟩ := a
  obtain ⟨j,r⟩ := b
  simp only [fullDecode,Prod.mk.injEq] at e
  exact Prod.ext e.1 (List.map_inj_right armInj |>.mp e.2)
theorem fullIff {d n : Nat} (small : n<1024) (cut : n<(d+1)^2) (k : Nat) (xs : List Hook) :
    (∃ a ∈ fullCensus d, fullDecode a=(k,xs) ∧ fullWeight a=n) ↔
    xs.length=k ∧ (∀ x ∈ xs, free x) ∧ k^2+cost k xs=n := by
  constructor
  · rintro ⟨⟨j,l⟩,m,e,w⟩
    cases e
    refine ⟨by simp [fullLength ((fullMem ..).mp m).2],?_,by rw [fullCost];exact w⟩
    intro x mx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mx
    exact armFree c
  · rintro ⟨rfl,ok,z⟩
    have le : xs.length ≤ d := by
      apply Classical.byContradiction; intro g
      have y := Nat.pow_le_pow_left (show d+1≤xs.length by omega) 2
      omega
    obtain ⟨l,m,e⟩ := fullComplete xs ok (by omega)
    refine ⟨(xs.length,l),(fullMem ..).mpr ⟨le,m⟩,Prod.ext rfl e,?_⟩
    change xs.length^2+fullMass xs.length l=n
    rw [←fullCost,e,z]
/-- A2. The unrestricted coefficient counts every partition of n, the empty one included. -/
theorem totalPopulation {d n : Nat} (small : n<1024) (cut : n<(d+1)^2) :
    coefficient (series 0 d) n=(Strip.pop n).length := by
  have all : freq n (fun _ => True)=(Strip.pop n).length := by simp [freq]
  rw [←all]
  unfold coefficient
  rw [(fullCensusTerms d).count_eq]
  apply transfer (fullCensus d) (fullCensusNodup d) fullDecode fullWeight free
    (fun a _ b _ e => fullUnique a b e) (fullIff small cut) (fun _ o => o)
  intro z s
  have g := (shapeMem z).mp s
  refine ⟨fun _ y m => ?_,fun _ => trivial⟩
  have q := g y m
  unfold goodD at q
  simp only [free,ofDigit,qty];omega
example : coefficient (series 0 0) 0=1 := by decide +kernel
#print axioms totalPopulation
end Strip.Series
