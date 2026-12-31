import HookCodes
namespace Strip.Series
abbrev Hook := Nat × Int
def readHook (h : Nat) (c : Code) : Hook := (width h c,pos h c)
def legal (h : Nat) (x : Hook) :=
  0 ≤ x.2 ∧ x.2 < ↑x.1+1 ∧ ¬active h (↑x.1+1) x.2
def cost : Nat → List Hook → Nat
| _, [] => 0
| d, x::xs => cost (d-1) xs + d*x.1
theorem costMap (h d : Nat) (l : List Code) :
    cost d (l.map (readHook h)) = mass h d l := by
  induction l generalizing d with
  | nil => rfl
  | cons c l ih => simp [cost,mass,ih,readHook]
theorem deckCons (h d : Nat) (c : Code) (l : List Code) :
    c::l ∈ decks h (d+1) ↔ c ∈ codes h ∧ l ∈ decks h d := by
  constructor
  · intro a
    obtain ⟨r,u,b⟩ := List.mem_flatMap.mp a
    obtain ⟨x,v,e⟩ := List.mem_map.mp b
    cases e;exact ⟨v,u⟩
  · rintro ⟨a,b⟩;exact List.mem_flatMap.mpr ⟨l,b,List.mem_map.mpr ⟨c,a,rfl⟩⟩
theorem deckSound {h d : Nat} (hp : h=2 ∨ h=3) {l : List Code}
    (m : l ∈ decks h d) :
    l.length=d ∧ ∀ x ∈ l.map (readHook h), legal h x := by
  induction d generalizing l with
  | zero => simp [decks] at m;subst l;simp
  | succ d ih =>
    obtain ⟨r,mr,c,u,rfl⟩ := List.mem_flatMap.mp m |>.imp fun r a => And.intro a.1 (List.mem_map.mp a.2)
    obtain ⟨e,v⟩ := ih mr
    simp only [List.length_cons,e,List.map_cons,List.mem_cons]
    refine ⟨trivial,?_⟩
    rintro x (rfl|a)
    · exact validCode hp u
    · exact v x a
theorem deckUnique {h d : Nat} (hp : h=2 ∨ h=3) {l r : List Code}
    (a : l ∈ decks h d) (b : r ∈ decks h d)
    (e : l.map (readHook h)=r.map (readHook h)) : l=r := by
  induction d generalizing l r with
  | zero => simp [decks] at a b;exact a.trans b.symm
  | succ d ih =>
    cases l <;> cases r <;> simp only [List.map_cons,List.map_nil,List.cons.injEq] at e <;> try contradiction
    · have := (deckSound hp a).1; simp at this
    · obtain ⟨a,u⟩ := (deckCons ..).mp a
      obtain ⟨b,v⟩ := (deckCons ..).mp b
      apply List.cons.injEq _ _ _ _ |>.mpr;exact ⟨(uniqueCode hp a b (congrArg Prod.fst e.1) (congrArg Prod.snd e.1)),ih u v e.2⟩
theorem deckComplete {h : Nat} (hp : h=2 ∨ h=3) (xs : List Hook)
    (ok : ∀ x ∈ xs, legal h x) (small : cost xs.length xs<1024) :
    ∃ l ∈ decks h xs.length, l.map (readHook h)=xs := by
  induction xs with
  | nil => exact ⟨[],by simp [decks],rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons,cost,Nat.add_sub_cancel] at small
    have t : x.1 ≤ (xs.length+1)*x.1 := Nat.le_mul_of_pos_left x.1 (Nat.succ_pos xs.length)
    obtain ⟨a,b,v⟩ := ok x (by simp)
    obtain ⟨c,m,w,p⟩ := completeCode (s:=x.1) hp (by unfold period;omega) ⟨a,b⟩ v
    obtain ⟨l,u,e⟩ := ih (fun y i => ok y (by simp [i])) (by omega)
    exact ⟨c::l,(deckCons ..).mpr ⟨m,u⟩,by rw [List.map_cons,e]; congr 1; exact Prod.ext w p⟩
#print axioms deckSound
#print axioms deckUnique
#print axioms deckComplete
def decode (h : Nat) (a : Nat × List Code) := (a.1,a.2.map (readHook h))
theorem censusUnique {h d : Nat} (hp : h=2 ∨ h=3) {a b : Nat × List Code}
    (ma : a ∈ census h d) (mb : b ∈ census h d) (e : decode h a=decode h b) : a=b := by
  obtain ⟨k,l⟩ := a
  obtain ⟨j,r⟩ := b
  simp only [decode,Prod.mk.injEq] at e
  obtain ⟨rfl,e⟩ := e
  exact congrArg (Prod.mk k) (deckUnique hp ((censusMem ..).mp ma).2 ((censusMem ..).mp mb).2 e)
theorem censusIff {h d n : Nat} (hp : h=2 ∨ h=3)
    (small : n<1024) (cut : n<(d+1)^2) (k : Nat) (xs : List Hook) :
    (∃ a ∈ census h d, decode h a=(k,xs) ∧ weight h a=n) ↔
    xs.length=k ∧ (∀ x ∈ xs, legal h x) ∧ k^2 + cost k xs=n := by
  constructor
  · rintro ⟨⟨j,l⟩,m,e,w⟩
    cases e
    obtain ⟨a,b⟩ := deckSound hp ((censusMem ..).mp m).2
    exact ⟨by simp [a],b,by rw [costMap];exact w⟩
  · rintro ⟨rfl,ok,z⟩
    have le : xs.length ≤ d := by
      apply Classical.byContradiction; intro g
      have y := Nat.pow_le_pow_left (show d+1≤xs.length by omega) 2
      omega
    obtain ⟨l,m,e⟩ := deckComplete hp xs ok (by omega)
    refine ⟨(xs.length,l),(censusMem ..).mpr ⟨le,m⟩,Prod.ext rfl e,?_⟩
    change xs.length^2 + mass h xs.length l=n
    rw [←costMap,e,z]
#print axioms censusUnique
#print axioms censusIff
end Strip.Series
