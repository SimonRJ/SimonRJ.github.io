import PathCount
namespace OPAC.PartitionDP

-- Each branch has a symbol, a new node and a count. The scan returns
-- the selected branch, its local index and the number of comparisons.
abbrev Branch := Symbol × Node × Nat
def children (rank : Bool) (t : Table) (z : Node) :=
  fun x => match step rank z x with
    | none => (x,z,0)
    | some w => (x,w,(lookup w t).1)
def choose : List Branch → Nat → Option (Symbol × Node × Nat) × Nat
| [],_ => (none,0)
| (x,w,m)::xs,i =>
  if i<m then (some (x,w,i),1) else
  let r := choose xs (i-m)
  (r.1,r.2+1)
theorem comparisons (xs : List Branch) (i : Nat) : (choose xs i).2 ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp [choose]
  | cons a xs ih =>
    rcases a with ⟨x,w,m⟩
    simp only [choose,List.length_cons];split
    · simp
    · exact Nat.succ_le_succ (ih _)

def readPath (rank : Bool) (n : Nat) (t : Table) : Nat → Node → Nat → Word × Nat
| 0,_,_ => ([],1)
| d+1,z,i =>
  let b := (terminal rank z).toNat
  if i<b then ([],1) else
  let a := choose ((symbols n).map (children rank t z)) (i-b)
  let c := (update rank n t z).2+a.2+1
  match a.1 with
  | none => ([],c)
  | some (x,w,j) =>
    let r := readPath rank n t d w j
    (x::r.1,c+r.2)
def actionCost (n : Nat) := cost n+(n+1)^2+1

theorem traversal (rank : Bool) (n d : Nat) (z : Node) (i : Nat) :
    (readPath rank n (row rank n n) d z i).2 ≤ 1+d*actionCost n := by
  induction d generalizing z i with
  | zero => simp [readPath]
  | succ d ih =>
    let t := row rank n n
    let a := choose ((symbols n).map (children rank t z)) (i-(terminal rank z).toNat)
    have b : a.2 ≤ (n+1)^2 := by
      have h := comparisons ((symbols n).map (children rank t z)) (i-(terminal rank z).toNat)
      rwa [List.length_map,symSize] at h
    have c := updateCost rank n n z
    rw [readPath,Nat.succ_mul]
    dsimp only [a,t] at *
    split
    · simp
    · split
      · simp only [actionCost] at *;omega
      · rename_i x w j e
        have h := ih w j
        simp only [actionCost] at *
        omega

theorem selectBranch (rank : Bool) (n : Nat) (z : Node) (h : bounded n z)
    (d : Nat) (hd : fuel rank z ≤ d+1) (hdn : d≤n)
    (l : List Symbol) (i : Nat)
    (ok : i < (l.flatMap (block rank z (allPaths rank n d))).length) :
    ∃ x w j, (choose (l.map (children rank (row rank n n) z)) i).1 = some (x,w,j) ∧
      step rank z x=some w ∧ j<(allPaths rank n d w).length ∧
      (l.flatMap (block rank z (allPaths rank n d)))[i]? =
        ((allPaths rank n d w)[j]?).map (List.cons x) := by
  induction l generalizing i with
  | nil => simp at ok
  | cons x xs ih =>
    rw [List.flatMap_cons] at ok ⊢
    rw [List.map_cons]
    cases e : step rank z x with
    | none =>
      have a : block rank z (allPaths rank n d) x=[] := by simp [block,e]
      simp only [a,List.nil_append] at ok ⊢
      simpa [children,e,choose] using ih i ok
    | some w =>
      obtain ⟨v,s,_⟩ := decrease h e
      have eq : spec rank n n w = spec rank n d w := by
        have u : ∀ k, d≤k → spec rank n k w = spec rank n d w := by
          intro k hk
          induction k with
          | zero => have : d=0 := by omega
                    rw [this]
          | succ k ih =>
            by_cases a : d=k+1
            · rw [a]
            · rw [stable rank n k w v (by omega),ih (by omega)]
        exact u n hdn
      have c : children rank (row rank n n) z x = (x,w,(allPaths rank n d w).length) := by
        simp only [children,e,size,←eq]
        exact congrArg (fun j => (x,w,j)) (lookupEq w (nodes n) (spec rank n n) ((contains _ _).mpr v))
      have a : block rank z (allPaths rank n d) x=(allPaths rank n d w).map (List.cons x) := by simp [block,e]
      rw [c,choose,a]
      rw [a,List.length_append,List.length_map] at ok
      split
      · rename_i b
        refine ⟨x,w,i,rfl,e,b,?_⟩
        rw [List.getElem?_append_left (by simpa),List.getElem?_map]
      · rename_i b
        rw [List.getElem?_append_right (by rw [List.length_map];omega),List.length_map]
        exact ih _ (by omega)

theorem readCorrect (rank : Bool) (n d : Nat) (z : Node) (h : bounded n z)
    (hd : fuel rank z ≤ d) (hdn : d≤n) (i : Nat) (v : i < (allPaths rank n d z).length) :
    (allPaths rank n d z)[i]? = some (readPath rank n (row rank n n) d z i).1 := by
  induction d generalizing z i with
  | zero =>
    unfold allPaths start at v ⊢
    split at v <;> simp at v
    subst i;simp [readPath, *]
  | succ d ih =>
    have b : (start rank z).length=(terminal rank z).toNat := by
      unfold start;cases terminal rank z <;> rfl
    rw [readPath,allPaths];dsimp only
    rw [allPaths,List.length_append,b] at v
    split
    · rename_i g
      rw [List.getElem?_append_left (by omega)]
      unfold start
      cases e : terminal rank z <;> rw [e] at g <;> simp at g
      rw [g];rfl
    · rename_i g
      rw [List.getElem?_append_right (by omega),b]
      obtain ⟨x,w,j,a,m,t,r⟩ := selectBranch rank n z h d hd (by omega) (symbols n)
        (i-(terminal rank z).toNat) (by omega)
      obtain ⟨v,l,_⟩ := decrease h m
      rw [r,a,ih w v (by omega) (by omega) j t];rfl

theorem decoded (rank : Bool) (n : Nat) (z : Node) (h : bounded n z)
    (i : Nat) (ok : i<(lookup z (build rank n n).1).1) :
    let r := readPath rank n (build rank n n).1 n z i
    accept rank z r.1 ∧ r.2 ≤ 1+n*actionCost n ∧
    (allPaths rank n n z)[i]?=some r.1 := by
  have e : fuel rank z ≤ n := by unfold fuel bounded at *;split <;> omega
  have v : i < (allPaths rank n n z).length := by rw [size,← (exactCount rank n z h).1];exact ok
  have f := readCorrect rank n n z h e (Nat.le_refl _) i v
  simp only [(table rank n n).1]
  exact ⟨(enumerates rank n n z h e _).mp (List.mem_of_getElem? f),traversal _ _ _ _ _,f⟩
#print axioms decoded
def before (x : Symbol) : List Branch → Nat × Nat
| [] => (0,0)
| (y,_,k)::xs => if x=y then (0,1) else
  let a := before x xs
  (k+a.1,1+a.2)
theorem beforeCost (x : Symbol) (xs : List Branch) : (before x xs).2≤xs.length := by
  induction xs with
  | nil => simp [before]
  | cons v xs ih =>
    rcases v with ⟨y,w,k⟩
    simp only [before,List.length_cons]
    split <;> simp <;> omega

theorem beforeCorrect (xs : List Symbol) (g : Symbol → Branch)
    (tag : ∀ x, (g x).1=x) (a : xs.Nodup) (i : Nat) (x : Symbol) (w : Node) (j : Nat)
    (e : (choose (xs.map g) i).1 = some (x,w,j)) :
    x ∈ xs ∧ (before x (xs.map g)).1 + j = i := by
  induction xs generalizing i with
  | nil => simp [choose] at e
  | cons b xs ih =>
    rw [List.nodup_cons] at a
    obtain ⟨y,z,k,h⟩ : ∃ y z k, g b=(y,z,k) := by
      exact ⟨_,_,_,rfl⟩
    have q := tag b;rw [h] at q;change y=b at q;subst y
    rw [List.map_cons,h,choose] at e
    rw [List.map_cons,h,before]
    split at e
    · simp at e;obtain ⟨rfl,rfl,rfl⟩ := e;simp
    · rename_i v
      obtain ⟨u,t⟩ := ih a.2 (i-k) e
      have l : x≠b := by intro r;subst x;exact a.1 u
      simp [l,u];omega

def writePath (rank : Bool) (n : Nat) (t : Table) : Node → Word → Nat × Nat
| _,[] => (0,1)
| z,x::xs =>
  match step rank z x with
  | none => (0,1)
  | some w =>
    let a := before x ((symbols n).map (children rank t z))
    let r := writePath rank n t w xs
    ((terminal rank z).toNat+(a.1+r.1),
      (update rank n t z).2+a.2+1+r.2)

theorem inverse (rank : Bool) (n d : Nat) (z : Node) (h : bounded n z)
    (hd : fuel rank z ≤ d) (hdn : d≤n) (i : Nat) (v : i < (allPaths rank n d z).length) :
    let t := row rank n n
    let p := (readPath rank n t d z i).1
    (writePath rank n t z p).1=i ∧ (writePath rank n t z p).2 ≤ 1+d*actionCost n := by
  induction d generalizing z i with
  | zero =>
    unfold allPaths start at v
    split at v <;> simp at v
    subst i;simp [readPath,writePath]
  | succ d ih =>
    have b : (start rank z).length=(terminal rank z).toNat := by
      unfold start;cases terminal rank z <;> rfl
    rw [allPaths,List.length_append,b] at v
    simp only [readPath]
    split
    · rename_i g
      have l : i=0 := by cases e : terminal rank z <;> rw [e] at g <;> simp_all
      simp [writePath,l]
    · rename_i g
      obtain ⟨x,w,j,a,m,t,r⟩ := selectBranch rank n z h d hd (by omega) (symbols n)
        (i-(terminal rank z).toNat) (by omega)
      obtain ⟨v,l,_⟩ := decrease h m
      have y := ih w v (by omega) (by omega) j t
      let f := children rank (row rank n n) z
      have u := (beforeCorrect _ f (by intro s;unfold f children;split <;> rfl)
        (distinctSymbols n) _ x w j a).2
      have c := beforeCost x ((symbols n).map f)
      rw [List.length_map,symSize] at c
      have k := updateCost rank n n z
      rw [a,Nat.succ_mul]
      simp only [writePath,m,actionCost,f] at *
      omega
#print axioms inverse
end OPAC.PartitionDP
