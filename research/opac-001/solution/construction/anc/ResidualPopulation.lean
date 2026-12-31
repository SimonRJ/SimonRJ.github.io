import ResidualDeck
import Coverage
namespace Strip.Series
open Classical
/-! Hook lists in the residual product, read as the digits of ordinary partitions.
A hook (s,x) is the digit (s+1,x). The product lists the largest index first, so the list is reversed. -/
def toDigit (x : Hook) : Digit := ((x.1:Int)+1,x.2)
def ofDigit (z : Digit) : Hook := (qty z,z.2)
def embed (xs : List Hook) : D := (xs.map toDigit).reverse
theorem digitQty (x : Hook) : qty (toDigit x)=x.1 := by simp [qty,toDigit]
theorem ofTo (x : Hook) : ofDigit (toDigit x)=x := Prod.ext (digitQty x) rfl
theorem toOf {z : Digit} (g : goodD z) : toDigit (ofDigit z)=z := by
  unfold goodD at g
  apply Prod.ext
  · simp only [toDigit,ofDigit,qty];omega
  · rfl
theorem shapeMem (d : D) : shape d ↔ ∀ z ∈ d, goodD z := by
  induction d with
  | nil => simp [shape]
  | cons z t ih => obtain ⟨l,x⟩ := z;rw [shape,ih,List.forall_mem_cons];rfl
theorem liveMem (h : Int) (d : D) : live h d ↔ ∃ z ∈ d, active h z.1 z.2 := by
  induction d with
  | nil => simp [live]
  | cons z t ih => obtain ⟨l,x⟩ := z;rw [live,ih];simp
theorem wtSnoc (i : Nat) (l : D) (z : Digit) : wt i (l++[z])=wt i l+(i+l.length)*qty z := by
  induction l generalizing i with
  | nil => simp [wt]
  | cons y l ih =>
    rw [List.cons_append,wt,wt,ih,List.length_cons,show i+1+l.length=i+(l.length+1) by omega]
    omega
theorem embedWt (xs : List Hook) : wt 1 (embed xs)=cost xs.length xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold embed at *
    rw [List.map_cons,List.reverse_cons,wtSnoc,ih,List.length_reverse,List.length_map,digitQty,
      List.length_cons,cost,Nat.add_sub_cancel,Nat.add_comm 1]
theorem embedCost (xs : List Hook) : Strip.cost (embed xs)=xs.length^2+cost xs.length xs := by
  rw [Strip.cost,embedWt];simp [embed,Nat.pow_two]
theorem embedInj {a b : List Hook} (e : embed a=embed b) : a=b := by
  have u := congrArg (fun d : D => (d.reverse).map ofDigit) e
  simpa [embed,Function.comp_def,ofTo] using u
theorem embedOnto {z : D} (s : shape z) : embed ((z.reverse).map ofDigit)=z := by
  have g := (shapeMem z).mp s
  unfold embed
  rw [List.map_map,←List.map_reverse,List.reverse_reverse]
  conv => rhs; rw [←List.map_id z]
  exact List.map_congr_left (fun y m => toOf (g y m))
/-- Any duplicate-free, collision-free, exact census of hook lists counts the partitions it describes. -/
theorem transfer {α : Type} {n : Nat} (C : List α) (nd : C.Nodup)
    (dec : α → Nat × List Hook) (w : α → Nat) (ok : Hook → Prop)
    (uniq : ∀ a ∈ C, ∀ b ∈ C, dec a=dec b → a=b)
    (exact : ∀ k xs, (∃ a ∈ C, dec a=(k,xs) ∧ w a=n) ↔
      xs.length=k ∧ (∀ x ∈ xs, ok x) ∧ k^2+cost k xs=n)
    (bound : ∀ x, ok x → 0≤x.2 ∧ x.2<(x.1:Int)+1)
    (f : D → Prop) (same : ∀ z, shape z → (f z ↔ ∀ y ∈ z, ok (ofDigit y))) :
    (C.map w).count n=freq n f := by
  let F := (C.filter (fun a => w a==n)).map (fun a => embed (dec a).2)
  have len : (C.map w).count n=F.length := by
    simp only [F,List.length_map]
    rw [List.count,List.countP_map,List.countP_eq_length_filter]
    rfl
  have info (a : α) (m : a ∈ C.filter (fun a => w a==n)) : a ∈ C ∧ w a=n ∧
      (dec a).2.length=(dec a).1 ∧ (∀ x ∈ (dec a).2, ok x) ∧
      (dec a).1^2+cost (dec a).1 (dec a).2=n := by
    have q := List.mem_filter.mp m
    have e : w a=n := by simpa using q.2
    exact ⟨q.1,e,(exact _ _).mp ⟨a,q.1,rfl,e⟩⟩
  have fnd : F.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nd.filter _)
    intro a b ma mb ne eq
    obtain ⟨ia,_,la,_⟩ := info a ma
    obtain ⟨ib,_,lb,_⟩ := info b mb
    have e := embedInj eq
    exact ne (uniq a ia b ib (Prod.ext (by rw [←la,←lb,e]) e))
  have mem (z : D) : z ∈ F ↔ (shape z ∧ Strip.cost z=n) ∧ ∀ y ∈ z, ok (ofDigit y) := by
    constructor
    · intro m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,_,l,o,c⟩ := info a ma
      have back (y : Digit) (my : y ∈ embed (dec a).2) : ∃ x ∈ (dec a).2, toDigit x=y := by
        simpa [embed] using my
      refine ⟨⟨(shapeMem _).mpr ?_,?_⟩,?_⟩
      · intro y my
        obtain ⟨x,mx,rfl⟩ := back y my
        exact bound x (o x mx)
      · rw [embedCost,l];exact c
      · intro y my
        obtain ⟨x,mx,rfl⟩ := back y my
        rw [ofTo];exact o x mx
    · rintro ⟨⟨s,c⟩,o⟩
      have e := embedOnto s
      have t := embedCost ((z.reverse).map ofDigit)
      rw [e,c] at t
      obtain ⟨a,ma,da,wa⟩ := (exact _ ((z.reverse).map ofDigit)).mpr
        ⟨rfl,by
          intro x mx
          obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
          exact o y (List.mem_reverse.mp my),t.symm⟩
      refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ma,by simpa using wa⟩,?_⟩
      change embed (dec a).2=z
      rw [da];exact e
  have pm (z : D) : z ∈ (pop n).filter (fun d => decide (f d)) ↔ z ∈ F := by
    rw [List.mem_filter,decide_eq_true_eq,popSpec,mem]
    exact ⟨fun q => ⟨q.1,(same z q.1.1).mp q.2⟩,fun q => ⟨q.1,(same z q.1.1).mpr q.2⟩⟩
  have pnd : ((pop n).filter (fun d => decide (f d))).Nodup := List.Pairwise.filter _ (popNd n)
  rw [len]
  exact Nat.le_antisymm (fnd.length_le_of_subset (fun z m => (pm z).mpr m))
    (pnd.length_le_of_subset (fun z m => (pm z).mp m))
/-- A1. The residual coefficient counts exactly the partitions of n with no active hook. -/
theorem residualPopulation {h d n : Nat} (hp : h=2 ∨ h=3) (small : n<1024) (cut : n<(d+1)^2) :
    coefficient (series h d) n=freq n (fun z => ¬live (h:Int) z) := by
  rw [exactCount h d n hp]
  apply transfer (census h d) (censusNodup h d) (decode h) (weight h) (legal h)
    (fun _ ma _ mb e => censusUnique hp ma mb e) (censusIff hp small cut) (fun _ o => ⟨o.1,o.2.1⟩)
  intro z s
  have g := (shapeMem z).mp s
  have one (y : Digit) (m : y ∈ z) : legal h (ofDigit y) ↔ ¬active h y.1 y.2 := by
    have q := g y m
    unfold goodD at q
    have e : ((ofDigit y).1:Int)+1=y.1 := by simp only [ofDigit,qty];omega
    unfold legal
    rw [e]
    exact ⟨fun a => a.2.2,fun a => ⟨q.1,q.2,a⟩⟩
  rw [liveMem]
  constructor
  · intro a y m;exact (one y m).mpr (fun b => a ⟨y,m,b⟩)
  · rintro a ⟨y,m,b⟩;exact (one y m).mp (a y m) b
#print axioms transfer
#print axioms residualPopulation
end Strip.Series
