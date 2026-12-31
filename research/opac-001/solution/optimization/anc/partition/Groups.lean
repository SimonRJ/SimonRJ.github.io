import Weighted
namespace OPAC.Cell
open Lattice (T Q D shift)
open Network (bits tags everyBit everyTag)

def group (k j n w : Int) (x : Cell) :=
  valid k x ∧ (index x-j)%k=0 ∧ k*energy x+w*(index x-j) = k*n

def allCells (r : Nat) : List Cell :=
  ((box r).flatMap fun i => (box r).flatMap fun m => bits.flatMap fun d =>
    (shapes r).map (f i m d)) ++
  (tags.flatMap fun t => (box r).flatMap fun a =>
    (box r).flatMap fun b => bits.map (h t a b))

theorem wide (a b : Int) :
    8*((a.natAbs:Int)+b.natAbs) ≤ D a b+100 ∧
    (Tiles.cone a b → 8*((a.natAbs:Int)+b.natAbs) ≤ Q a b+100) := by
  have g (x : Int) : 8*(x.natAbs:Int) ≤ x*x+x+25 := by
    by_cases p : x<0
    · have h := Int.mul_nonneg (show 0 ≤ ((x+5).natAbs:Int) by omega)
        (show 0 ≤ ((x+5).natAbs:Int) by omega)
      have q : (x.natAbs:Int)= -x := by omega
      by_cases z : x+5 <0
      · rw [show ((x+5).natAbs:Int)= -(x+5) by omega] at h;grind
      · rw [show ((x+5).natAbs:Int)=x+5 by omega] at h;grind
    · have q : (x.natAbs:Int)=x := by omega
      by_cases z : x<4
      · have h := Int.mul_nonneg (show 0≤4-x by omega) (show 0≤4-x by omega);grind
      · have h := Int.mul_nonneg (show 0≤x-4 by omega) (show 0≤x-4 by omega);grind
  have s (x : Int) : 0≤x*x := by
    by_cases h : 0≤x
    · exact Int.mul_nonneg h h
    · have h' : x<0 := by omega
      exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h' h')
  have ha := g a
  have hb := g b
  have va := s a
  have vb := s b
  unfold D Q
  constructor
  · grind
  rintro (⟨x,y⟩|⟨x,y⟩)
  · have := Int.mul_nonneg x y;grind
  · have := Int.mul_pos_of_neg_of_neg x y;grind

theorem weightedBound (k i n w : Int) (p : k=2 ∨ k=3) (e : w=0 ∨ w=2)
    (m : Int) (d : Bool) (x : Shape) (j : Int) (g : group k i n w (f j m d x)) :
    let r := 1000+20*(i.natAbs+n.natAbs);
    -(r:Int) ≤ m ∧ m≤r ∧ x.sum≤r ∧ -(r:Int) ≤ j ∧ j≤r := by
  obtain ⟨⟨_,v,h⟩,_,z⟩ := g
  simp only [index,energy] at z
  have hl : x.length ≤ x.sum := by have := cutSpec (xs:=x) v;omega
  have hw := widthSum x
  change (width x:Int)-x.length+k*m≤j ∧ j<(width x:Int)-x.length+k*(1-m) at h
  have t := triangleBounds m
  have q := triangleBounds (-m)
  rw [show T (-m)=T m+2*m by unfold T;grind] at q
  rcases p with rfl|rfl <;> rcases e with rfl|rfl <;> simp only <;> omega

theorem finiteGroup (k i n w : Int) (p : k=2 ∨ k=3) (e : w=0 ∨ w=2) :
    Small (group k i n w) := by
  let r := 1000+20*(i.natAbs+n.natAbs)
  refine ⟨allCells r,?_⟩
  intro y g
  cases y with
  | f j m d x =>
    obtain ⟨l,u,h,s,t⟩ := weightedBound _ _ _ _ p e _ _ _ _ g
    exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨j,boxSpec s t,List.mem_flatMap.mpr ⟨m,boxSpec l u,List.mem_flatMap.mpr
        ⟨d,everyBit _,List.mem_map.mpr ⟨x,shapesSpec g.1.2.1 h,rfl⟩⟩⟩⟩))
  | h t a b d =>
    have q : 8*((a.natAbs:Int)+b.natAbs) ≤ Tiles.height t a b +100 := by
      unfold Tiles.height
      split
      · exact (wide a b).1
      · rename_i ne; exact (wide a b).2 (g.1.1.2.resolve_left ne)
    have hh := g.2.2
    simp only [energy,index] at hh
    have bd : (a.natAbs:Int)+b.natAbs ≤ r := by
      have j : -3*((a.natAbs:Int)+b.natAbs)-2 ≤ Tiles.degree t a b := by
        cases t <;> simp only [Tiles.degree] <;> omega
      unfold r
      rcases p with rfl|rfl <;> rcases e with rfl|rfl <;> omega
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨t,everyTag _,
      List.mem_flatMap.mpr ⟨a,boxSpec (by omega) (by omega),List.mem_flatMap.mpr
        ⟨b,boxSpec (by omega) (by omega),List.mem_map.mpr ⟨d,everyBit _,rfl⟩⟩⟩⟩))

instance (k i n w : Int) (x : Cell) : Decidable (group k i n w x) := by unfold group;infer_instance
def moveGroup (k i n : Int) (p : k=2 ∨ k=3 ∧ i%3≠0) :
    Match (group k i n 2) color := by
  refine ⟨half k,?_⟩
  rintro x ⟨v,g,t⟩
  obtain ⟨h,b,s,d,q⟩ := halfSpec k x v (by rcases p with rfl|⟨rfl,_⟩ <;> omega)
  exact ⟨⟨h,by rcases p with rfl|⟨rfl,_⟩ <;> omega,by omega⟩,b,s⟩

def peel (k i n w : Int) (p : k=2 ∨ k=3) (e : w=0 ∨ w=2)
    (g : Match (group k i n w) color)
    (step : ∀ t : Int, t≠0 → Solved k (i+k*t) (n-w*t)) :
    Solved k i n := by
  classical
  have sub : ∀ x, slice k i n x → group k i n w x := by
    rintro x ⟨v,u,t⟩
    exact ⟨v, by simp [u],by simp [u,t]⟩
  apply removeMatched _ _ _ sub (finiteGroup k i n w p e) g
  let R := fun x => group k i n w x ∧ ¬slice k i n x
  let eligible := fun (j m : Int) => (j-i)%k=0 ∧ k*m+w*(j-i)=k*n ∧ ¬(j=i ∧ m=n)
  have smaller (j m : Int) (h : eligible j m) : Solved k j m := by
    let t := (j-i)/k
    have a : j = i+k*t := by have := h.1;unfold t; rcases p with rfl|rfl <;> omega
    have b : m = n-w*t := by
      have s := h.2.1;rw [a] at s; rcases p with rfl|rfl <;> rcases e with rfl|rfl <;> omega
    have ht : t≠0 := by intro h0;apply h.2.2;exact ⟨by simpa [h0] using a,by simpa [h0] using b⟩
    rw [a,b];exact step _ ht
  letI (j m : Int) : Decidable (eligible j m) := by unfold eligible;infer_instance
  let f (j m : Int) := if h : eligible j m then (smaller j m h).run else id
  let b := fun x => f (index x) (energy x) x
  refine ⟨b,?_⟩
  intro x h
  have u : eligible (index x) (energy x) := ⟨h.1.2.1,h.1.2.2,fun z => h.2 ⟨h.1.1,z⟩⟩
  have use : ∀ y, slice k (index x) (energy x) y →
      slice k (index x) (energy x) (f x.index x.energy y) ∧
      f x.index x.energy (f x.index x.energy y)=y ∧ color (f x.index x.energy y)%2≠color y%2 := by
    simp only [f,dite_eq_left u]; exact (smaller _ _ u).spec
  obtain ⟨⟨v,j,m⟩,r,c⟩ := use x ⟨h.1.1,rfl,rfl⟩
  change index (b x)=_ at j
  change energy (b x)=_ at m
  refine ⟨⟨⟨v,by rw [j];exact h.1.2.1,by rw [j,m];exact h.1.2.2⟩,?_⟩,?_,c⟩
  · intro t
    exact h.2 ⟨h.1.1,j.symm.trans t.2.1,m.symm.trans t.2.2⟩
  · change f (index (b x)) (energy (b x)) (b x)=x
    rw [j,m];exact r

def along (P : Int → Type) (g : ∀ i, P i ⇄ P (i+1)) (i : Int) : P 0 ⇄ P i := by
  have a : ∀ n : Nat, (P 0 ⇄ P n) × (P 0 ⇄ P (-(n:Int))) := by
    intro n
    induction n with
    | zero => simp;exact (⟨⟨id,id⟩,⟨id,id⟩⟩)
    | succ n ih =>
      constructor
      · exact ih.1.trans (g n)
      · have e := g (-((n+1:Nat):Int))
        rw [show -((n+1:Nat):Int)+1= -(n:Int) by omega] at e
        exact ih.2.trans e.symm
  by_cases h : 0≤i
  · simpa [Int.toNat_of_nonneg h] using (a i.toNat).1
  · have e : -(((-i).toNat):Int)=i := by omega
    rw [←e];exact (a (-i).toNat).2

def reduceTwo (j n : Int) : Solved 2 0 n ⇄ Solved 2 j (n+T j) := by
  have a := along (fun i => Solved 2 i (n+T i)) (by
    intro i
    have h := both 2 i (n+T i)
    rw [show nxt 2 i=i+1 by unfold nxt;omega,
        show n+T i+shift 2 i=n+T (i+1) by unfold shift T;grind] at h
    exact h) j
  simpa [T] using a

def second (i n : Int) : Solved 2 i n := by
  suffices a : ∀ l : Nat, ∀ n : Int, n<l → Solved 2 0 n by
    have e := (reduceTwo i (n-T i)).mp (a ((n-T i).toNat+1) _ (by omega))
    rwa [Int.sub_add_cancel] at e
  intro l
  induction l with
  | zero => intro e h; exact negative _ _ _ (by omega)
  | succ l ih =>
    intro e h
    apply peel 2 0 e 2 (.inl rfl) (.inr rfl) (moveGroup _ _ _ (.inl rfl))
    intro t ht
    have g := Lattice.twoDrop t ht
    have z := (reduceTwo (2*t) (e-2*t-T (2*t))).mp (ih _ (by omega))
    rw [Int.sub_add_cancel] at z; simpa using z
#print axioms second
end OPAC.Cell
