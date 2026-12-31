import InitialCases
/-! Any numbering of the ordered paths and any order of the slot blocks.
An evaluator that reads a path number, moves the slot and writes the path with the
returned number is the action of `execute` conjugated by a relabelling of partitions.
The relabelling keeps the weight and commutes with the reflection. -/
namespace OPAC.Engine
open OPAC.PartitionDP OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation

/-- A numbering of the representative words of each key and its inverse. -/
structure Coding where
  num : Key → Word → Nat
  word : Key → Nat → Option Word

/-- `num` and `word` are inverse between a fibre and the initial segment of its length. -/
def Coding.Valid (c : Coding) (r : Bool) (n : Nat) : Prop := ∀ k, legalKey k →
  (∀ p∈fibre r n k.w k.mode, c.num k p<(fibre r n k.w k.mode).length ∧ c.word k (c.num k p)=some p) ∧
  ∀ i, i<(fibre r n k.w k.mode).length → ∃ p∈fibre r n k.w k.mode, c.word k i=some p ∧ c.num k p=i

def place (c : Coding) (r : Bool) (n : Nat) (x : Shape) : Place :=
  let z := orientPath r (raw r n x)
  ⟨z.1,z.2.1,c.num z.1 z.2.2⟩

/-- The evaluator with numbering `c` and block list `l`. -/
def evaluate (c : Coding) (l : List Block) (r f : Bool) (h n : Nat) (x : Shape) : Option Shape :=
  match (move h l f (place c r n x)).1 with
  | none => none
  | some a => (c.word a.key a.idx).map fun p => (emit r n (reflectWord a.rev p)).1

variable {r : Bool} {n h : Nat}

/-- Key, orientation and representative word of a partition. -/
theorem oriented' (v : 2≤n) (x : Part n) :
    let z := orientPath r (raw r n x.val)
    legalKey z.1 ∧ (z.2.1=true → active z.1) ∧ z.2.2∈fibre r n z.1.w z.1.mode ∧
    (address r n x.val).key=z.1 ∧ (address r n x.val).rev=z.2.1 := by
  have g := legalAddress r n v x
  obtain ⟨a,b,p,e⟩ := pathCons r v x
  unfold path at e
  have m := oriented r n a b p ⟨x.val,x.property.1,x.property.2,e⟩ v
  rw [←e] at m
  exact ⟨g.1,g.2.1,m,rfl,rfl⟩

theorem keyEq {k : Key} (u : legalKey k) (i : ¬active k) : k=⟨0,false⟩ := by
  obtain ⟨w,p⟩ := k
  unfold active at i
  cases p <;> simp_all

/-- Decoding a word with an orientation, then reading it back. -/
theorem written (v : 2≤n) (k : Key) (s : Bool) (u : legalKey k) (p : Word)
    (m : p∈fibre r n k.w k.mode) :
    ∃ y : Part n, (emit r n (reflectWord s p)).1=y.val ∧
      orientPath r (raw r n y.val)=(k,orientKey k s,p) := by
  have q : valid r n (reflectWord s p) := by
    unfold reflectWord;split
    · exact flipValid (validFibre k m) v
    · exact validFibre k m
  obtain ⟨y,g,t,d⟩ := q
  have o := (codec r n y g t v).2.2.1
  rw [d] at o
  refine ⟨⟨y,g,t⟩,o,?_⟩
  dsimp only
  rw [d]
  by_cases a : active k
  · have e : orientKey k s=s := by
      unfold orientKey active at *;split
      · rename_i z;simp [z.1,z.2] at a
      · rfl
    rw [e]
    exact reorient r n v k s u (fun _ => a) p m
  · have e := keyEq u a
    subst e
    have w : reflectWord s p=p := by
      unfold reflectWord;split
      · obtain ⟨y',s',j',t'⟩ := validFibre ⟨0,false⟩ m
        have i := pathRev r v (⟨y',s',j'⟩ : Part n)
        have o' : accepts r ⟨0,false⟩ (⟨y',s',j'⟩ : Part n) := by
          unfold accepts path;dsimp only;rw [t'];exact m
        rw [(fixedIff r v _).mpr o'] at i
        unfold path at i;dsimp only at i;rw [t'] at i
        exact i.symm
      · rfl
    rw [w]
    exact reorient r n v ⟨0,false⟩ false u (by simp) p m

namespace Setting
variable (s : Setting r n h) {c : Coding} (g : c.Valid r n)
include s g

theorem relabelAt (x : Part n) : ∃ y : Part n, address r n y.val=place c r n x.val := by
  obtain ⟨a,b,m,_,_⟩ := oriented' (r:=r) s.big x
  obtain ⟨y,_,e⟩ := addressOutput r n s.big (place c r n x.val) ⟨a,b,((g _ a).1 _ m).1⟩
  exact ⟨y,e⟩

theorem relabelBack (y : Part n) : ∃ x : Part n, place c r n x.val=address r n y.val := by
  have u := legalAddress r n s.big y
  obtain ⟨p,m,_,e⟩ := (g _ u.1).2 _ u.2.2
  obtain ⟨x,_,o⟩ := written s.big (address r n y.val).key (address r n y.val).rev u.1 p m
  refine ⟨x,?_⟩
  unfold place
  rw [o]
  dsimp only
  rw [e]
  exact normLegal r n _ u

theorem placeInj (x y : Part n) (e : place c r n x.val=place c r n y.val) : x=y := by
  obtain ⟨a,_,m,_,_⟩ := oriented' (r:=r) s.big x
  obtain ⟨_,_,m',_,_⟩ := oriented' (r:=r) s.big y
  have k : (orientPath r (raw r n x.val)).1=(orientPath r (raw r n y.val)).1 := congrArg Place.key e
  have t : (orientPath r (raw r n x.val)).2.1=(orientPath r (raw r n y.val)).2.1 := congrArg Place.rev e
  have i : c.num _ (orientPath r (raw r n x.val)).2.2=c.num _ (orientPath r (raw r n y.val)).2.2 :=
    congrArg Place.idx e
  have p := ((g _ a).1 _ m).2
  rw [i,k] at p
  rw [k] at a
  rw [((g _ a).1 _ m').2] at p
  apply inject r s.big
  have q := restoreWord r (raw r n x.val)
  have q' := restoreWord r (raw r n y.val)
  rw [t,←Option.some.inj p,q'] at q
  exact q.symm

/-- The relabelling: the partition whose ordinary address is the place read by `c`. -/
noncomputable def relabel : Bij (Part n) (Part n) where
  f x := (s.relabelAt g x).choose
  g y := (s.relabelBack g y).choose
  left x := s.placeInj g _ _ (((s.relabelBack g _).choose_spec).trans (s.relabelAt g x).choose_spec)
  right y := s.extAddr _ _ (((s.relabelAt g _).choose_spec).trans (s.relabelBack g y).choose_spec)

theorem relabelSpec (x : Part n) : address r n ((s.relabel g).f x).val=place c r n x.val :=
  (s.relabelAt g x).choose_spec

theorem relabelWeight (x : Part n) :
    (world r s.big).wt ((s.relabel g).f x)=(world r s.big).wt x := by
  rw [s.wtAddr,s.wtAddr,s.relabelSpec g]
  obtain ⟨_,_,_,k,t⟩ := oriented' (r:=r) s.big x
  simp only [value,place,k,t]

theorem relabelFlip (x : Part n) : (s.relabel g).f ((world r s.big).rev x)=
    (world r s.big).rev ((s.relabel g).f x) := by
  apply s.extAddr
  rw [s.relabelSpec g,flipAddress,s.relabelSpec g]
  have e := flipAddress r s.big x
  obtain ⟨a,_,m,k,t⟩ := oriented' (r:=r) s.big x
  obtain ⟨_,_,m',k',t'⟩ := oriented' (r:=r) s.big ((world r s.big).rev x)
  have ek := congrArg Place.key e
  have er := congrArg Place.rev e
  have ei := congrArg Place.idx e
  simp only [reflectP] at ek er ei
  rw [k'] at ek;rw [k] at ek er;rw [t'] at er;rw [t] at er
  have w : (orientPath r (raw r n ((world r s.big).rev x).val)).2.2=
      (orientPath r (raw r n x.val)).2.2 := by
    have i1 := indexEq r n _ _ _ m
    have i2 := indexEq r n _ _ _ m'
    change (toIndex r n _ _ _ _).1=(toIndex r n _ _ _ _).1 at ei
    rw [i1,i2] at ei
    rw [ek] at ei m'
    have z1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
    have z2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem m')
    rw [←z1,←z2]
    simp only [ei]
  simp only [place,reflectP,ek,er,w]

/-- One evaluation is one step of the ordered action between two relabellings. -/
theorem evaluated (f : Bool) (x : Part n) :
    evaluate c (board r n h) r f h n x.val=
      some ((s.relabel g).g (s.act f ((s.relabel g).f x))).val := by
  let z := (s.relabel g).f x
  have a : address r n z.val=place c r n x.val := s.relabelSpec g x
  have u := legalAddress r n s.big z
  obtain ⟨y,e,j,b⟩ := safeMove h s.pos _ s.bal.1 f (address r n z.val)
    (by rw [s.bal.2 _ u.1];exact u.2.2)
  rw [s.bal.2 _ j] at b
  obtain ⟨p,m,w,i⟩ := (g _ j).2 _ b
  obtain ⟨t,o,q⟩ := written s.big y.key y.rev j p m
  have d : place c r n t.val=norm y := by
    unfold place;rw [q];dsimp only;rw [i];rfl
  have l : (s.relabel g).f t=s.act f z := by
    apply s.extAddr
    rw [s.relabelSpec g,d,s.actAddr,advanceP,e];rfl
  unfold evaluate
  rw [←a,e]
  dsimp only
  rw [w]
  simp only [Option.map_some,o]
  change some t.val=some ((s.relabel g).g (s.act f z)).val
  rw [←l,(s.relabel g).left]
end Setting

/-- Conjugation of an admissible permutation by a symmetry of the weighted set. -/
def conjugate {X : Type} (S F : Bij X X) : Bij X X where
  f x := S.g (F.f (S.f x))
  g x := S.g (F.g (S.f x))
  left x := by rw [S.right,F.left,S.left]
  right x := by rw [S.right,F.right,S.left]

section
variable {X : Type} {A : World X} {S F : Bij X X}
theorem conjRun (x : X) (i : Nat) :
    Fibre.run (conjugate S F).f x i=S.g (Fibre.run F.f (S.f x) i) := by
  induction i with
  | zero => exact (S.left x).symm
  | succ i ih => rw [ranSucc,ranSucc,ih];simp only [conjugate];rw [S.right]

theorem backWeight (w : ∀ x, A.wt (S.f x)=A.wt x) (x : X) : A.wt (S.g x)=A.wt x := by
  rw [←w,S.right]
theorem conjLaws (w : ∀ x, A.wt (S.f x)=A.wt x) (c : ∀ x, S.f (A.rev x)=A.rev (S.f x))
    (l : Variation.Perm.Laws A h F) : Variation.Perm.Laws A h (conjugate S F) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    change (A.wt (S.g (F.f (S.f x)))-A.wt x)%_=_
    rw [backWeight w,←w x];exact l.step _
  · intro x;rw [conjRun,l.cycle,S.left]
  · intro x
    change S.g (F.f (S.f (A.rev x)))=A.rev (S.g (F.g (S.f x)))
    rw [c,l.flip]
    have t := c (S.g (F.g (S.f x)))
    rw [S.right] at t
    rw [←t,S.left]
theorem conjPeriod (x : X) (i : Nat) :
    Fibre.run (conjugate S F).f x i=x ↔ Fibre.run F.f (S.f x) i=S.f x := by
  rw [conjRun]
  constructor
  · intro e;have t := congrArg S.f e;rwa [S.right] at t
  · intro e;rw [e,S.left]
theorem conjSpread (w : ∀ x, A.wt (S.f x)=A.wt x) (b : Int) :
    Spread A (conjugate S F) b ↔ Spread A F b := by
  constructor
  · intro t x i
    have := t (S.g x) i
    rwa [conjRun,S.right,backWeight w,backWeight w] at this
  · intro t x i
    rw [conjRun,backWeight w,←w x];exact t _ _
theorem conjJumps (w : ∀ x, A.wt (S.f x)=A.wt x) (b : Int) :
    Jumps A (conjugate S F) b ↔ Jumps A F b := by
  constructor
  · intro t x
    have := t (S.g x)
    simp only [conjugate] at this
    rwa [S.right,backWeight w,backWeight w] at this
  · intro t x
    simp only [conjugate]
    rw [backWeight w,←w x];exact t _
theorem conjCost (w : ∀ x, A.wt (S.f x)=A.wt x) : Cost A (conjugate S F)=Cost A F := by
  unfold Cost
  rw [changeVar A.toEnum A.toEnum S (fun x => ((A.wt (F.f x)-A.wt x).natAbs:Int))]
  apply byTerms
  intro x _
  simp only [conjugate]
  rw [backWeight w,w]
end

/-- The same evaluator with its block list in another order is a change of numbering. -/
def shuffle (h : Nat) (k : Key) (l m : List Block) (i : Nat) : Nat :=
  match (findBlock h k l i).1 with
  | some (b,j) => (offsetOf h k b.i b.bent m).1+j
  | none => i

theorem shuffled {k : Key} {l m : List Block} (d : distinct l) (e : distinct m) (p : l.Perm m)
    {i : Nat} (v : i<volume h k l) :
    shuffle h k l m i<volume h k m ∧ shuffle h k m l (shuffle h k l m i)=i ∧
    ∃ b∈l, ∃ j, j<capacity h k b ∧ (findBlock h k l i).1=some (b,j) ∧
      (findBlock h k m (shuffle h k l m i)).1=some (b,j) := by
  obtain ⟨b,u,j,a,t⟩ := found _ _ _ _ v
  have x := p.mem_iff.mp u
  have y := indexed h k m b j e x t
  have z : shuffle h k l m i=(offsetOf h k b.i b.bent m).1+j := by simp only [shuffle,a]
  refine ⟨by rw [z];exact inserted h k m b j x t,?_,b,u,j,t,a,by rw [z];exact y⟩
  rw [z]
  simp only [shuffle,y]
  exact recoverIndex h k l b i j d a

def Coding.reorder (c : Coding) (h : Nat) (l m : List Block) : Coding where
  num k p := shuffle h k l m (c.num k p)
  word k i := c.word k (shuffle h k m l i)

namespace Setting
variable (s : Setting r n h) {c : Coding} (g : c.Valid r n) {l : List Block}
  (p : l.Perm (board r n h))
include s g p
omit s g in
theorem distinctOrder : distinct l := (p.map tag).nodup_iff.mpr (distinctDeck _ _ _)
omit g in
theorem volumeOrder (k : Key) (u : legalKey k) : volume h k l=(fibre r n k.w k.mode).length := by
  rw [←s.bal.2 k u];exact permSum (p.map (capacity h k))

theorem reorderValid : (c.reorder h l (board r n h)).Valid r n := by
  have d := distinctOrder p
  have e := distinctDeck (preload r n).1 n h
  intro k u
  have v := s.volumeOrder p k u
  have w := s.bal.2 k u
  constructor
  · intro q m
    obtain ⟨a,b⟩ := (g k u).1 q m
    obtain ⟨x,y,_⟩ := shuffled (h:=h) (k:=k) d e p (by rw [v];exact a)
    exact ⟨by rw [←w];exact x,by simp only [Coding.reorder];rw [show shuffle h k (board r n h) l (shuffle h k l (board r n h) (c.num k q))=c.num k q from y];exact b⟩
  · intro i a
    obtain ⟨x,y,_⟩ := shuffled (h:=h) (k:=k) e d p.symm (i:=i) (by
      change i<volume h k (board r n h);rw [w];exact a)
    obtain ⟨q,m,t,z⟩ := (g k u).2 _ (by rw [←v];exact x)
    refine ⟨q,m,t,?_⟩
    simp only [Coding.reorder,z];exact y

omit g in
theorem moveOrder (f : Bool) (a : Place) (v : a.idx<volume h a.key l) :
    ∃ y, (move h l f a).1=some y ∧ legalKey y.key ∧ y.idx<volume h y.key l ∧
      (move h (board r n h) f {a with idx:=shuffle h a.key l (board r n h) a.idx}).1=
        some {y with idx:=shuffle h y.key l (board r n h) y.idx} := by
  have d := distinctOrder p
  have e := distinctDeck (preload r n).1 n h
  obtain ⟨_,_,b,m,j,q,x,y⟩ := shuffled d e p v
  have m' : b∈board r n h := p.mem_iff.mp m
  obtain ⟨o,mm⟩ := s.bal.1 b m'
  have t := targetRoom h s.pos b _ _ o (room _ _ _ _ o q)
    (hits h b ((a.key.w:Int)+(if f != a.rev then 1 else -1)))
  change legalKey (target h f a b j).1 ∧ ∃ c, (c=b ∨ c=mirror b) ∧ c.i=(target h f a b j).2.2.1 ∧
    c.bent=b.bent ∧ (target h f a b j).2.2.2<capacity h (target h f a b j).1 c at t
  obtain ⟨k,c',w,i1,i2,z⟩ := t
  have n1 : c'∈board r n h := by rcases w with rfl|rfl <;> assumption
  have n2 : c'∈l := p.mem_iff.mpr n1
  have f1 := indexed h _ l c' _ d n2 z
  have f2 := inserted h _ l c' _ n2 z
  rw [i1,i2] at f1 f2
  refine ⟨(turn h l f a b j).1,by simp [move,x],k,f2,?_⟩
  change (move h (deck (preload r n).1 n h).1 f _).1=_
  have y' : (findBlock h a.key (deck (preload r n).1 n h).1
    (shuffle h a.key l (board r n h) a.idx)).1=some (b,j) := y
  simp only [move,y']
  congr 1
  simp only [turn]
  have t1 : target h f {a with idx:=shuffle h a.key l (board r n h) a.idx} b j=target h f a b j := rfl
  rw [t1]
  congr 1
  simp only [shuffle,f1,i1,i2]
  rfl

theorem evaluateOrder (f : Bool) (x : Part n) :
    evaluate c l r f h n x.val=evaluate (c.reorder h l (board r n h)) (board r n h) r f h n x.val := by
  obtain ⟨a,_,m,_,_⟩ := oriented' (r:=r) s.big x
  have q := ((g _ a).1 _ m).1
  rw [←s.volumeOrder p _ a] at q
  obtain ⟨y,e,_,v,z⟩ := s.moveOrder p f (place c r n x.val) q
  have d := distinctOrder p
  have j := (shuffled d (distinctDeck (preload r n).1 n h) p v).2.1
  unfold evaluate
  rw [e]
  have w : place (c.reorder h l (board r n h)) r n x.val=
    {place c r n x.val with idx:=shuffle h (place c r n x.val).key l (board r n h) (place c r n x.val).idx} := rfl
  rw [w,z]
  simp only [Coding.reorder]
  rw [show shuffle h y.key (board r n h) l (shuffle h y.key l (board r n h) y.idx)=y.idx from j]
end Setting
#print axioms Setting.evaluated
#print axioms Setting.evaluateOrder
end OPAC.Engine
