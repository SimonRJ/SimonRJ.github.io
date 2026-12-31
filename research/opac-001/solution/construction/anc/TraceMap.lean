import TraceWalk
/-! The traced table queries return the signed maps, whenever the table agrees with the signed wires. -/
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct OPAC.Strip
def wireNet (s : Bool) (n : Nat) (h : good s n) (r : Int) : Strip.Net (both s n r) (Direct.tone s r) (deg s) := by
  refine ⟨(labelledMatch s n (r+inc s) h).run,?_⟩
  intro x v
  have e (y : Label) : pureP s n (r+inc s) y ↔ Strip.box (both s n r) (deg s) y := by
    rw [(classEq _ _ _ _).1];exact or_and_right.symm
  have u := (labelledMatch s n (r+inc s) h).spec x ((e x).mpr v)
  exact ⟨(e _).mp u.1,u.2⟩
theorem bothSmall (s : Bool) (n : Nat) (r : Int) : Small (both s n r) := by
  refine ⟨shapes n,?_⟩
  rintro x (v|v) <;> exact shapesSpec v.1 (Nat.le_of_eq v.2.1)
theorem degPos (s : Bool) : 0<deg s := by cases s <;> decide
theorem transport {X : Type} {P Q : X → Prop} {c : X → Int} (e : P=Q) (a : Match P c)
    (w : Match Q c=Match P c) : (Eq.mpr w a).run=a.run := by
  subst Q;rfl
theorem rawSolve (s : Bool) (n : Nat) (h : good s n) (r : Int) :
    (Direct.raw s n h r).run=(solve (wireNet s n h r) (bothSmall s n r) (fun _ v => v) (degPos s)).run := by
  have e : pureP s n (r+inc s)=Strip.box (both s n r) (deg s) := by
    funext x;apply propext;rw [(classEq _ _ _ _).1];exact or_and_right.symm
  let a := labelledMatch s n (r+inc s) h
  let m : Strip.Net (both s n r) (Direct.tone s r) (deg s) :=
    Eq.mpr (congrArg (fun p => Match p (fun x : Label => Direct.tone s r x.1)) e.symm) a
  have u : m.run=(wireNet s n h r).run := transport e a _
  have z : m=wireNet s n h r := by
    generalize m=t at *
    cases t;unfold wireNet at *;simp_all only
  change (solve m (bothSmall s n r) (fun _ v => v) (degPos s)).run=_
  rw [z]
/-- Vertex number x of side r. -/
def At (s : Bool) (n r x : Nat) (v : Shape) := (cls s n r)[x]? = some v
def pairSides (s : Bool) (n r : Nat) (b : Bool) := cls s n (if b then (r+1)%modN s else r)
theorem fiberNext {s : Bool} {n r : Nat} {x : Shape} :
    fiber s n (((r+1)%modN s:Nat):Int) x ↔ fiber s n ((r:Int)+1) x := by
  unfold fiber
  cases s <;> simp [modN,p] <;> omega
theorem sides (s : Bool) (n r k : Nat) (b : r<modN s) (l : ∀ i, i<modN s → (cls s n i).length=k) :
    Sides (both s n r) (Direct.tone s r) k (pairSides s n r) := by
  have q := Nat.mod_lt (r+1) (positive s)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b'; cases b' <;> exact l _ (by assumption)
  · intro b'; exact clsNodup _ _ _
  · intro x m
    have v := (memCls s n r b x).mp m
    have := (classEq s n r (x,0)).2.1 ⟨v,degPos s⟩
    unfold Direct.tone;rw [this];rfl
  · intro x m
    have v := fiberNext.mp ((memCls s n _ q x).mp m)
    have := (classEq s n r (x,0)).2.2 ⟨v,degPos s⟩
    unfold Direct.tone;rw [this];rfl
  · rintro x (v|v)
    · exact .inl ((memCls s n r b x).mpr v)
    · exact .inr ((memCls s n _ q x).mpr (fiberNext.mpr v))
theorem head {s : Bool} {n : Nat} {t : Table} (f : fields s n t=true) :
    t.p=modN s ∧ t.d=deg s ∧ ∀ i, i<modN s → (cls s n i).length=t.k := by
  simp only [fields,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at f
  refine ⟨f.1.1.1.1.1.1,f.1.1.1.1.1.2,fun i l => f.1.1.1.1.2 i (f.1.1.1.1.1.1 ▸ l)⟩
theorem indexAt {s : Bool} {n r x : Nat} {v : Shape} (m : At s n r x v) : (cls s n r).idxOf v=x := by
  obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp m
  rw [←e];exact (clsNodup s n r).idxOf_getElem x l
theorem atIndex {s : Bool} {n r : Nat} {v : Shape} (m : v ∈ cls s n r) : At s n r ((cls s n r).idxOf v) v := by
  unfold At
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m),List.getElem_idxOf]
theorem atLess {s : Bool} {n r x k : Nat} {v : Shape} (l : (cls s n r).length=k) (m : At s n r x v) : x<k := by
  rw [←l];exact (List.getElem?_eq_some_iff.mp m).1
/-- An agreeing table is read correctly from both sides. -/
theorem baseReads {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r<t.p) :
    Reads t (pairSides s n r) (base t r) (wireNet s n h r) := by
  obtain ⟨hp,hd,len⟩ := head g.1
  have br : r<modN s := hp ▸ b
  have q := Nat.mod_lt (r+1) (positive s)
  intro side x i v l m _ _
  cases side with
  | false =>
    have mv := List.mem_of_getElem? m
    have w := wireSpec s n h r br v i mv l
    have a := (g.2.2 r b v mv i (hd ▸ l)).1
    simp only [encode] at a
    rw [indexAt (show At s n r x v from m),hd,hp] at a
    exact ⟨_,_,_,a,atLess (len _ q) (atIndex w.1),w.2.1,atIndex w.1,rfl⟩
  | true =>
    -- walk the wire backwards: v is the end of a wire that starts on side r
    have mv : v ∈ cls s n ((r+1)%modN s) := List.mem_of_getElem? m
    have fv := fiberNext.mp ((memCls s n _ q v).mp mv)
    have c := classEq s n r
    have sp := (labelledMatch s n (r+inc s) h).spec (v,i) ((c _).1.mpr (.inr ⟨fv,l⟩))
    generalize hy : (labelledMatch s n (r+inc s) h).run (v,i)=y at sp
    obtain ⟨u,e,ne⟩ := sp
    have side : onSide s n r y := by
      rcases (c y).1.mp u with z|z
      · exact z
      · rw [(c y).2.2 z,(c (v,i)).2.2 ⟨fv,l⟩] at ne;exact (ne rfl).elim
    have my : y.1 ∈ cls s n r := (memCls s n r br _).mpr side.1
    have a := (g.2.2 r b y.1 my y.2 (by rw [hd];exact side.2)).2
    have back : signedWire s n h r (y.1,y.2)=(v,i) := e
    rw [back] at a
    simp only [encode] at a
    rw [hp,indexAt (show At s n ((r+1)%modN s) x v from m),hd] at a
    exact ⟨_,_,_,a,atLess (len _ br) (atIndex my),side.2,atIndex my,hy⟩
/-- A finished query, forwards or backwards, is one application of the signed transfer. -/
theorem queryMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r<t.p)
    (side : Bool) {x : Nat} {v : Shape} (m : (pairSides s n r side)[x]? = some v)
    (ok : (query t r side x 6).1.ok=true) :
    (query t r side x 6).1.out<t.k ∧
    (pairSides s n r !side)[(query t r side x 6).1.out]? = some ((Direct.raw s n h r).run v) := by
  obtain ⟨hp,hd,len⟩ := head g.1
  have br : r<modN s := hp ▸ b
  have S := sides s n r t.k br len
  have pv : both s n r v := by
    have mv := List.mem_of_getElem? m
    cases side
    · exact .inl ((memCls s n r br v).mp mv)
    · exact .inr (fiberNext.mp ((memCls s n _ (Nat.mod_lt _ (positive s)) v).mp mv))
  rw [rawSolve]
  exact queryReads (bothSmall s n r) (degPos s) hd r 6 (Nat.le_refl 6) (wireNet s n h r) (fun _ v => v)
    S (baseReads g b) m pv ok
theorem forwardMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r+1<modN s)
    {x : Nat} {v : Shape} (m : At s n r x v) (ok : (query t r false x 6).1.ok=true) :
    At s n (r+1) (query t r false x 6).1.out ((Direct.raw s n h r).run v) := by
  have q := (queryMap g (r:=r) (by rw [(head g.1).1];omega) false m ok).2
  have e : pairSides s n r (!false)=cls s n (r+1) := by
    unfold pairSides;rw [Bool.not_false,ite_eq_left rfl,Nat.mod_eq_of_lt b]
  rwa [e] at q
theorem backwardMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r+1<modN s)
    {x : Nat} {v : Shape} (m : At s n (r+1) x v) (ok : (query t r true x 6).1.ok=true) :
    At s n r (query t r true x 6).1.out ((Direct.raw s n h r).run v) := by
  have e : pairSides s n r true=cls s n (r+1) := by
    unfold pairSides;rw [ite_eq_left rfl,Nat.mod_eq_of_lt b]
  exact (queryMap g (r:=r) (by rw [(head g.1).1];omega) true (by rw [e];exact m) ok).2
theorem reflectMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r<modN s)
    {u : Trace} {v : Shape} (m : At s n r u.out v) :
    At s n ((modN s-r)%modN s) (reflect t r u).out (conjugate v) := by
  obtain ⟨hp,_,len⟩ := head g.1
  have a := g.2.1
  simp only [mirrors,List.all_eq_true,List.mem_range,beq_iff_eq] at a
  have q := a r (hp ▸ b) u.out (atLess (len r b) m)
  rw [hp,show (cls s n r)[u.out]? = some v from m] at q
  exact q
theorem adjGo (s : Bool) (n : Nat) (h : good s n) (r : Int) (x : Fiber s n r) :
    ((Direct.adj s n h r).go x).val=(Direct.raw s n h r).run x.val := rfl
theorem adjUndo (s : Bool) (n : Nat) (h : good s n) (r : Int) (x : Fiber s n (r+1)) :
    ((Direct.adj s n h r).undo x).val=(Direct.raw s n h r).run x.val := rfl
theorem ascendMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) (u : Trace) (a : Seed s n)
    (m : At s n 0 u.out a.val) (i : Nat) (b : i<modN s) (ok : (ascend t u i).ok=true) :
    u.ok=true ∧ At s n i (ascend t u i).out ((ladder s n h i).go a).val := by
  induction i with
  | zero => exact ⟨ok,m⟩
  | succ i ih =>
    simp only [ascend] at ok ⊢
    obtain ⟨o1,o2⟩ := uniteOk.mp ok
    obtain ⟨o,q⟩ := ih (by omega) o1
    exact ⟨o,forwardMap g b q o2⟩
theorem descendOk {t : Table} (i : Nat) (u : Trace) (ok : (descend t i u).ok=true) : u.ok=true := by
  induction i generalizing u with
  | zero => exact ok
  | succ i ih => exact (uniteOk.mp (ih _ ok)).1
theorem descendMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) (i : Nat) (b : i<modN s)
    (u : Trace) (w : Fiber s n i) (m : At s n i u.out w.val) (ok : (descend t i u).ok=true) :
    At s n 0 (descend t i u).out ((ladder s n h i).undo w).val := by
  induction i generalizing u with
  | zero => exact m
  | succ i ih =>
    simp only [descend] at ok ⊢
    have o := (uniteOk.mp (descendOk _ _ ok)).2
    exact ih (by omega) _ ((Direct.adj s n h i).undo w) (backwardMap g b m o) ok
def toSeed (t : Table) (r : Nat) (a : Trace) :=
  let b := descend t (min r (t.p-r)) (if 2*r>t.p then reflect t r a else a)
  if 2*r>t.p then reflect t 0 b else b
def fromSeed (t : Table) (r : Nat) (c : Trace) :=
  let d := ascend t (if 2*r>t.p then reflect t 0 c else c) (min r (t.p-r))
  if 2*r>t.p then reflect t (t.p-r) d else d
theorem turnSplit (t : Table) (r x : Nat) :
    turn t r x=fromSeed t (next t r) (toSeed t r ⟨x,one (r*t.k+x),true⟩) := rfl
theorem reflectOk {t : Table} {r : Nat} {u : Trace} (ok : (reflect t r u).ok=true) : u.ok=true :=
  (uniteOk.mp ok).1
theorem oddModulus (s : Bool) (r : Nat) : 2*r≠modN s := by cases s <;> simp [modN] <;> omega
theorem toSeedMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r<modN s)
    (a : Trace) (w : Fiber s n r) (m : At s n r a.out w.val) (ok : (toSeed t r a).ok=true) :
    At s n 0 (toSeed t r a).out ((route s n h r).undo w).val := by
  have hp := (head g.1).1
  have o := oddModulus s r
  unfold toSeed at ok ⊢
  rw [hp] at ok ⊢
  by_cases c : 2*r>modN s
  · simp only [ite_eq_left c,Nat.min_eq_right (show modN s-r≤r by omega)] at ok ⊢
    have q := reflectMap g b m
    rw [Nat.mod_eq_of_lt (show modN s-r<modN s by omega)] at q
    have k : (modN s-r)<modN s := by omega
    rw [route,dite_eq_left ⟨b,c⟩]
    have z := descendMap g (modN s-r) k (reflect t r a) (mirrorF (r:Int) ((modN s-r:Nat):Int) (by
      rw [←modCast,show (r:Int)+(modN s-r:Nat)=modN s by omega,Int.emod_self]) w) q (reflectOk ok)
    have y := reflectMap g (positive s) z
    rw [Nat.sub_zero,Nat.mod_self] at y
    exact y
  · simp only [ite_eq_right c,Nat.min_eq_left (show r≤modN s-r by omega)] at ok ⊢
    rw [route,dite_eq_right (fun e => c e.2)]
    exact descendMap g r b a w m ok
theorem fromSeedMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) {r : Nat} (b : r<modN s)
    (c : Trace) (a : Seed s n) (m : At s n 0 c.out a.val) (ok : (fromSeed t r c).ok=true) :
    c.ok=true ∧ At s n r (fromSeed t r c).out ((route s n h r).go a).val := by
  have hp := (head g.1).1
  have o := oddModulus s r
  unfold fromSeed at ok ⊢
  rw [hp] at ok ⊢
  by_cases e : 2*r>modN s
  · simp only [ite_eq_left e,Nat.min_eq_right (show modN s-r≤r by omega)] at ok ⊢
    have k : (modN s-r)<modN s := by omega
    have q := reflectMap g (positive s) m
    rw [Nat.sub_zero,Nat.mod_self] at q
    obtain ⟨u,z⟩ := ascendMap g (reflect t 0 c) ((J s n).go a) q (modN s-r) k (reflectOk ok)
    have y := reflectMap g k z
    rw [show modN s-(modN s-r)=r by omega,Nat.mod_eq_of_lt b] at y
    rw [route,dite_eq_left ⟨b,e⟩]
    exact ⟨reflectOk u,y⟩
  · simp only [ite_eq_right e,Nat.min_eq_left (show r≤modN s-r by omega)] at ok ⊢
    rw [route,dite_eq_right (fun z => e z.2)]
    exact ascendMap g c a m r b ok
/-- A finished trace of one full turn returns the signed successor. -/
theorem turnMap {s : Bool} {n : Nat} {h : good s n} {t : Table} (g : Agrees s n h t) (y : Part n) {r x : Nat}
    (e : res s y=r) (m : At s n r x y.val) (ok : (turn t r x).ok=true) :
    At s n ((r+1)%modN s) (turn t r x).out (((system s n h).turn y).val) := by
  subst e
  have hp := (head g.1).1
  have b := (Direct.bound s y).1
  rw [turnSplit] at ok ⊢
  unfold next at ok ⊢
  rw [hp] at ok ⊢
  have nb := Nat.mod_lt (res s y+1) (positive s)
  -- the seed is found first; its trace is finished because the whole trace is
  have okS : (toSeed t (res s y) ⟨x,one (res s y*t.k+x),true⟩).ok=true := by
    unfold fromSeed at ok
    have up (u : Trace) (i : Nat) (w : (ascend t u i).ok=true) : u.ok=true := by
      induction i with
      | zero => exact w
      | succ i ih => exact ih (uniteOk.mp w).1
    simp only at ok
    split at ok
    · exact reflectOk (up _ _ (reflectOk ok))
    · exact up _ _ ok
  have a := toSeedMap g b ⟨x,one (res s y*t.k+x),true⟩ (classify s y) m okS
  exact (fromSeedMap g nb _ _ a ok).2
/-- What one entry of the access logs counts: the shapes of the input class met by a finished trace. -/
theorem sampleOk {t : Table} {r i x : Nat} (small : sample t r i x<65535) :
    (if i=2 then turn t r x else (query t r (decide (i=1)) x 6).1).ok=true := by
  unfold sample count at small
  by_cases e : i=2
  · simp only [ite_eq_left e] at small ⊢
    split at small
    · assumption
    · omega
  · simp only [ite_eq_right e] at small ⊢
    split at small
    · assumption
    · omega
#print axioms queryMap
#print axioms turnMap
#print axioms sampleOk
end Logged
