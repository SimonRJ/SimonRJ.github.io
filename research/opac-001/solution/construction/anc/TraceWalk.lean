import WireIndex
/-! Partial correctness of the traced table walk, for any labelled matching.
If a traced run ends with `ok=true`, its output is the output of the corresponding step of `Strip.solve`.
The field `seen` never influences `out`. -/
namespace Logged
open OPAC OPAC.Strip
variable {X : Type} [DecidableEq X] {P : X → Prop} [DecidablePred P] {c : X → Int} {d : Nat}
/-- Following a wire, jumping across each matched vertex that it meets. -/
inductive Leads (a : Strip.Net P c d) : X × Nat → X × Nat → Prop where
| stop (z) (e : ¬hit a (a.run z).1) : Leads a z (a.run z)
| go (z y) (e : hit a (a.run z).1) (t : Leads a (out a (a.run z).1,(a.run z).2) y) : Leads a z y
def jump (a : Strip.Net P c d) (z : X × Nat) := if box (rest a) d z then z else (out a z.1,z.2)
theorem followLeads (a : Strip.Net P c d) (h : 0<d) {z y : X × Nat} (w : Leads a z y)
    (p : box P d z) (v : Acc (Follows a.run (jump a)) z) : follow a.run (jump a) z v=y := by
  induction w with
  | stop z e =>
    have s := (a.spec z p).1
    have j : jump a (a.run z)=a.run z := ite_eq_left ⟨⟨s.1,e⟩,s.2⟩
    rw [recursion,dite_eq_left j]
  | go z y e t ih =>
    have s := (a.spec z p).1
    have q := pair a h _ s.1 e
    have j : jump a (a.run z)=(out a (a.run z).1,(a.run z).2) :=
      ite_eq_right (fun g => g.1.2 e)
    have ne : jump a (a.run z)≠a.run z := by
      intro g
      rw [j] at g
      have g' : out a (a.run z).1=(a.run z).1 := by
        have := congrArg Prod.fst g
        exact this
      exact q.2.2.2 (by rw [g'])
    rw [recursion,dite_eq_right ne]
    have go (u) (eu : u=(out a (a.run z).1,(a.run z).2)) (v' : Acc (Follows a.run (jump a)) u) :
        follow a.run (jump a) u v'=y := by
      subst u;exact ih ⟨q.1,s.2⟩ v'
    exact go _ j _
theorem shrinkLeads (a : Strip.Net P c d) (h : 0<d) (fin : Small P) {z y : X × Nat}
    (w : Leads a z y) (p : box (rest a) d z) : (shrink a h fin).run z=y := by
  have q : box P d z := ⟨p.1.1,p.2⟩
  have j : jump a z=z := ite_eq_left p
  have u : ∃ v, (shrink a h fin).run z=follow a.run (jump a) z v := by
    unfold shrink removeMatched congrMatch matchSplice
    cases a
    exact ⟨_,dite_eq_left ⟨q,j⟩⟩
  obtain ⟨v,e⟩ := u
  rw [e];exact followLeads a h w q v
/-- The two sides of a table: even colour in front, odd colour behind. -/
structure Sides (P : X → Prop) (c : X → Int) (k : Nat) (V : Bool → List X) : Prop where
  len : ∀ b, (V b).length=k
  nd : ∀ b, (V b).Nodup
  even : ∀ x ∈ V false, c x%2=0
  odd : ∀ x ∈ V true, c x%2=1
  mem : ∀ x, P x → x ∈ V false ∨ x ∈ V true
/-- `f` reads the matching `a` on the vertices listed by V: every finished answer is right. -/
def Reads (t : Table) (V : Bool → List X) (f : Net) (a : Strip.Net P c d) : Prop :=
  ∀ b x i v, i<d → (V b)[x]? = some v → P v → (f b (x*d+i)).ok=true →
    ∃ y j w, (f b (x*d+i)).out=y*d+j ∧ y<t.k ∧ j<d ∧ (V !b)[y]? = some w ∧ a.run (v,i)=(w,j)
def Finds (t : Table) (V : Bool → List X) (a : Strip.Net P c d) (b : Bool) (v : X) (u : Trace) : Prop :=
  (u.out=t.k ∧ ¬hit a v) ∨ (u.out<t.k ∧ hit a v ∧ (V !b)[u.out]? = some (out a v))
theorem uniteOut (x y : Trace) : (unite x y).out=y.out := rfl
theorem uniteOk {x y : Trace} : (unite x y).ok=true ↔ x.ok=true ∧ y.ok=true := by simp [unite]
theorem split {d y j : Nat} (h : j<d) : (y*d+j)/d=y ∧ (y*d+j)%d=j := by
  have p : 0<d := by omega
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_div p,Nat.div_eq_of_lt h,Nat.add_zero],by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h]⟩
omit [DecidableEq X] [DecidablePred P] in
theorem portEven (a : Strip.Net P c d) {v : X} (e : c v%2=0) : port a v=0 := ite_eq_left e
omit [DecidableEq X] [DecidablePred P] in
/-- The first port whose wire ends at port zero. -/
theorem portFirst (a : Strip.Net P c d) {v : X} (e : c v%2=1) {i : Nat} (l : i<d)
    (z : (a.run (v,i)).2=0) (before : ∀ j, j<i → (a.run (v,j)).2≠0) : port a v=i := by
  have ne : ¬c v%2=0 := by omega
  unfold port
  rw [ite_eq_right ne]
  have f : (List.range d).find? (fun i => (a.run (v,i)).2==0)=some i := by
    rw [List.find?_range_eq_some]
    exact ⟨by simp [z],List.mem_range.mpr l,fun j b => by simpa using before j b⟩
  rw [f];rfl
omit [DecidableEq X] [DecidablePred P] in
theorem portNone (a : Strip.Net P c d) {v : X} (e : c v%2=1)
    (z : ∀ i, i<d → (a.run (v,i)).2≠0) : port a v=0 := by
  have ne : ¬c v%2=0 := by omega
  unfold port
  rw [ite_eq_right ne]
  have f : (List.range d).find? (fun i => (a.run (v,i)).2==0)=none := by
    rw [List.find?_eq_none]
    intro i m;simpa using z i (List.mem_range.mp m)
  rw [f];rfl
section
variable {t : Table} {V : Bool → List X} {f : Net} {a : Strip.Net P c d}
omit [DecidableEq X] [DecidablePred P] in
theorem Sides.color (s : Sides P c t.k V) {b : Bool} {x : Nat} {v : X} (m : (V b)[x]? = some v) :
    c v%2=if b then 1 else 0 := by
  have := List.mem_of_getElem? m
  cases b
  · exact s.even _ this
  · exact s.odd _ this
omit [DecidableEq X] [DecidablePred P] in
theorem probeFinds (s : Sides P c t.k V) (hd : t.d=d) (h : 0<d) (r : Reads t V f a) {x : Nat} {v : X}
    (m : (V true)[x]? = some v) (p : P v) (n : Nat) (l : n≤d)
    (before : ∀ j, j<d-n → (a.run (v,j)).2≠0) (ok : (probe t f x n).ok=true) :
    Finds t V a true v (probe t f x n) := by
  have cv := s.color m
  induction n with
  | zero =>
    left
    refine ⟨rfl,?_⟩
    have pz := portNone a cv (fun i u => before i (by omega))
    intro e
    unfold hit at e
    have q := (a.spec (v,0) ⟨p,h⟩)
    have ev : c (out a v)%2=0 := by
      have g := q.2.2
      have : (a.run (v,0)).1=out a v := by unfold out;rw [pz]
      rw [this] at g
      simp only at g;rw [cv] at g
      simp at g;omega
    rw [pz,portEven a ev] at e
    exact before 0 (by omega) e
  | succ n ih =>
    have li : d-(n+1)<d := by omega
    simp only [probe,hd] at ok ⊢
    have okf : (f true (x*d+(d-(n+1)))).ok=true := by
      split at ok
      · exact ok
      · exact (uniteOk.mp ok).1
    obtain ⟨y,j,w,e,ly,lj,mw,ra⟩ := r true x _ v li m p okf
    have sp := split (y:=y) lj
    by_cases z : j=0
    · subst j
      rw [ite_eq_left (by rw [e,sp.2])]
      right
      have pf : port a v=d-(n+1) := portFirst a cv li (by rw [ra]) (fun j b => before j b)
      have oe : out a v=w := by unfold out;rw [pf,ra]
      have cw := s.color mw
      refine ⟨by change _/d<_;rw [e,sp.1];exact ly,?_,?_⟩
      · unfold hit;rw [oe,pf,ra,portEven a (by simpa using cw)]
      · change (V !true)[_/d]? = _
        rw [e,sp.1,mw,oe]
    · rw [ite_eq_right (by rw [e,sp.2];exact z)] at ok ⊢
      have q := ih (by omega) (fun j b => by
        by_cases g : j<d-(n+1)
        · exact before j g
        · rw [show j=d-(n+1) by omega,ra];exact z) (uniteOk.mp ok).2
      exact q
omit [DecidableEq X] [DecidablePred P] in
theorem partnerFinds (s : Sides P c t.k V) (hd : t.d=d) (h : 0<d) (r : Reads t V f a) {b : Bool} {x : Nat}
    {v : X} (m : (V b)[x]? = some v) (p : P v) (ok : (partner t f b x).ok=true) :
    Finds t V a b v (partner t f b x) := by
  cases b with
  | true =>
    simp only [partner,ite_true,hd] at ok ⊢
    exact probeFinds s hd h r m p d (Nat.le_refl d) (by omega) ok
  | false =>
    simp only [partner,Bool.false_eq_true,ite_false,hd] at ok ⊢
    obtain ⟨o1,o2⟩ := uniteOk.mp ok
    have o3 : (f false (x*d+0)).ok=true := o1
    obtain ⟨y,j,w,e,ly,lj,mw,ra⟩ := r false x 0 v h m p o3
    have sp := split (y:=y) lj
    rw [Nat.add_zero] at e
    rw [e,sp.1] at o2 ⊢
    have cv := s.color m
    have pz : port a v=0 := portEven a (by simpa using cv)
    have ov : out a v=w := by unfold out;rw [pz,ra]
    have pw : P w := by have := (a.spec (v,0) ⟨p,h⟩).1.1;rw [ra] at this;exact this
    have back : a.run (w,j)=(v,0) := by have := (a.spec (v,0) ⟨p,h⟩).2.1;rw [ra] at this;exact this
    have lx : x<t.k := by rw [←s.len false];exact (List.getElem?_eq_some_iff.mp m).1
    have q := probeFinds s hd h r mw pw d (Nat.le_refl d) (by omega) o2
    unfold Finds
    simp only [uniteOut]
    rcases q with ⟨o,nh⟩|⟨o,hw,mo⟩
    · left
      rw [ite_eq_right (by omega)]
      exact ⟨rfl,fun hv => nh (by have := (pair a h v p hv).2.1;rwa [ov] at this)⟩
    · by_cases g : (probe t f y d).out=x
      · right
        rw [ite_eq_left g]
        rw [g] at mo
        have o' : out a w=v := (Option.some.inj (m.symm.trans mo)).symm
        have := (pair a h w pw hw).2.1
        rw [o'] at this
        exact ⟨ly,this,by rw [ov];exact mw⟩
      · left
        rw [ite_eq_right g]
        refine ⟨rfl,fun hv => g ?_⟩
        have e1 := (pair a h v p hv).2.2.1
        rw [ov] at e1
        rw [e1] at mo
        exact (List.Nodup.getElem?_inj (by rw [s.len];exact o) (s.nd false)).mp (mo.trans m.symm)
omit [DecidableEq X] [DecidablePred P] in
theorem skipLeads (s : Sides P c t.k V) (hd : t.d=d) (h : 0<d) (r : Reads t V f a) (n : Nat) (b : Bool)
    (x i : Nat) (v : X) (l : i<d) (m : (V b)[x]? = some v) (p : P v)
    (ok : (skip t f b n (x*d+i)).ok=true) :
    ∃ y j w, (skip t f b n (x*d+i)).out=y*d+j ∧ y<t.k ∧ j<d ∧ (V !b)[y]? = some w ∧
      rest a w ∧ Leads a (v,i) (w,j) := by
  induction n generalizing x i v with
  | zero => exact absurd ok (by simp [skip])
  | succ n ih =>
    simp only [skip,hd] at ok ⊢
    generalize hu : f b (x*d+i)=u at ok ⊢
    generalize hq : partner t f (!b) (u.out/d)=q at ok ⊢
    have oku : u.ok=true := by
      split at ok
      · exact (uniteOk.mp ok).2
      · exact (uniteOk.mp (uniteOk.mp ok).1).1
    have okq : q.ok=true := by
      split at ok
      · exact (uniteOk.mp ok).1
      · exact (uniteOk.mp (uniteOk.mp ok).1).2
    obtain ⟨y,j,w,e,ly,lj,mw,ra⟩ := r b x i v l m p (by rw [hu];exact oku)
    rw [hu] at e
    have sp := split (y:=y) lj
    have pw : P w := by have := (a.spec (v,i) ⟨p,l⟩).1.1;rw [ra] at this;exact this
    rw [e,sp.1] at hq
    have fq := partnerFinds s hd h r mw pw (by rw [hq];exact okq)
    rw [hq] at fq
    rcases fq with ⟨o,nh⟩|⟨o,hw,mo⟩
    · rw [ite_eq_left o] at ok ⊢
      refine ⟨y,j,w,e,ly,lj,mw,⟨pw,nh⟩,?_⟩
      rw [←ra];exact .stop _ (by rw [ra];exact nh)
    · rw [ite_eq_right (by omega)] at ok ⊢
      rw [e,sp.2] at ok ⊢
      rw [Bool.not_not] at mo
      have pn := (pair a h w pw hw).1
      obtain ⟨y',j',w',e',ly',lj',mw',rw',le⟩ := ih q.out j (out a w) lj mo pn (uniteOk.mp ok).2
      refine ⟨y',j',w',e',ly',lj',mw',rw',.go _ _ (by rw [ra];exact hw) (by rw [ra];exact le)⟩
theorem skipReads (s : Sides P c t.k V) (hd : t.d=d) (h : 0<d) (fin : Small P) (r : Reads t V f a) (n : Nat) :
    Reads t V (fun b z => skip t f b n z) (shrink a h fin) := by
  intro b x i v l m p ok
  obtain ⟨y,j,w,e,ly,lj,mw,_,le⟩ := skipLeads s hd h r n b x i v l m p.1 ok
  exact ⟨y,j,w,e,ly,lj,mw,shrinkLeads a h fin le ⟨p,l⟩⟩
omit [DecidableEq X] [DecidablePred P] in
theorem Sides.rest (s : Sides P c t.k V) (a : Strip.Net P c d) : Sides (rest a) c t.k V :=
  ⟨s.len,s.nd,s.even,s.odd,fun x p => s.mem x p.1⟩
end
/-- A finished query returns the partner chosen by `Strip.solve`, on whichever side it starts. -/
theorem queryReads {Q : X → Prop} (fin : Small Q) {t : Table} {V : Bool → List X} (h : 0<d) (hd : t.d=d) (r : Nat)
    (j : Nat) (l : j≤6) :
    ∀ {P : X → Prop} [DecidablePred P] (a : Strip.Net P c d) (sub : ∀ x, P x → Q x)
      (_ : Sides P c t.k V) (_ : Reads t V (level t r (6-j)) a)
      {b : Bool} {x : Nat} {v : X}, (V b)[x]? = some v → P v → (query t r b x j).1.ok=true →
      (query t r b x j).1.out<t.k ∧
      (V !b)[(query t r b x j).1.out]? = some ((solve a fin sub h).run v) := by
  induction j with
  | zero => intro P _ a sub s rd b x v m p ok;simp [query] at ok
  | succ j ih =>
    intro P _ a sub s rd b x v m p ok
    simp only [query] at ok ⊢
    generalize hu : partner t (level t r (6-(j+1))) b x=u at ok ⊢
    have oku : u.ok=true := by
      split at ok
      · exact ok
      · exact (uniteOk.mp ok).1
    have fu := partnerFinds s hd h rd m p (by rw [hu];exact oku)
    rw [hu] at fu
    rw [solve.eq_1]
    simp only [Strip.combine]
    rcases fu with ⟨o,nh⟩|⟨o,hv,mo⟩
    · rw [ite_eq_right (by omega)] at ok ⊢
      rw [ite_eq_right nh,dite_eq_left p]
      have next : Reads t V (level t r (6-j)) (shrink a h (fin.sub sub)) := by
        rw [show 6-j=(6-(j+1))+1 by omega]
        exact skipReads s hd h _ rd _
      exact ih (by omega) (shrink a h (fin.sub sub)) (fun x g => sub x g.1) (s.rest a) next m ⟨p,nh⟩
        (uniteOk.mp ok).2
    · rw [ite_eq_left o] at ok ⊢
      rw [ite_eq_left hv]
      exact ⟨o,mo⟩
#print axioms queryReads
end Logged
