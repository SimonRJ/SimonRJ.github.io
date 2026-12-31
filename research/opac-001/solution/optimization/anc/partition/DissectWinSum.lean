import DissectWinLattice

/-! Finite sums implementing Winquist's change of variables. -/
namespace OPAC.Crank.Op.Win
noncomputable section
open Dissect (sigma total totalSub totalBy totalPerm zeroTotal dropZero)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem exchange {α β : Type} (l : List α) (r : List β) (dl : l.Nodup) (dr : r.Nodup)
    (f : α → Int) (g : β → Int) (u : α → β) (v : β → α)
    (h : ∀ x, f x≠0 → u x∈r ∧ v (u x)=x ∧ g (u x)=f x)
    (j : ∀ y, g y≠0 → v y∈l ∧ u (v y)=y ∧ f (v y)=g y) :
    total l f=total r g := by
  let m := l.filter (fun x => decide (f x≠0))
  let n := r.filter (fun y => decide (g y≠0))
  have sep : (m.map u).Nodup := by
    apply List.Pairwise.map _ (R:=fun a b => u a ≠ u b) (fun _ _ t => t)
    refine List.Pairwise.imp_of_mem ?_ (show m.Nodup from dl.filter _)
    intro x y hx hy ne eq
    simp only [m,List.mem_filter,decide_eq_true_eq] at hx hy
    apply ne;rw [←(h x hx.2).2.1,←(h y hy.2).2.1,eq]
  have p : (m.map u).Perm n := by
    apply (List.perm_ext_iff_of_nodup sep (show n.Nodup from dr.filter _)).mpr
    intro y
    simp only [m,n,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨x,⟨_,w⟩,rfl⟩;obtain ⟨a,_,e⟩ := h x w;exact ⟨a,e ▸ w⟩
    · rintro ⟨_,w⟩;obtain ⟨a,b,e⟩ := j y w;exact ⟨v y,⟨a,e ▸ w⟩,b⟩
  rw [dropZero _ (fun x => decide (f x≠0)) _ (by simp),
      dropZero _ (fun y => decide (g y≠0)) _ (by simp)]
  refine Eq.trans ?_ (totalPerm p g)
  unfold total;rw [List.map_map];apply totalBy
  intro x hx
  simp only [List.mem_filter,decide_eq_true_eq] at hx
  exact (h x hx.2).2.2.symm

def cube (k : Nat) := rect (idx k) (rect (idx k) (rect (idx k) (idx k)))
def charges (k : Nat) := Pick.unique ((cube k).map (fun t => (X t,Y t)))
def shape (k : Nat) := rect (idx k) (rect (idx k) (charges k))
theorem cubeND (k : Nat) : (cube k).Nodup :=
  rectND (idxND _) (rectND (idxND _) (rectND (idxND _) (idxND _)))
theorem shapeND (k : Nat) : (shape k).Nodup :=
  rectND (idxND _) (rectND (idxND _) (Pick.noRepeat _))

theorem cubeMem {t : V} {k : Nat} (h : cost t≤k) : t∈cube k := by
  have a := bnd t.1;have b := bnd t.2.1
  have c := bnd t.2.2.1;have d := bnd t.2.2.2
  unfold cost at h
  rw [show t=(t.1,t.2.1,t.2.2.1,t.2.2.2) from rfl,cube,rectMem,rectMem,rectMem]
  exact ⟨idxMem (by omega),idxMem (by omega),idxMem (by omega),idxMem (by omega)⟩

theorem chargesMem {x y : Int} {k : Nat} (h : good x y) (v : q x y≤k) :
    (x,y) ∈ charges k := by
  obtain ⟨a,b,_⟩ := pushSpec 0 0 x y h
  unfold charges; rw [show ∀ (l : List P) (a : P), a ∈ Pick.unique l ↔ a ∈ l by simp]
  exact List.mem_map.mpr ⟨_,cubeMem v,Prod.ext a b⟩

def left (n i : Int) (t : V) :=
  sigma (size t)*root 11 (n-cost t) (i-5*X t-2*Y t)
def keep (n i : Int) (t : V) := if allowed t then left n i t else 0
def term (n i : Int) (z : P) :=
  if good z.1 z.2 then s z.1 z.2 * root 11 (n-q z.1 z.2) (i-5*z.1-2*z.2) else 0
def reduced (k : Nat) : S := fun n i => total (charges k) (term n i)
def right (n i : Int) (z : V) :=
  sigma z.1*(sigma z.2.1*term (n-Franklin.pentWeight z.1-Franklin.pentWeight z.2.1) i z.2.2)

theorem leftCost (n i : Int) (t : V) (h : left n i t≠0) : cost t=n := by
  by_cases a : cost t=n
  · exact a
  simp [left,rootOff 11 _ (show n-cost t≠0 by omega)] at h

theorem termSpec (n i : Int) (z : P) (h : term n i z ≠0) : good z.1 z.2 ∧ q z.1 z.2=n := by
  have hx : good z.1 z.2 := by unfold term at h;grind
  refine ⟨hx,?_⟩
  by_cases e : q z.1 z.2=n
  · exact e
  simp [term,rootOff 11 _ (show n-q z.1 z.2≠0 by omega)] at h

theorem reducedLow (k : Nat) : low (reduced k) := by
  intro n hn i
  apply zeroTotal
  intro z _
  by_cases h : term n i z=0
  · exact h
  have e := (termSpec n i z h).2
  have t : 0≤q z.1 z.2 := costNN _
  omega

theorem remove (k : Nat) (n i : Int) (le : n≤k) :
    total (cube k) (left n i)=total (cube k) (keep n i) := by
  apply Int.sub_eq_zero.mp
  rw [totalSub];apply signedCancel _ (cubeND _) _ flip
  intro t _ h
  have g : ¬allowed t := by intro a;simp [keep,a] at h
  have v : left n i t≠0 := by simpa [keep,g] using h
  have u := leftCost n i t v
  obtain ⟨x,y,b,r,w,z⟩ := flipSpec t g
  exact ⟨cubeMem (by omega),r,by simp [keep,b,g,left,x,y,w,z,Int.neg_mul]⟩

def encode (t : V) : V := (A t,B t,X t,Y t)
def decode (z : V) := push z.1 z.2.1 z.2.2.1 z.2.2.2

theorem weight (n i a b x y : Int) (h : good x y) :
    keep n i (push a b x y)=right n i (a,b,x,y) := by
  obtain ⟨p,r,_⟩ := pushSpec a b x y h
  simp only [keep,allowed,p,r,ite_eq_left h,left,signPush _ _ _ _ h,costPush _ _ _ _ h,
    right,term,Int.mul_assoc]
  rw [show n-(Franklin.pentWeight a+Franklin.pentWeight b+q x y)=
    n-Franklin.pentWeight a-Franklin.pentWeight b-q x y by omega]

theorem transform (k : Nat) (n i : Int) (le : n≤k) :
    total (cube k) (keep n i)=total (shape k) (right n i) := by
  apply exchange _ _ (cubeND _) (shapeND _) _ _ encode decode
  · intro t ht
    have g : allowed t := by unfold keep at ht;grind
    have h : good (X t) (Y t) := g
    have e := leftCost _ _ _ (show left n i t≠0 by simpa [keep,g] using ht)
    have v := costPush (A t) (B t) _ _ h
    rw [toPush _ g,e] at v
    have x := pentNN (A t);have y := pentNN (B t)
    have qn : 0≤q (X t) (Y t) := costNN _
    refine ⟨?_,toPush _ g,?_⟩
    · rw [shape,encode,rectMem,rectMem]
      exact ⟨idxMem (by omega),idxMem (by omega),chargesMem h (by omega)⟩
    · rw [encode,←weight _ _ _ _ _ _ h,toPush _ g]
  · rintro ⟨a,b,x,y⟩ ht
    have e : term (n-Franklin.pentWeight a-Franklin.pentWeight b) i (x,y)≠0 := by
      intro h;simp [right,h] at ht
    obtain ⟨h,w⟩ := termSpec _ _ _ e
    change good x y at h
    change q x y=n-Franklin.pentWeight a-Franklin.pentWeight b at w
    obtain ⟨p,r,_⟩ := pushSpec a b x y h
    obtain ⟨u,v⟩ := fromPush a b x y h
    refine ⟨cubeMem ?_,?_,weight _ _ _ _ _ _ h⟩
    · change cost (push a b x y)≤k;rw [costPush _ _ _ _ h];omega
    · simp only [decode,encode,p,r,u,v]

#print axioms transform
