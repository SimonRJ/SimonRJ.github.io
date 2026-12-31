import DissectTransform

/-! Reindex the rank side by an unrestricted Jacobi index. The resulting
    identities seven and five have no free enumeration assumptions. -/
namespace OPAC.Dissect
open Port (Base smallBase base)
open Lattice (T)
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000
noncomputable section

abbrev allowed (p g r : Int) :=
   (p=5 ∧ g=3 ∧ (r=1 ∨ r=2)) ∨ (p=7 ∧ g=4 ∧ (r=1 ∨ r=2 ∨ r=3))

def index (p g r z : Int) := p*z+r+g-p
def wrap (m : Int) := if m≤0 then m else 1-m
def unpair (p g r m : Int) :=
  if (m-g-r)%p=0 then m else 1-m
def recover (p g r m : Int) := (unpair p g r m - (r+g-p))/p

theorem paired (p g r z : Int) (h : allowed p g r) :
    let m := wrap (index p g r z)
    m≤0 ∧ recover p g r m=z ∧ delta p g r m≠0 ∧
     sigma m * delta p g r m = sigma (z+(g-1-r)) := by
  have left : delta p g r (index p g r z)=1 := by
    rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;> unfold delta index <;> split <;> omega
  have right : delta p g r (1-index p g r z)= -1 := by
    rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;> unfold delta index <;> split <;> (try split) <;> omega
  dsimp only
  unfold wrap
  split <;> simp only [left,right,Int.mul_one,Int.mul_neg,ne_eq] <;>
    rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    simp only [index,recover,unpair,sigma] at * <;>
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem unpaired (p g r m : Int) (h : allowed p g r)
    (hm : m≤0) (a : delta p g r m≠0) :
    wrap (index p g r (recover p g r m))=m := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    simp only [wrap,index,recover,unpair,delta] at a ⊢ <;>
    split at a <;> (repeat' split) <;> omega

-- J_r has sign (-1)^(g-1-r) and shift T(g-r) in doubled weights.
def exponent (p g r z : Int) := p*p*T z + 2*p*r*z + T (g-r)
theorem expansion (p g r z : Int) (h : allowed p g r) :
    T (wrap (index p g r z)) = exponent p g r z := by
  unfold wrap
  split
  · rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold index exponent T <;> grind
  · rw [Lattice.mirror]
    rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> unfold index exponent T <;> grind

def jac (p g r N : Int) (b : Base) :=
  IsPart b.2 ∧ exponent p g r b.1 + 2*b.2.sum=N
instance (p g r N : Int) (b : Base) : Decidable (jac p g r N b) := by
  unfold jac;infer_instance

def squash (p g r : Int) (b : Base) : Base := (wrap (index p g r b.1),b.2)
def undo (p g r : Int) (b : Base) : Base := (recover p g r b.1,b.2)
theorem fromJac (p g r N : Int) (h : allowed p g r) (b : Base)
    (hb : jac p g r N b) :
    base N (squash p g r b) ∧ delta p g r (squash p g r b).1 ≠ 0 ∧
    undo p g r (squash p g r b)=b := by
  obtain ⟨u,w,y,_⟩ := paired p g r b.1 h
  exact ⟨⟨u,hb.1,by simp only [squash,expansion _ _ _ _ h,hb.2]⟩,y,
    Prod.ext w rfl⟩
theorem toJac (p g r N : Int) (h : allowed p g r) (b : Base)
    (hb : base N b) (hw : delta p g r b.1 ≠ 0) :
    jac p g r N (undo p g r b) ∧ squash p g r (undo p g r b)=b := by
  have a := unpaired _ _ _ _ h hb.1 hw
  exact ⟨⟨hb.2.1,by simp only [undo,←expansion _ _ _ _ h,a,hb.2.2]⟩, Prod.ext a rfl⟩
theorem finiteJ (p g r N : Int) (h : allowed p g r) : Small (jac p g r N) := by
  refine ⟨(enum (smallBase N)).map (undo p g r),?_⟩
  intro b hb
  obtain ⟨x,_,y⟩ := fromJac _ _ _ _ h b hb
  exact List.mem_map.mpr ⟨_,(enumMem _ _).mpr x,y⟩

theorem dropZero {X : Type} (l : List X) (ok : X → Bool) (w : X → Int)
    (h : ∀ x, ok x=false → w x=0) :
    total l w = total (l.filter ok) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : ok a <;> simp [e,total,h] at ih ⊢ <;> grind

def JRank (p g r N : Int) (h : allowed p g r) (i : Int) :=
  total (enum (finiteJ p g r N h)) (fun b => sigma (b.1+(g-1-r))*mono p (rank b.2) i)

theorem reindex (p g r N : Int) (h : allowed p g r) (i : Int) :
    total (enum (smallBase N)) (convolution p g r i) = JRank p g r N h i := by
  let ok (b : Base) := decide (delta p g r b.1 ≠ 0)
  let l := enum (finiteJ p g r N h)
  let b := enum (smallBase N)
  have sep : (l.map (squash p g r)).Nodup := by
    apply List.Pairwise.map _ (R:=fun a b => squash p g r a ≠ squash p g r b) (fun _ _ t => t)
    refine List.Pairwise.imp_of_mem ?_ (show l.Nodup from Pick.noRepeat _)
    intro x y hx hy ne eq
    apply ne
    rw [←(fromJac p g r N h x ((enumMem _ _).mp hx)).2.2,
      ←(fromJac p g r N h y ((enumMem _ _).mp hy)).2.2,eq]
  have perm : (b.filter ok).Perm (l.map (squash p g r)) := by
    refine (List.perm_ext_iff_of_nodup ((show b.Nodup from Pick.noRepeat _).filter _) sep).mpr ?_
    intro x
    simp only [b,l,ok,List.mem_filter,List.mem_map,enumMem, decide_eq_true_eq]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨_,toJac p g r N h x u v⟩
    · rintro ⟨y,hy,rfl⟩
      have a := fromJac p g r N h y hy
      exact ⟨a.1,a.2.1⟩
  rw [dropZero _ ok _ (by intro y hy;simp [ok] at hy;simp [convolution,hy])]
  refine Eq.trans (totalPerm perm _) ?_
  unfold JRank total
  rw [List.map_map]
  refine totalBy l ?_
  intro x _
  simp only [Function.comp_apply,convolution,squash,(paired p g r x.1 h).2.2.2]

-- Only partitions of the required rank-series degree mod p contribute.
theorem support (p g r N : Int) (h : allowed p g r) (b : Base)
    (hb : jac p g r N b) :
    (N - T (g-r))%p = (2*(b.2.sum:Int))%p := by
  rw [← hb.2]
  unfold exponent
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    simp only [Int.mul_assoc] <;> omega

theorem seven (r : Fin 3) (N : Int) (slot : Slot)
    (hz : slot=vanishing → r.val=0)
    (he : N%7=energy 7 (r.val+1) slot%7) (i : Fin 7) :
    28*JRank 7 4 (r.val+1) N (.inr ⟨rfl,rfl,by omega⟩) i.val =
    coeff (rowsAt N) (simple 7 (r.val+1) slot i.val) := by
  have h : All 7 4 (r.val+1) slot := by
    cases slot with
    | vanishing => rw [hz rfl]; exact sevenZero
    | mixed => exact sevenMixed _
    | purePart => exact sevenPure _
  erw [←reindex]
  exact dissection 7 _ _ _ _ (.inr rfl) (inv7 r) h he i

theorem five (r : Fin 2) (N : Int) (slot : Slot)
    (hz : slot=vanishing → r.val=0)
    (he : N%5=energy 5 (r.val+1) slot%5) (i : Fin 5) :
    20*JRank 5 3 (r.val+1) N (.inl ⟨rfl,rfl,by omega⟩) i.val =
    coeff (rowsAt N) (simple 5 (r.val+1) slot i.val) := by
  have h : All 5 3 (r.val+1) slot := by
    cases slot with
    | vanishing => rw [hz rfl]; exact fiveZero
    | mixed => exact fiveMixed _
    | purePart => exact fivePure _
  erw [←reindex]
  exact dissection 5 _ _ _ _ (.inl rfl) (inv5 r) h he i

#print axioms seven
#print axioms five
#print axioms support
