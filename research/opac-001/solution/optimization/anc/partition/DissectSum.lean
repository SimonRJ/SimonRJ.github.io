import DissectSubstitute
namespace OPAC.Dissect
noncomputable section
open Classical
set_option maxHeartbeats 0
set_option maxRecDepth 50000

variable {X Y : Type}
def finite (w : X → Int) := Small (fun x => w x ≠ 0)

-- Every evaluation below comes with a support proof; the value on
-- infinite support is immaterial.
def evalZ (w : X → Int) :=
  if h : finite w then total (enum h) w else 0

theorem evaluate (w : X → Int) (l : List X) (d : l.Nodup)
    (h : ∀ x, w x≠0 → x ∈ l) : total l w = evalZ w := by
  have fin : finite w := ⟨l,h⟩
  rw [evalZ,dite_eq_left fin]
  rw [dropZero l (fun x => decide (w x ≠ 0)) w (by simp)]
  apply totalPerm
  apply (List.perm_ext_iff_of_nodup (d.filter _) (show (enum fin).Nodup from Pick.noRepeat _)).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  erw [enumMem fin x]
  exact ⟨And.right,fun a => ⟨h x a,a⟩⟩

theorem evalEnum {P : X → Prop} [DecidableEq X] [DecidablePred P]
    (s : Small P) (w : X → Int) (h : ∀ x, w x≠0 → P x) :
    evalZ w = total (enum s) w :=
  (evaluate w _ (Pick.noRepeat _) (fun x a => (enumMem s x).mpr (h x a))).symm

theorem inList (l : List X) (f : X → Int) (u : Y → X) (v : X → Y)
    (left : ∀ y, v (u y)=y) (cover : ∀ y, f (u y)≠0 → u y ∈ l) :
    finite (fun y => f (u y)) := by
  refine ⟨l.map v,fun y hy => List.mem_map.mpr ⟨_,cover y hy,left y⟩⟩

theorem pull (l : List X) (d : l.Nodup) (f : X → Int) (u : Y → X) (v : X → Y)
    (left : ∀ y, v (u y)=y) (cover : ∀ y, f (u y)≠0 → u y ∈ l)
    (hit : ∀ x ∈ l, f x≠0 → u (v x)=x) :
    total l f = evalZ (fun y => f (u y)) := by
  have fin := inList l f u v left cover
  let ys := enum fin
  let nz := fun x => decide (f x≠0)
  have nd : (ys.map u).Nodup := by
    apply List.Pairwise.map _ (R:=fun a b => a≠b) _ (show ys.Nodup from Pick.noRepeat _)
    intro x y ne eq
    apply ne;rw [←left x,←left y,eq]
  have perm : (l.filter nz).Perm (ys.map u) := by
    rw [List.perm_ext_iff_of_nodup (d.filter _) nd]
    intro x
    simp only [List.mem_filter,nz,decide_eq_true_eq,List.mem_map,ys,enumMem]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨v x,by rw [hit x a b];exact b,hit x a b⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨cover y hy,hy⟩
  rw [dropZero l nz f (by simp [nz]),evalZ,dite_eq_left fin]
  refine Eq.trans (totalPerm perm _) ?_
  unfold total
  rw [List.map_map]; rfl

theorem linear (a b : Int) (f g : X → Int) (l : List X) :
    total l (fun x => a*f x + b*g x) = a*total l f + b*total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

theorem evalLinear (a b : Int) (f g : X → Int) (hf : finite f) (hg : finite g) :
    evalZ (fun x => a*f x+b*g x) = a*evalZ f+b*evalZ g := by
  let l := Pick.unique (hf.choose ++ hg.choose)
  have d : l.Nodup := Pick.noRepeat _
  have u : ∀ x, f x≠0 → x∈l := by
    intro x hx;simp [l,hf.choose_spec x hx]
  have v : ∀ x, g x≠0 → x∈l := by
    intro x hx;simp [l,hg.choose_spec x hx]
  rw [← evaluate f l d u,←evaluate g l d v, ←linear]
  symm;apply evaluate _ _ d
  intro x h
  by_cases fz : f x=0
  · apply v;intro eq;simp [fz,eq] at h
  exact u x fz

theorem extEval {f g : X → Int} (h : ∀ x, f x=g x) : evalZ f = evalZ g :=
  congrArg evalZ (funext h)

def atN (N E wt : Int) := if E=N then wt else 0
abbrev Pair := Int × Int
def eulerSquare (t N : Int) :=
  evalZ (fun x : Pair => atN N (t*(pent x.1+pent x.2)) (sigma (x.1+x.2)))

open Port (G geo geoSmall)
def geoMass (N : Int) (g : G) :=
  if g.1 then atN N (Lattice.Q g.2.1 g.2.2) (coneWeight g.2.1 g.2.2)
  else atN N (Lattice.D g.2.1 g.2.2) (sigma (g.2.1+g.2.2))

theorem active (N : Int) (g : G) (h : geoMass N g ≠ 0) : geo N g := by
  rcases g with ⟨b,a,c⟩
  cases b <;> simp [geo,Cell.rawP,geoMass,atN,coneWeight,Tiles.cone] at h ⊢ <;> grind

theorem exactWt (N : Int) (g : G) (h : geo N g) : (pt g).wt = geoMass N g := by
  rcases g with ⟨b,a,c⟩
  cases b <;> simp [geo,Cell.rawP,geoMass,atN,pt,Port.sign,Cell.rawC,Tiles.parity,
    Tiles.definite,coneWeight,Tiles.cone,sigma] at h ⊢ <;> (repeat' split) <;> omega

def mass (N : Int) (P : G → Bool) :=
  total (enum (geoSmall N)) (fun g => if P g then geoMass N g else 0)
theorem transfer (N : Int) (P : G → Bool) (u : Pair → G) (v : G → Pair)
    (left : ∀ y, v (u y)=y) (hit : ∀ x, geo N x → P x=true → u (v x)=x)
    (yes : ∀ y, geoMass N (u y) ≠ 0 → P (u y)=true) :
    mass N P = evalZ (fun x => geoMass N (u x)) := by
  unfold mass
  rw [pull (enum (geoSmall N)) (Pick.noRepeat _) _ u v left]
  · apply extEval
    intro x
    split
    · rfl
    · rename_i no
      exact (Classical.byContradiction (fun h => no (yes x h))).symm
  · intro x h
    rw [enumMem];apply active;split at h <;> simp_all
  · intro x hx h;apply hit x ((enumMem _ _).mp hx);split at h <;> simp_all
