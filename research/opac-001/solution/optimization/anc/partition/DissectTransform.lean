import DissectRank
namespace OPAC.Dissect
open Port (G Base geoSmall smallBase bit)
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000
noncomputable section

def pack {X : Type} (p : Int) (w : Int → X → Int) (x : X) :=
  w 1 x + w 2 x + if p=7 then w 3 x else 0

theorem totalPack {X : Type} (l : List X) (p : Int) (w : Int → X → Int) :
    total l (pack p w) = pack p (fun k _ => total l (w k)) () := by
  induction l with
  | nil => simp [pack,total]
  | cons x l ih => unfold pack at *
                   simp only [total,List.map_cons,List.sum_cons] at *
                   by_cases h : p=7 <;> simp only [h,↓reduceIte] at * <;> omega

def F (p g r i : Int) := pack p (fun k => theta p g r k i)
def H (p g r i : Int) := pack p (fun k => hsum p g r k i)
theorem common (p g r i N : Int) :
    total (enum (smallBase N)) (F p g r i) =
    total (enum (geoSmall N)) (H p g r i) := by
  unfold F H
  rw [totalPack,totalPack]
  simp only [pack]
  rw [rankEq _ _ _ 1 _ _ (by decide),rankEq _ _ _ 2 _ _ (by decide),
    rankEq _ _ _ 3 _ _ (by decide)]

theorem sigSucc (a : Int) : sigma (a+1) = -sigma a := by
  unfold sigma; split <;> split <;> omega

theorem rowForm (p g r i a b : Int) (q : Bool) :
    H p g r i (q,a,b) = (pt (q,a,b)).wt * face p g r (!q) a b i := by
  have add (x j : Int) : x-(j+1)=x-j-1 := by omega
  have h (x : Int) : sigma (x+1) = -sigma x := sigSucc _
  cases q <;>
    simp [H,pack,hsum,terms,pair,total,term,hue,Cell.color,Cell.index,
      Tiles.parity,Tiles.definite,powr,bit,rowTest,face,pt,Port.sign,Cell.rawC,
      tagCoeff,Tiles.degree,add,h] <;>
    split <;> grind

def kernelRow (p g r k m i : Int) :=
  d p (k*r) (i+g*k-k*m) - d p (k*r) (i+g*k-k*(1-m))
def kernel (p g r m i : Int) :=
  kernelRow p g r 1 m i + kernelRow p g r 2 m i +
   if p=7 then kernelRow p g r 3 m i else 0

def delta (p g r m : Int) :=
  if (m-g-r)%p=0 then (1:Int) else if (m-g+r)%p=0 then -1 else 0

def Sine (p g r m i : Int) : Prop :=
  kernel p g r m i = delta p g r m * (1-p*e p 0 i)
instance (p g r m i : Int) : Decidable (Sine p g r m i) := by
  unfold Sine;infer_instance
def Inv (n : Nat) (g r : Int) := ∀ m i : Fin n, Sine n g r m.val i.val
instance (n : Nat) (g r : Int) : Decidable (Inv n g r) := by unfold Inv;infer_instance

theorem inv7 : ∀ r : Fin 3, Inv 7 4 (r.val+1) := by decide +kernel
theorem inv5 : ∀ r : Fin 2, Inv 5 3 (r.val+1) := by decide +kernel
theorem inversion (n : Nat) (g r m i : Int) (hn : n>0) (h : Inv n g r) :
    Sine n g r m i := by
  have v := h (res n m hn) (res n i hn)
  simp only [res_val,Sine,kernel,kernelRow,d,e,delta,
    Int.add_emod,Int.sub_emod,Int.mul_emod,Int.emod_emod] at v ⊢
  exact v

theorem baseForm (p g r i m : Int) (x : Shape) :
    F p g r i (m,x) = 2 * sigma m * kernel p g r m (i-rank x) := by
  have sub (u v y w : Int) : u+v-(y+w) = u-y+v-w := by omega
  simp [F,pack,theta,parts,block,total,term,hue,Cell.color,Cell.index,powr,
      bit,rowTest,kernel,kernelRow,sigSucc,sub]
  split <;> grind

def swap (x : G) : G := (x.1,x.2.2,x.2.1)
theorem transpose (N : Int) (w : G → Int) :
    total (enum (geoSmall N)) (w ∘ swap) = total (enum (geoSmall N)) w := by
  have h := permute (show (enum (geoSmall N)).Nodup from Pick.noRepeat _) swap
    (by
      rintro ⟨q,a,b⟩ hx
      rw [enumMem] at hx
      exact ⟨(enumMem _ _).mpr (Port.symmetric _ _ _ _ hx).1,rfl⟩)
  unfold total;rw [←List.map_map]
  exact totalPerm h w

theorem totalMult {X : Type} (l : List X) (f : X → Int) (a : Int) :
    total l (fun x => a*f x) = a*total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,List.map_cons,List.sum_cons] at *;grind

theorem totalBy {X : Type} (l : List X) {f g : X → Int} (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

def difference (p g r i : Int) (x : G) := H p g r i x - H p g r 0 x

theorem latticeEval (p g r i N : Int) :
    coeff (rowsAt N) (full p g r i) =
      -2*(total (enum (geoSmall N)) (H p g r i) -
           total (enum (geoSmall N)) (H p g r 0)) := by
  let l := enum (geoSmall N)
  let u := difference p g r i
  have v : coeff (rowsAt N) (full p g r i) =
    total l (fun x => (-1)*u x - (u ∘ swap) x) := by
    unfold coeff rowsAt
    rw [List.map_map]
    apply totalBy
    rintro ⟨q,a,b⟩ hx
    have s := (Port.symmetric _ _ _ _ ((enumMem _ _).mp hx)).2
    simp only [Function.comp_apply,full,diff,numerator,u,difference,swap,rowForm,pt,s]
    grind
  rw [v,←totalSub,totalMult,transpose N u,totalSub]
  unfold u difference l
  omega

-- This is J_r R before projection, with m and 1-m paired, evaluated
-- on a single monomial of a partition.  The difference mono evaluates
-- the coefficient at i minus the one at 0.
def convolution (p g r i : Int) (s : Base) :=
    sigma s.1 * delta p g r s.1 * mono p (rank s.2) i

theorem convolutionTerm (n : Nat) (g r i : Int) (hn : n>0) (h : Inv n g r)
    (s : Base) :
    F n g r i s - F n g r 0 s = (-2*(n:Int))* convolution n g r i s := by
  rcases s with ⟨m,x⟩
  have l := inversion n g r m (i-rank x) hn h
  have t := inversion n g r m (-rank x) hn h
  unfold Sine at l t
  simp only [baseForm,Int.zero_sub,l,t,convolution,mono]
  have eq (j : Int) : e n 0 (j%n)=e n 0 j := by simp [e]
  simp only [eq]
  grind

theorem Fourier (n : Nat) (g r i N : Int) (hn : n>0) (h : Inv n g r) :
    coeff (rowsAt N) (full n g r i) =
    4*(n:Int)*total (enum (smallBase N)) (convolution n g r i) := by
  rw [latticeEval,←common,←common,totalSub, totalBy _ (fun x _ => convolutionTerm n g r i hn h x),totalMult]
  grind

theorem dissection (n : Nat) (g r N : Int) (slot : Slot)
    (hn : n=5 ∨ n=7) (inv : Inv n g r) (h : All n g r slot)
    (he : N%n=energy n r slot%n) (i : Fin n) :
    4*(n:Int)*total (enum (smallBase N)) (convolution n g r i.val) =
     coeff (rowsAt N) (simple n r slot i.val) := by
  rw [← Fourier n g r i.val N (by omega) inv]
  exact project _ _ _ _ h hn _ he _
#print axioms Fourier
#print axioms dissection
