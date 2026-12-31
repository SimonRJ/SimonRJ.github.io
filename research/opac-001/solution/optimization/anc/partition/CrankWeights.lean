import CrankOperators
import CrankTransfer
/-! Weighted partitions with a moving threshold. W u k enumerates
partitions with parts at most k, marking every part greater than u. -/
namespace OPAC.Crank.Op
open Fibre
noncomputable section
variable (p : Int)
def base (p i : Int) := ind (i%p=0)
def root (p : Int) : S := fun n i => if n=0 then base p i else 0
def score (u : Nat) (x : Shape) := (x.filter (fun j => u<j)).length
def count (p : Int) (u : Nat) (i : Int) (x : Shape) := base p (i-score u x)
def W (p : Int) (u k : Nat) : S := fun n i =>
  if n<0 then 0 else total (enumP (n.toNat+k+1) n.toNat k) (count p u i)

theorem lowW (u k : Nat) : low (W p u k) := by
  intro n hn i;rw [W,ite_eq_left hn]
theorem perW (u k : Nat) : periodic p (W p u k) := by
  intro n i
  unfold W
  split
  · rfl
  · apply byTerms
    intro x _
    unfold count base
    rw [show i-p-score u x=i-score u x-p by omega,Int.sub_emod];simp

theorem Wfuel {u k n f : Nat} (h : n+k<f) (i : Int) :
    W p u k n i=total (enumP f n k) (count p u i) := by
  simp only [W,ite_eq_right (show ¬(n:Int)<0 by omega),Int.toNat_natCast]
  apply permSum
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (OPAC.unique _ _ _ (by omega)) (OPAC.unique _ _ _ h)).mpr
  intro x;rw [spec _ _ _ _ (by omega),spec _ _ _ _ h]

def mark (u k : Nat) : Int := if u<k then 1 else 0
theorem scoreCons (u k : Nat) (x : Shape) :
    (score u (k::x):Int)=mark u k+score u x := by
  by_cases h : u<k <;> simp [score,mark,h] <;> omega

theorem Wrec (u k : Nat) :
    atom (mark u (k+1)) (k+1:Nat) (W p u (k+1))=W p u k := by
  funext n i
  by_cases b : n<0
  · rw [atom,lowW _ _ _ _ b,lowW _ _ _ _ (by omega),lowW _ _ _ _ b];rfl
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤n by omega)
  cases n with
  | zero =>
    rw [atom,lowW _ _ _ (↑(0:Nat)-(k+1:Nat)) (by omega)]
    simp [W,enumP]
  | succ n =>
    rw [atom,Wfuel p (f:=n+k+4) (by omega),Wfuel p (k:=k) (f:=n+k+3) (by omega),enumP]
    split
    next h =>
      rw [show ((n+1:Nat):Int)-(k+1:Nat)=((n-k:Nat):Int) by omega,
        Wfuel p (f:=n+k+3) (by omega)]
      have a (l m : List Shape) (w : Shape → Int) :
          total (l++m) w=total l w+total m w := by simp [total]
      rw [a,totalMap]
      have t : (fun x => count p u i ((k+1)::x))=count p u (i-mark u (k+1)) := by
        funext x
        unfold count
        rw [scoreCons,show i-(mark u (k+1)+score u x)=i-mark u (k+1)-score u x by omega]
      rw [t]
      omega
    next h => rw [lowW _ _ _ _ (by omega)];simp

theorem atomInj {f g : S} (a q : Int) (pos : 0<q) (hf : low f) (hg : low g)
    (e : atom a q f=atom a q g) : f=g := by
  have H (k : Nat) : ∀ n : Int, n<k → ∀ i, f n i=g n i := by
    induction k with
    | zero =>
      intro n h i
      rw [hf _ (by omega),hg _ (by omega)]
    | succ k ih =>
      intro n h i
      have t := congrFun (congrFun e n) i
      simp only [atom,ih (n-q) (by omega)] at t
      omega
  funext n i;exact H (n.toNat+1) n (by omega) i

theorem scoreZero {x : Shape} {d u : Nat} (v : Valid d x) (h : d≤u) :
    score u x=0 := by
  induction x generalizing d with
  | nil => rfl
  | cons i x ih =>
    have t := scoreCons u i x
    obtain ⟨_,w,r⟩ := v
    rw [ih r (by omega),mark,ite_eq_right (by omega)] at t
    omega

theorem Wchange (u k : Nat) (g : u<k) :
    atom 0 (u+1:Nat) (W p (u+1) k)=atom 1 (u+1:Nat) (W p u k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases t : u=k
    · subst k
      rw [show (0:Int)=mark (u+1) (u+1) by simp [mark],
        show (1:Int)=mark u (u+1) by simp [mark],Wrec,Wrec]
      funext n i
      unfold W
      split
      · rfl
      apply byTerms
      intro x hx
      have h := ((spec _ _ _ _ (by omega)).mp hx).1
      unfold count;rw [scoreZero h (by omega),scoreZero h (by omega)]
    · apply atomInj 1 (k+1:Nat) (by omega) (lowAtom _ _ (by omega) (lowW _ _ _))
        (lowAtom _ _ (by omega) (lowW _ _ _))
      rw [atomSwap 1 _ 0,atomSwap 1 (k+1:Nat) 1,
        show atom 1 (k+1:Nat) (W p (u+1) (k+1))=W p (u+1) k from
          by simpa [mark,show u+1<k+1 by omega] using Wrec p (u+1) k,
        show atom 1 (k+1:Nat) (W p u (k+1))=W p u k from
          by simpa [mark,show u<k+1 by omega] using Wrec p u k,ih (by omega)]

theorem Wzero (k : Nat) : E 1 k (W p 0 k)=root p := by
  induction k with
  | zero =>
    rw [E]
    funext n i
    by_cases b : n<0
    · rw [lowW _ _ _ _ b,root,ite_eq_right (by omega)]
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤n by omega)
    rw [Wfuel p (f:=n+1) (by omega)]
    cases n <;> simp [root,enumP,count,score] <;> omega
  | succ k ih =>
    rw [E,swapAtom,show atom 1 (k+1:Nat) (W p 0 (k+1))=W p 0 k from
      by simpa [mark] using Wrec p 0 k,ih]
end
end OPAC.Crank.Op
