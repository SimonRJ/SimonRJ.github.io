import DissectQuot
import MixedDenom
namespace OPAC.Dissect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem divideLocal (p r v : Int) (f g : Series)
    (h : 0<r ∧ 2*r<p)
    (e : ∀ n : Int, 0≤n → n%p=v%p → conv (jacobi p r) f n=conv (jacobi p r) g n)
    (N : Int) (hn : 0≤N) (hv : N%p=v%p) : f N=g N := by
  rw [←division _ f _ p v (jOne _ _ h) (jSupport _ _) e N hn hv]
  exact division _ _ _ p v (jOne _ _ h) (jSupport _ _) (fun _ _ _ => rfl) N hn hv

def pureRatio (p r : Int) := divide (jacobi p r) (E2 p)
def mixedRatio (p r a b : Int) := divide (jacobi p r) (ratio p a b)

theorem posSlide (j a : Series) (d N : Int) (u : j 0=1)
    (h : regular a) (hd : 0≤d) :
    conv j (shiftS d (divide j a)) N = a (N-d) := by
  rw [←slide _ _ _ _ (quotient_regular _ _) (fun n hn => quotient_regular _ _ _ (by omega)),
    quotient_spec j a u h]

theorem dropZeroChannel (p r v i N : Int)
    (h : 0<r ∧ 2*r<p)
    (e : ∀ n : Int, 0≤n → n%p=v%p → conv (jacobi p r) (ordinaryRank p i) n=0)
    (hn : 0≤N) (hv : N%p=v%p) : ordinaryRank p i N=0 := by
  apply divideLocal p r v _ (fun _ => 0) h _ N hn hv
  intro n nn nv
  rw [e n nn nv];symm;apply zeroTotal;intros;simp

theorem dropPure (p r v i N a d : Int)
    (hp : p=5 ∨ p=7) (h : 0<r ∧ 2*r<p) (hd : 0≤d)
    (e : ∀ n : Int, 0≤n → n%p=v%p → conv (jacobi p r) (ordinaryRank p i) n=
       a * eulerSquare (p*p) (n-d))
    (hn : 0≤N) (hv : N%p=v%p) :
    ordinaryRank p i N=a*pureRatio p r (N-d) := by
  apply divideLocal p r v _ (timesS a (shiftS d (pureRatio p r))) h _ N hn hv
  intro n nn nv
  rw [e n nn nv,scaleConv]
  unfold timesS pureRatio
  rw [posSlide _ _ d _ (jOne _ _ h) (EReg p hp) hd,E2,pentSquare _ hp]

theorem dropMixed (p r v i N a b d l j k : Int) (u : Bool)
    (h : 0<r ∧ 2*r<p) (hd : 0≤d)
    (hl : l=0 ∨ u=true ∧ -l≤2*p*r)
    (e : ∀ n : Int, 0≤n → n%p=v%p → conv (jacobi p r) (ordinaryRank p i) n=
       a * ratio p j k (n-d) + b * conv (jacobi p r) (mockSeries p r u) (n-l))
    (hn : 0≤N) (hv : N%p=v%p) :
    ordinaryRank p i N = a*mixedRatio p r j k (N-d) + b*mockSeries p r u (N-l) := by
  apply divideLocal p r v _ (plusS (timesS a (shiftS d (mixedRatio p r j k)))
    (timesS b (shiftS l (mockSeries p r u)))) h _ N hn hv
  intro n nn nv
  have sl : regular (shiftS l (mockSeries p r u)) := by
    intro x hx
    rcases hl with rfl|⟨rfl,v⟩
    · exact mockRegular p r h u _ (by omega)
    · exact mockBelow p r h _ (by omega)
  rw [e n nn nv,convPlus,scaleConv,scaleConv]
  unfold plusS timesS mixedRatio
  rw [posSlide _ (ratio p j k) d _ (jOne _ _ h) (quotient_regular _ _) hd,
      ←slide _ _ _ _ (mockRegular p r h u) sl]

theorem equation5 (r : Fin 2) (N : Int) (i : Fin 5) :
    channel5 r (N + Lattice.T (3-(r.val+1:Int))) i =
       sigma (2-(r.val+1:Int)) * conv (jacobi 5 (r.val+1)) (ordinaryRank 5 i.val) N := by
  unfold channel5
  erw [jExpansion];simp
theorem equation7 (r : Fin 3) (N : Int) (i : Fin 7) :
    channel7 r (N + Lattice.T (4-(r.val+1:Int))) i =
       sigma (3-(r.val+1:Int)) * conv (jacobi 7 (r.val+1)) (ordinaryRank 7 i.val) N := by
  unfold channel7
  erw [jExpansion];simp
