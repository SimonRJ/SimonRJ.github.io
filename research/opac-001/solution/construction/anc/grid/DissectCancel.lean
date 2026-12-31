import DissectDivide
import DissectResult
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

theorem dropZeroChannel (p r v i N : Int)
    (h : 0<r ∧ 2*r<p)
    (e : ∀ n : Int, 0≤n → n%p=v%p → conv (jacobi p r) (ordinaryRank p i) n=0)
    (hn : 0≤N) (hv : N%p=v%p) : ordinaryRank p i N=0 := by
  apply divideLocal p r v _ (fun _ => 0) h _ N hn hv
  intro n nn nv
  rw [e n nn nv];symm;apply zeroTotal;intros;simp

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
