import DissectGen
namespace OPAC.Dissect
noncomputable section
open Classical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
variable {X : Type}

-- Formal series division by a series with constant term one.
-- step k computes the first k coefficients, with no oracle.
def divStep (b a : Series) : Nat → Series
| 0 => fun _ => 0
| k+1 => fun N => if N<0 then 0 else
  a N - total (List.range N.toNat) (fun j => b ((j:Int)+1)*divStep b a k (N-((j:Int)+1)))

def divide (b a : Series) : Series := fun N => divStep b a (N.toNat+1) N

theorem tailConv (b f : Series) (u : b 0=1) (N : Int) :
    conv b f N = f N +
      total (List.range N.toNat) (fun j => b ((j:Int)+1)*f (N-((j:Int)+1))) := by
  unfold conv total
  rw [List.range_succ_eq_map]
  simp [Function.comp_def,u]

-- Local uniqueness on an arithmetic progression only requires the
-- convolution equation on that progression and support of b on 0 mod p.
theorem division (b f a : Series) (p v : Int)
    (u : b 0=1) (s : ∀ n, b n≠0 → n%p=0)
    (eq : ∀ n : Int, 0≤n → n%p=v%p → conv b f n=a n) (N : Int)
    (nn : 0≤N) (nv : N%p=v%p) : divide b a N = f N := by
  have aux (k : Nat) : ∀ n : Int, 0≤n → n%p=v%p → n<k → divStep b a k n=f n := by
    induction k with
    | zero => intros;omega
    | succ k ih =>
      intro n h hn hlt
      simp only [divStep]
      rw [ite_eq_right (by omega),←eq n h hn,tailConv b f u]
      have same :
          total (List.range n.toNat)
            (fun j => b ((j:Int)+1)*divStep b a k (n-((j:Int)+1))) =
          total (List.range n.toNat) (fun j => b ((j:Int)+1)*f (n-((j:Int)+1))) := by
        apply totalBy
        intro j hj
        have lt := List.mem_range.mp hj
        by_cases z : b ((j:Int)+1)=0
        · simp [z]
        · rw [ih _ (by omega) (by rw [Int.sub_emod,hn,s _ z];simp) (by omega)]
      rw [same];omega
  exact aux _ N nn nv (by omega)

theorem strictJ (p r z : Int) (h : 0<r ∧ 2*r<p) (ne : z≠0) : 0<jWeight p r z := by
  have t := triangleBounds z
  have t' := (triangleBounds (-z)).1
  have s : 0≤Lattice.T z + z := by unfold Lattice.T at *;grind
  have b := mockBound p r h (Lattice.T z) z t.1 (by omega)
  change Lattice.T z ≤ jWeight p r z at b
  by_cases g : Lattice.T z=0
  · have z1 : z=1 := by
      unfold Lattice.T at g
      by_cases u : z<0
      · have := Int.mul_pos_of_neg_of_neg u (show z-1<0 by omega);omega
      by_cases v : 1<z
      · have := Int.mul_pos (show 0<z by omega) (show 0<z-1 by omega);omega
      omega
    have := (mockPos _ _ h).1
    unfold jWeight;rw [g,z1];simp;omega
  omega

theorem jOne (p r : Int) (h : 0<r ∧ 2*r<p) : jacobi p r 0=1 := by
  rw [jacAsGen,evalGen _ _ _ _ [0] (by simp) (by simp)]
  · simp [total,jWeight,Lattice.T,atN,sigma]
  · intro x _ q
    by_cases e : x=0
    · simp [e]
    have := strictJ _ _ _ h e;omega

theorem genSupport (P : X → Prop) (w s : X → Int) (N : Int)
    (h : gen P w s N≠0) : ∃ x, P x ∧ w x=N := by
  apply Classical.byContradiction
  intro hn
  have e : gen P w s N=0 := by
    rw [evalGen _ _ _ _ [] (by simp) (by simp) (by grind)];rfl
  exact h e

theorem jSupport (p r N : Int) (h : jacobi p r N≠0) : N%p=0 := by
  rw [jacAsGen] at h
  obtain ⟨a,_,rfl⟩ := genSupport _ _ _ _ h
  rw [show jWeight p r a = p*(p*Lattice.T a + 2*r*a) by unfold jWeight;grind]
  simp

def ordinaryRank (p i : Int) :=
  gen IsPart (fun x => 2*(x.sum:Int)) (fun x => mono p (rank x) i)

theorem partProper : properS IsPart (fun x => 2*(x.sum:Int)) := by
  constructor
  · intro x _; dsimp;omega
  intro N
  exact ⟨shapes N.toNat, fun x hx => shapesSpec hx.1 (by have v := hx.2;dsimp at v;omega)⟩

theorem jExpansion (p g r N : Int) (h : allowed p g r) (i : Int) :
    JRank p g r N h i =
      sigma (g-1-r) * conv (jacobi p r) (ordinaryRank p i) (N-Lattice.T (g-r)) := by
  have hr : 0<r ∧ 2*r<p := by unfold allowed at h;omega
  rw [jacAsGen,ordinaryRank,genConv _ _ _ _ _ _ (jProper _ _ hr) partProper]
  rw [evalGen _ _ _ _ (enum (finiteJ p g r N h)) (Pick.noRepeat _)]
  · rw [←totalMult]
    apply totalBy
    intro x hx
    have hx' := (enumMem _ _).mp hx
    have e := hx'.2
    unfold exponent at e
    have a : jWeight p r x.1 + 2*(x.2.sum:Int)=N-Lattice.T (g-r) := by
      unfold jWeight;omega
    have m : sigma (x.1+(g-1-r))=sigma (g-1-r)*sigma x.1 := by
      unfold sigma;(repeat' split) <;> omega
    rw [atN,ite_eq_left a,m,Int.mul_assoc]
  · intro x hx
    exact ⟨trivial,((enumMem _ _).mp hx).1⟩
  · intro x hx hx'
    rw [enumMem]
    exact ⟨hx.2,by unfold exponent;unfold jWeight at hx';omega⟩
