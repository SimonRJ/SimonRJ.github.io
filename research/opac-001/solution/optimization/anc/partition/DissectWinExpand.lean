import MixedJacobi
import CrankUniform
/-!
Jacobi and Euler expansions on an arbitrary coefficient array.
In this file the exponents have ordinary integer units.
-/
namespace OPAC.Crank.Op.Win
noncomputable section
open Dissect (sigma total totalSub totalBy evaluate pull extEval pentLower)
open Dissect.Jacobi (clearPair swapPart seed seedGood)
open Mixed.Series (toggleGood)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def idx (k : Nat) := Pick.unique (box (2*k+3))
theorem idxND (k : Nat) : (idx k).Nodup := Pick.noRepeat _
theorem bnd (x : Int) : 0≤tri x ∧ -x≤2*tri x+1 ∧ x≤2*tri x+1 := by
  have h := triangleBounds x
  rw [show Lattice.T x=2*tri x from productEven x] at h
  omega

theorem idxMem {k : Nat} {x : Int} (e : tri x ≤ k) : x∈idx k := by
  have := bnd x
  simp [idx]
  exact boxSpec (by omega) (by omega)

def J (z : Int) (k : Nat) (f : S) := atom z 0 (K z k f)
theorem Jlow (z : Int) (k : Nat) {f : S} (l : low f) : low (J z k f) :=
  lowAtom _ _ (by decide) (lowE _ _ (lowE _ _ (lowE _ _ l)))

def rem (z : Int) (f : S) (n i : Int) (x : Triple) :=
  if clearPair (up x) then wt z f n i x else 0

theorem pair (z : Int) (f : S) (n i : Int) (x : State) (g : valid x) (e : ¬clearPair x) :
    valid (swapPart x) ∧ ¬clearPair (swapPart x) ∧ swapPart (swapPart x)=x ∧
      sw z f n i (swapPart x)= -sw z f n i x := by
  rcases x with ⟨t,u,y⟩
  obtain ⟨su,v,r,b,p,w⟩ := toggleGood u y g.1 g.2 e
  have en : price (t,Mixed.Series.toggle u y)=price (t,u,y) := by simp only [price];omega
  have sg : sigma ((Mixed.Series.toggle u y).1.length+t)= -sigma (u.length+t) := by
    unfold sigma;split <;> split <;> omega
  exact ⟨⟨su,v⟩,w,by simp [swapPart,r],by simp only [swapPart,sw,en,sg,Int.neg_mul]⟩

theorem jacReduce (z : Int) (k : Nat) (f : S) (n i : Int) (l : low f) (le : n≤k) :
    J z k f n i = total (triples k) (rem z f n i) := by
  rw [J,K,tripleExpand]
  apply Int.sub_eq_zero.mp
  rw [totalSub]
  apply signedCancel _ (tripleND _) _ (fun x => down (swapPart (up x)))
  intro x hx nz
  have g := ((tripleMem _ _).mp hx).1
  have e : ¬clearPair (up x) := by intro a;simp [rem,a] at nz
  obtain ⟨v,r,_⟩ := upSpec _ g
  obtain ⟨u,w,t,c⟩ := pair z f n i _ v e
  obtain ⟨d,y⟩ := downSpec _ u
  have b : wt z f n i (down (swapPart (up x))) = -wt z f n i x := by
    rw [swEq _ _ _ _ _ d,y,c,swEq _ _ _ _ _ g]
  have s : wt z f n i (down (swapPart (up x)))≠0 := by
    simp only [rem,ite_eq_right e] at nz
    omega
  refine ⟨tripleBound d ?_,by rw [y,t,r],?_⟩
  · by_cases h : energy (down (swapPart (up x)))≤k
    · exact h
    simp [wt,l _ (show n-energy (down (swapPart (up x)))<0 by omega)] at s
  simp only [rem,y,ite_eq_right e,ite_eq_right w,b,Int.sub_zero]

theorem jac (z : Int) (k : Nat) (f : S) (n i : Int) (l : low f) (le : n≤k) :
    J z k f n i = total (idx k) (fun a => sigma a * f (n-tri a) (i-z*a)) := by
  rw [jacReduce _ _ _ _ _ l le,pull (triples k) (tripleND k) _ seed (fun x => (up x).1)
      (fun a => by simp [(seedGood a).2])]
  · rw [evaluate _ _ (idxND k)]
    · apply extEval
      intro a
      obtain ⟨v,w⟩ := seedGood a
      rw [rem,swEq _ _ _ _ _ v,w]
      simp [sw,clearPair,price]
    · intro a h
      by_cases v : tri a≤k
      · exact idxMem v
      simp [l _ (show n-tri a<0 by omega)] at h
  · intro a nz
    obtain ⟨v,w⟩ := seedGood a
    rw [rem,w,ite_eq_left (by simp [clearPair])] at nz
    apply tripleBound v
    by_cases h : energy (seed a)≤k
    · exact h
    simp [wt,l _ (show n-energy (seed a)<0 by omega)] at nz
  · intro x v nz
    have e : clearPair (up x) := by unfold rem at nz;grind
    have y : ((up x).1,([] : Shape),([] : Shape))=up x :=
      Prod.ext rfl (Prod.ext e.1.symm e.2.symm)
    rw [seed,y];exact (upSpec x ((tripleMem k x).mp v).1).2.1

def eft (f : S) (n i : Int) (x : Shape) :=
  if Franklin.flip x=x then action 0 f n i x else 0

theorem pentEq (a : Int) : 2*Franklin.pentWeight a=3*a*a+a := by
  have t := productEven a
  have v : 3*a*a+a=2*(3*tri a+2*a) := by grind
  unfold Franklin.pentWeight;omega

theorem pentNN (a : Int) : 0≤Franklin.pentWeight a ∧ tri a ≤ Franklin.pentWeight a := by
  have t := pentLower a
  have v := pentEq a
  have u := bnd a
  rw [show Lattice.T a=2*tri a from productEven a,
      show Dissect.pent a=3*a*a+a by unfold Dissect.pent;grind] at t
  omega

theorem eulReduce (k : Nat) (f : S) (n i : Int) (l : low f) (le : n≤k) :
    E 0 k f n i = total (subsets k) (eft f n i) := by
  rw [expansion]
  apply Int.sub_eq_zero.mp
  rw [totalSub]
  apply signedCancel _ (subND _) _ Franklin.flip
  intro x hx nz
  obtain ⟨v,t,b,c⟩ := Franklin.involution ((subMem _ _).mp hx).1
  have q : Franklin.flip x≠x := by intro a;simp [eft,a] at nz
  have r : Franklin.flip (Franklin.flip x)≠Franklin.flip x := by rw [t];exact Ne.symm q
  have g : action 0 f n i x≠0 := by simpa [eft,q] using nz
  have s : x.sum≤k := by
    by_cases a : x.sum≤k
    · exact a
    simp [action,l _ (show n-x.sum<0 by omega)] at g
  have y := widthSum (Franklin.flip x)
  refine ⟨(subMem _ _).mpr ⟨v,by omega⟩,t,?_⟩
  rw [ite_eq_right q] at c
  have sg : sigma (Franklin.flip x).length= -sigma x.length := by
    unfold sigma;split <;> split <;> omega
  simp [eft,q,r,action,b,sg,Int.neg_mul]

theorem eul (k : Nat) (f : S) (n i : Int) (l : low f) (le : n≤k) :
    E 0 k f n i = total (idx k) (fun a => sigma a * f (n-Franklin.pentWeight a) i) := by
  rw [eulReduce _ _ _ _ l le, pull _ (subND k) (eft f n i)
    Franklin.pent Franklin.index (fun a => (Franklin.pentSpec a).2.2.1)]
  · rw [evaluate _ _ (idxND k)]
    · apply extEval
      intro a
      obtain ⟨_,g,_,w,b⟩ := Franklin.pentSpec a
      simp [eft,g,action,w,sigma,b]
    · intro a h
      by_cases v : Franklin.pentWeight a≤k
      · exact idxMem (Int.le_trans (pentNN a).2 v)
      simp [l _ (show n-Franklin.pentWeight a<0 by omega)] at h
  · intro a h
    obtain ⟨v,g,_⟩ := Franklin.pentSpec a
    rw [eft,ite_eq_left g] at h
    have s : (Franklin.pent a).sum≤k := by
      by_cases e : (Franklin.pent a).sum≤k
      · exact e
      simp [action,l _ (show n-(Franklin.pent a).sum<0 by omega)] at h
    exact (subMem _ _).mpr ⟨v,Nat.le_trans (widthSum _) s⟩
  · intro x v h
    have q : Franklin.flip x=x := by unfold eft at h;grind
    have y := (Franklin.involution ((subMem _ _).mp v).1).2.2.2
    rw [ite_eq_left q] at y;exact y

#print axioms jac
#print axioms eul
