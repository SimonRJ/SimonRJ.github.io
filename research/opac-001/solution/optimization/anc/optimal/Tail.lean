import VariationAllocation
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
def bit (hp : 3≤p) (o : Cycle p) (r : Int) : Int := if r ≤ rep hp o r then 1 else 0
def q (hp : 3≤p) (h : Int) (i : Int) (o : Cycle p) :=
  bit hp o (i+h) - bit hp o (i+h+1)
theorem bitDiff (hp : 3≤p) (o : Cycle p) (r : Int) :
    bit hp o r - bit hp o (r+p) = hit r o := by
  have a := repSpec hp o r
  have b := (repSpec hp o (r+p)).2.2 _ a.1 (by rw [Int.add_emod_right,a.2.1])
  have c := gap a.2.1.symm
  have d : r ∈ o.xs ↔ r=rep hp o r := ⟨fun m => a.2.2 _ m rfl,fun e => e.symm ▸ a.1⟩
  unfold bit hit
  simp only [←b,d]
  split <;> split <;> split <;> omega

theorem qDiff (hp : 3≤p) (o : Cycle p) (h i : Int) :
    q hp h i o-q hp h (i+p) o=hit (i+h) o-hit (i+h+1) o := by
  unfold q
  rw [show i+p+h=i+h+p by omega,show i+h+p+1=i+h+1+p by omega]
  have := bitDiff hp o (i+h)
  have := bitDiff hp o (i+h+1)
  omega

theorem hitScore (l : Laws A n F) (m : Int) :
    count (extracted l) (hit m) = A.n m := by
  rw [hitCount,(weightList l).count_eq]
  unfold Scores World.n num Fibre.total
  generalize A.all=xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases e : A.wt a=m <;> simp [ind,e] at * <;> omega

theorem qData (l : Laws A n F) (hp : 3≤modulus n) {B : Int → Int}
    (fin : finite B) (eq : A.n=expand n 1 B) (i : Int) :
    count (extracted l) (q hp n i)=B i := by
  let p := modulus n
  have step (j : Int) : count (extracted l) (q hp n j)-count (extracted l) (q hp n (j+p)) =
      B j-B (j+p) := by
    change Fibre.total _ _ - Fibre.total _ _ = _
    rw [←totalSub]
    dsimp only [p]
    simp only [qDiff hp]
    rw [totalSub]
    change count _ (hit _) - count _ (hit _) = _
    rw [hitScore l,hitScore l,eq]
    have d := difference n 1 B (j+n+1)
    rw [show j+(n:Int)+1-1=j+n by omega,Int.mul_one,
      show j+(n:Int)+1+n=j+p by unfold p modulus period;omega,
      show j+p-width n 1=j by unfold p width modulus period;omega] at d
    unfold p at *;omega
  obtain ⟨N,b⟩ := fin
  have large (os : List (Cycle (modulus n))) : ∃ k : Int, ∀ j : Int, k<j → count os (q hp n j)=0 := by
    induction os with
    | nil => exact ⟨0,by simp [count]⟩
    | cons o os ih =>
      obtain ⟨k,g⟩ := ih
      have u : ∃ m : Int, ∀ x∈o.xs, x≤m := by
        generalize o.xs=xs
        induction xs with
        | nil => exact ⟨0,by simp⟩
        | cons a xs ih =>
          obtain ⟨m,t⟩ := ih
          exact ⟨max a m,by intro x v;rcases List.mem_cons.mp v with e|e
                            · omega
                            · have := t x e;omega⟩
      obtain ⟨m,t⟩ := u
      refine ⟨max m k,fun j w => ?_⟩
      rw [count_cons,g j (by omega)]
      have a := t _ (repSpec hp o (j+n)).1
      have b := t _ (repSpec hp o (j+n+1)).1
      unfold q bit
      split <;> split <;> omega
  obtain ⟨k,g⟩ := large (extracted l)
  suffices H : ∀ t : Nat, ∀ j : Int, max k (N:Int)<j+t → count (extracted l) (q hp n j)=B j by
    exact H (max k (N:Int)+1-i).toNat i (by omega)
  intro t
  induction t with
  | zero => intro j v;rw [g j (by omega),b j (by omega)]
  | succ t ih =>
    intro j v
    have a := ih (j+p) (by unfold p;omega)
    have := step j
    omega

theorem localCap (hp : 3≤p) (eq : p=2*h+1) (o : Cycle p) (fit : Fits o (p+1)) :
    (∀ i, 0≤q hp h i o + q hp h (i+1) o ∧
      0≤q hp h i o + q hp h (i+1) o + q hp h (i+2) o) ∧
    flag o ≤ q hp h (-1) o + q hp h 0 o + q hp h 1 o ∧
    flag o ≤ q hp h (-2) o + q hp h (-1) o + q hp h 0 o + q hp h 1 o + q hp h 2 o := by
  have sep (a b : Int) (e : a+2≤b) : bit hp o b + (if a<h ∧ h+1<b then flag o else 0) ≤ bit hp o a := by
    have u := repSpec hp o a
    have v := repSpec hp o b
    have t := gap u.2.1
    have g := fit _ u.1 _ v.1
    have marked (m : o.marked=true) : -h-1≤rep hp o a ∧ rep hp o b≤h+1 := by
      have := fit _ u.1 _ (o.symm m _ u.1)
      have := fit _ (o.symm m _ v.1) _ v.1
      omega
    unfold bit flag
    by_cases z : o.marked=true
    · have := marked z
      simp only [z,↓reduceIte];split <;> try split <;> try split <;> omega
    · simp only [z];grind
  have pair (i : Int) := sep (i+h) (i+h+2) (by omega)
  have tri (i : Int) := sep (i+h) (i+h+3) (by omega)
  have f : 0≤flag o := by unfold flag;split <;> omega
  constructor
  · intro i
    have a := pair i
    have b := tri i
    unfold q
    rw [show i+1+h=i+h+1 by omega,show i+2+h=i+h+2 by omega,
        show i+h+1+1=i+h+2 by omega,show i+h+2+1=i+h+3 by omega]
    split at a <;> split at b <;> omega
  · have a := sep (-1+h) (1+h+1) (by omega)
    have b := sep (-2+h) (2+h+1) (by omega)
    rw [ite_eq_left (by omega)] at a b
    unfold q
    rw [show -2+h+1= -1+h by omega,show -1+h+1=0+h by omega,
        show 0+h+1=1+h by omega,show 2+h=1+h+1 by omega] at *
    omega

def defect (B : Int → Int) (s i : Int) := max 0 (if i=0 then max (-B 0) ((s-B 0+1)/2) else -B i)
def rest (B : Int → Int) (s i : Int) :=
  B i + defect B s i - defect B s (i-1) - defect B s (i+1)
def Test (B : Int → Int) (s : Int) := (∀ i, 0≤rest B s i) ∧ s≤rest B s 0+defect B s 0

theorem necessary {B : Int → Int} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : finite B) (eq : A.n=expand n 1 B) (cap : Spread A F (modulus n+1)) :
    Test B A.s := by
  have sy := centerSymm A n 1 (by decide) fin eq
  have aux (os : List (Cycle (modulus n))) (g : ∀ o∈os, Fits o (modulus n+1)) :
      let b := fun i => count os (q hp n i)
      (∀ i, 0≤b i+b (i+1) ∧ 0≤b i+b (i+1)+b (i+2)) ∧
      count os flag ≤ b (-1)+b 0+b 1 ∧ count os flag ≤ b (-2)+b (-1)+b 0+b 1+b 2 := by
    induction os with
    | nil => simp [count]
    | cons o os ih =>
      have a := localCap hp (h:=n) (by unfold modulus period;omega) o (g o (by simp))
      have b := ih (fun t v => g t (by simp [v]))
      dsimp only at b
      simp only [count_cons]
      exact ⟨fun i => by have := a.1 i;have := b.1 i;omega,by have := a.2;have := b.2;omega⟩
  have u := aux (extracted l) (fun _ m => fromWords l cap m)
  simp only [qData l hp fin eq,fixedWords l] at u
  have a := u.2
  rw [sy 1,sy 2] at a
  have pos := numPos A.toEnum (fun x => A.rev x=x)
  change 0≤A.s at pos
  have z := u.1 1
  change 0≤B 1+B 2 ∧ _ at z
  have z0 := u.1 0
  change 0≤B 0+B 1 ∧ 0≤B 0+B 1+B 2 at z0
  have w : 0≤rest B A.s 0 ∧ A.s≤rest B A.s 0+defect B A.s 0 := by
    simp [rest,defect,sy 1];omega
  refine ⟨fun i => ?_,w.2⟩
  by_cases e : i=0
  · exact e.symm ▸ w.1
  by_cases t : i=1
  · subst i;simp [rest,defect];omega
  by_cases r : i= -1
  · subst i;simp [rest,defect,sy 1,sy 2];omega
  have x := u.1 (i-1)
  have y := u.1 i
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at x
  simp only [rest,defect,ite_eq_right e,ite_eq_right (show i-1≠0 by omega),ite_eq_right (show i+1≠0 by omega)]
  omega
