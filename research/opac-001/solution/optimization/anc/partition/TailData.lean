import Main

/-! Self-conjugate shapes in the coordinates of the common tail bound.
Successive deletion of the first row and column gives the diagonal hooks.
The difference of two successive half-hook lengths, minus the staircase
step, is exactly the multiplicity of the corresponding part. -/
namespace OPAC.Tail

abbrev Digits := Nat → Nat

def tot (f : Digits) : Nat → Nat
| 0 => 0
| n+1 => tot f n + f (n+1)

def wt (d : Digits) (n : Nat) := tot (fun i => i*d i) n

theorem wtStep (d : Digits) (n : Nat) :
    wt d (n+1) = wt d n + (n+1)*d (n+1) := rfl

def push (a : Nat) (d : Digits) : Digits
| 0 => 0
| 1 => a
| i+2 => d (i+1)

theorem pushSum (a : Nat) (d : Digits) (n : Nat) :
    tot (push a d) (n+1) = tot d n + a ∧
    wt (push a d) (n+1) = wt d n + tot d n + a := by
  induction n with
  | zero => simp [tot,push,wt]
  | succ n ih =>
    rw [tot,wtStep,wtStep d,show tot d (n+1) = tot d n + d (n+1) from rfl,ih.1,ih.2,push]
    rw [Nat.succ_mul (n+1)]
    omega

def down (d : Digits) : Digits := fun i => if i=0 then 0 else d (i+1)

def rebuild : Nat → Digits → Shape
| 0,_ => []
| l+1,d => (l+1+tot d (l+1)) :: pad (l+tot d (l+1)) (rebuild l (down d))

structure Data where
  len : Nat
  d : Digits

def diag : Nat → Shape → Data
| 0,_ | _+1,[] => ⟨0, fun _ => 0⟩
| k+1,a::xs =>
  let y := cut xs
  let z := diag k y
  ⟨z.len+1, push (a-width y-1) z.d⟩

def Bounded (l : Nat) (d : Digits) := d 0=0 ∧ ∀ i, l<i → d i=0

theorem peel {a : Nat} {xs : Shape} (v : IsPart (a::xs))
    (s : conjugate (a::xs)=a::xs) :
    IsPart (cut xs) ∧ conjugate (cut xs)=cut xs ∧
    width (cut xs)<a ∧ xs.length+1=a ∧ (cut xs).length≤xs.length ∧
    (cut xs).sum + xs.length = xs.sum ∧ pad xs.length (cut xs)=xs := by
  obtain ⟨V,L,E,H⟩ := cutSpec v.2.2
  have g := s
  rw [conjStep v (by simp)] at g
  obtain ⟨h,t⟩ := List.cons.inj g
  have r := (cap V).2
  have p : 0<a := v.1
  refine ⟨(cap V).1,?_,by omega,h,L,E,H⟩
  have w := (conjAux _ (cut (a::xs)) (cap (cutSpec v).1).1 rfl).2.2.2.2
  rw [t,cutTail v] at w
  exact w.symm

structure Coordinates (x : Shape) (z : Data) : Prop where
  bound : Bounded z.len z.d
  size : x.sum = z.len*z.len + 2*wt z.d z.len
  span : width x = z.len + tot z.d z.len
  inverse : rebuild z.len z.d = x

theorem empty : Coordinates [] ⟨0,fun _ => 0⟩ :=
  ⟨⟨rfl,fun _ _ => rfl⟩,rfl,rfl,rfl⟩

theorem adjoin {a : Nat} {xs : Shape} {z : Data} (g : Coordinates (cut xs) z)
    (w : width (cut xs)<a) (l : xs.length+1=a)
    (e : (cut xs).sum + xs.length=xs.sum) (h : pad xs.length (cut xs)=xs) :
    Coordinates (a::xs) ⟨z.len+1,push (a-width (cut xs)-1) z.d⟩ := by
  let t := a-width (cut xs)-1
  have u := pushSum t z.d z.len
  have f : down (push t z.d)=z.d := by
    funext i
    cases i with
    | zero => exact g.bound.1.symm
    | succ i => rfl
  have y := g.span
  have v : z.len + tot (push t z.d) (z.len+1) = xs.length := by
    rw [u.1];unfold t;omega
  have r := g.size
  change Coordinates (a::xs) ⟨z.len+1,push t z.d⟩
  constructor
  · change Bounded (z.len+1) (push t z.d)
    refine ⟨rfl,?_⟩
    rintro (_|_|i) hi
    · omega
    · omega
    · exact g.bound.2 (i+1) (by omega)
  · change (a::xs).sum = (z.len+1)*(z.len+1) + 2*wt (push t z.d) (z.len+1)
    rw [List.sum_cons,u.2,Nat.succ_mul,Nat.mul_succ]
    unfold t at *
    omega
  · change a=z.len+1+tot (push t z.d) (z.len+1)
    omega
  · change rebuild (z.len+1) (push t z.d) = _
    rw [rebuild,f,g.inverse,v,h,show z.len+1+tot (push t z.d) (z.len+1)=a by omega]

theorem coordinates (k : Nat) (x : Shape) (v : IsPart x)
    (s : conjugate x=x) (b : x.length≤k) : Coordinates x (diag k x) := by
  induction k generalizing x with
  | zero => cases x with
    | nil => exact empty
    | cons a xs => simp at b
  | succ k ih =>
    cases x with
    | nil => exact empty
    | cons a xs =>
      obtain ⟨V,S,W,L,B,E,H⟩ := peel v s
      simp only [List.length_cons] at b
      exact adjoin (ih _ V S (by omega)) W L E H

#print axioms coordinates
end OPAC.Tail
