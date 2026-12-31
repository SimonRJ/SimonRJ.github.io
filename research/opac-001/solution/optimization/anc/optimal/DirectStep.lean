import Table
import IndexRange
namespace OPAC.Route
open OPAC.Fibre
variable {K X Y : Type} {J : Interface K} {A : World X} {B : World Y} {S : Nat}
structure Direct (a : Codec J A) (b : Codec J B) (S : Nat) where
  machine : K → Machine S
  counts : ∀ k, a.mass k = (machine k).oracle a.depth
  padded : ∀ k, b.mass k = Slots.mass (b.mass k []) b.depth
  get : K → Bool → Nat → Y
  get_eq : ∀ k o i, J.ok k o → i < b.mass k [] →
    get k o i = b.read k o (dec (b.mass k) b.depth [] i).1
  number : Y → Nat
  number_eq : ∀ y, number y = Slots.index (b.path y).reverse
namespace Direct
variable {a : Codec J A} {b : Codec J B} (d : Direct a b S)
def eval (move : Y → Y) (x : X) :=
  let i := (d.machine (a.key x)).rank a.depth [] (a.path x)
  let y := move (d.get (a.key x) (a.side x) i.1)
  let w := (d.machine (b.key y)).unrank a.depth a.depth [] (d.number y)
  (a.read (b.key y) (b.side y) w.1,i.2+w.2)
theorem slot (y : Y) :
    d.number y = (enc (b.mass (b.key y)) [] (b.path y)).1 := by
  have v := b.valid y
  rw [d.padded] at v
  have h := Slots.position _ _ _ _ _ rfl v
  simp [Slots.low,Slots.index] at h
  rw [d.number_eq,d.padded (b.key y)]
  exact h.symm
theorem computed (e : Equal a b) (move : Y → Y) (x : X) :
    (d.eval move x).1 = (step a b move x).1 ∧
    (d.eval move x).2 ≤ 2*a.depth*Machine.rate S a.depth := by
  have r := (d.machine (a.key x)).rank_bound a.depth [] (a.path x)
    (by simp [(a.valid x).1])
  rw [←d.counts,(a.valid x).1] at r
  have z := (encode (a.tree _) (a.valid x)).1
  rw [e] at z
  let y := move (route a b x).1
  have q := (d.machine (b.key y)).unrank_bound a.depth a.depth [] (d.number y) rfl
  rw [←d.counts] at q
  have g : d.get (a.key x) (a.side x)
      ((d.machine (a.key x)).rank a.depth [] (a.path x)).1 = (route a b x).1 := by
    rw [r.1,d.get_eq _ _ _ (a.ok x) z];rfl
  simp only [eval,g]
  constructor
  · rw [q.1,d.slot];rfl
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add r.2 q.2) (by rw [Nat.two_mul];exact Nat.le_refl _)
#print axioms computed
end Direct
end OPAC.Route
