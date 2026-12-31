import Closure
namespace OPAC.Route
open OPAC.Fibre
abbrev Path := List Bool
abbrev Counts := Path → Nat
-- Prefixes are stored newest bit first.
def Tree (C : Counts) : Nat → Path → Prop
| 0, p => C p ≤ 1
| n+1, p => C p = C (false::p) + C (true::p) ∧ ∀ b, Tree C n (b::p)
def Leaf (C : Counts) (n : Nat) (p w : Path) :=
  w.length = n ∧ C (w.reverse ++ p) = 1

-- Second component records the number of calls to the count oracle.
def enc (C : Counts) (p : Path) : Path → Nat × Nat
| [] => (0,0)
| b::w =>
  let r := enc C (b::p) w
  let x := C (false::p)
  ((if b then x else 0) + r.1, r.2 + 1)

def dec (C : Counts) : Nat → Path → Nat → Path × Nat
| 0, _, _ => ([],0)
| n+1, p, i =>
  let x := C (false::p)
  let b := decide (x ≤ i)
  let r := dec C n (b::p) (if b then i-x else i)
  (b::r.1,r.2+1)

variable {C : Counts} {p w : Path} {n i : Nat}
theorem encode (tree : Tree C n p) (valid : Leaf C n p w) :
    (enc C p w).1 < C p ∧ (dec C n p (enc C p w).1).1 = w ∧ (enc C p w).2=n := by
  induction n generalizing p w with
  | zero =>
    simp [Leaf] at valid
    obtain ⟨rfl,a⟩ := valid
    simp at a
    simp [enc,dec,a]
  | succ n ih =>
    cases w with
    | nil => simp [Leaf] at valid
    | cons b w =>
      rw [Tree] at tree
      have v : Leaf C n (b::p) w := by simpa [Leaf] using valid
      obtain ⟨u,e,t⟩ := ih (tree.2 b) v
      cases b
      · have z : ¬ C (false::p) ≤ (enc C (false::p) w).1 := by omega
        simp [enc,dec,z,e,t];omega
      · have z : C (false::p) ≤ C (false::p)+(enc C (true::p) w).1 := by omega
        simp [enc,dec,z,e,t];omega

theorem decode (tree : Tree C n p) (bound : i<C p) :
    Leaf C n p (dec C n p i).1 ∧ (enc C p (dec C n p i).1).1=i ∧ (dec C n p i).2=n := by
  induction n generalizing p i with
  | zero =>
    rw [Tree] at tree
    simp [Leaf,enc,dec];omega
  | succ n ih =>
    rw [Tree] at tree
    by_cases z : C (false::p) ≤ i
    · obtain ⟨v,e,t⟩ := ih (tree.2 true) (i:=i-C (false::p)) (by omega)
      simp [Leaf,enc,dec,z,e,t] at v ⊢
      exact v
    · obtain ⟨v,e,t⟩ := ih (tree.2 false) (i:=i) (by omega)
      simpa [Leaf,enc,dec,z,e,t] using v

variable {K X Y : Type}
structure Interface (K : Type) where
  ok : K → Bool → Prop
  flip : K → Bool → Bool
  weight : K → Bool → Int

structure Codec (J : Interface K) (A : World X) where
  depth : Nat
  mass : K → Counts
  key : X → K
  side : X → Bool
  path : X → Path
  read : K → Bool → Path → X
  tree : ∀ k, Tree (mass k) depth []
  ok : ∀ x, J.ok (key x) (side x)
  valid : ∀ x, Leaf (mass (key x)) depth [] (path x)
  back : ∀ x, read (key x) (side x) (path x)=x
  recover : ∀ k b w, J.ok k b → Leaf (mass k) depth [] w →
    key (read k b w)=k ∧ side (read k b w)=b ∧ path (read k b w)=w
  wt : ∀ x, A.wt x=J.weight (key x) (side x)
  rev : ∀ x, key (A.rev x)=key x ∧ side (A.rev x)=J.flip (key x) (side x) ∧ path (A.rev x)=path x

variable {J : Interface K} {A : World X} {B : World Y}
def route (a : Codec J A) (b : Codec J B) (x : X) : Y × Nat :=
  let k := a.key x
  let i := enc (a.mass k) [] (a.path x)
  let w := dec (b.mass k) b.depth [] i.1
  (b.read k (a.side x) w.1,i.2+w.2)

def Equal (a : Codec J A) (b : Codec J B) := ∀ k, a.mass k []=b.mass k []
theorem correct (a : Codec J A) (b : Codec J B) (e : Equal a b) (x : X) :
    (route b a (route a b x).1).1=x ∧ B.wt (route a b x).1=A.wt x ∧
    (route a b (A.rev x)).1=B.rev (route a b x).1 ∧ (route a b x).2=a.depth+b.depth := by
  obtain ⟨u,v,t⟩ := encode (a.tree _) (a.valid x)
  rw [e] at u
  obtain ⟨l,r,s⟩ := decode (b.tree _) u
  obtain ⟨f,g,h⟩ := b.recover _ _ _ (a.ok x) l
  have w := b.rev (route a b x).1
  have z := (b.back (B.rev (route a b x).1)).symm
  rw [w.1,w.2.1,w.2.2] at z
  unfold route at z ⊢
  simp only [b.wt,a.wt,f,g,h,r,v,a.back,(a.rev x).1,(a.rev x).2.1,(a.rev x).2.2,t,s] at z ⊢
  exact ⟨trivial,trivial,z.symm,trivial⟩

def iso (a : Codec J A) (b : Codec J B) (e : Equal a b) : A.Iso B where
  f x := (route a b x).1
  g y := (route b a y).1
  left x := (correct a b e x).1
  right y := (correct b a (fun k => (e k).symm) y).1
  weight x := (correct a b e x).2.1
  comm x := (correct a b e x).2.2.1

theorem massBound (t : Tree C n p) : C p ≤ 2^n := by
  induction n generalizing p with
  | zero => simpa [Tree] using t
  | succ n ih =>
    rw [Tree] at t
    have := ih (t.2 false)
    have := ih (t.2 true)
    rw [Nat.pow_succ];omega

def step (a : Codec J A) (b : Codec J B) (move : Y → Y) (x : X) : X × Nat :=
  let y := route a b x
  let z := route b a (move y.1)
  (z.1,y.2+z.2)

theorem queries (a : Codec J A) (b : Codec J B) (e : Equal a b) (move : Y → Y) (x : X) :
    (step a b move x).2=2*(a.depth+b.depth) := by
  simp only [step,(correct a b e x).2.2.2,
    (correct b a (fun k => (e k).symm) _).2.2.2]
  omega

def shift {n : Nat} (x : Y × Idx n) : Y × Idx n :=
  (x.1,⟨if x.2.val=2*n then 0 else x.2.val+1,by have := x.2.property;split <;> omega⟩)

open OPAC.Variation OPAC.Variation.Perm
variable {Z : Type} {E : World Z} {n N : Nat} {H : Int → Int}

theorem optimalStep (big : 1≤n) (fin : limit H N) (hist : A.n=expand n 1 H)
    (a : Codec J A) (b : Codec J (deck big B E)) (eq : Equal a b)
    (size : (E.all.length:Int)=Dsum H A.s N) :
    ∃ (F : Bij X X) (l : Laws A n F),
    (∀ x, F.f x=(step a b shift x).1 ∧ (step a b shift x).2=2*(a.depth+b.depth)) ∧
    (∀ x k, OPAC.Fibre.run F.f x k=x ↔ k%period n=0) ∧
    Spread A F (optimum (modulus n) (Dsum H A.s N)) ∧
    Jumps A F (optimum (modulus n) (Dsum H A.s N)) ∧
    Cost A F=price A n (Dsum H A.s N) ∧ Exceptions l=Dsum H A.s N := by
  let u := iso a b eq
  let F := turn u.toBij
  have l : Laws A n F := allocateLaws big u
  have hp : 3≤modulus n := by unfold modulus period;omega
  have c : Cost A F=price A n (Dsum H A.s N) := by
    unfold F price;rw [allocateCost big u,size]
  have cap : Spread A F (modulus n+1) := (allocateSpread big u).1
  have s : Spread A F (optimum (modulus n) (Dsum H A.s N)) := by
    unfold optimum
    split
    · rename_i z
      have empty : E.all=[] := List.length_eq_zero_iff.mp (by omega)
      intro x i
      have w := (turnIndex u.toBij x i).1
      unfold F
      rw [←u.weight,←u.weight x]
      simp only [deck,w]
      have noB : isBent (u.f x).1=false := by
        cases e : (u.f x).1 with
        | inl y => rfl
        | inr y => have := E.full y;simp [empty] at this
      rw [noB]
      have := (u.f x).2.property
      have := (u.f (OPAC.Fibre.run (turn u.toBij).f x i)).2.property
      simp only [offset,Bool.false_and,Bool.false_eq_true,↓reduceIte,modulus,period]
      omega
    · exact cap
  refine ⟨F,l,fun x => ⟨rfl,queries a b eq shift x⟩,exactOrder l,s,spreadJumps l s,c,?_⟩
  have lo := exLower l hp fin hist cap
  have v : Exceptions l ≤ count (extracted l) excess :=
    totalLE _ (f:=exceptional) (g:=excess) (defectLe hp)
  have t := costLower l hp
  rw [c] at t
  unfold price at t
  have := Int.le_of_mul_le_mul_left t (by omega)
  omega

#print axioms optimalStep
#print axioms queries
#print axioms massBound
end OPAC.Route

namespace OPAC.Route
open OPAC.Fibre
variable {K X Y : Type} {J : Interface K} {A : World X} {B : World Y}
-- The oracle model charges one unit per prefix query. A stage of a
-- caller can instead charge Q for a query, branch, and arithmetic.
-- Four codec calls, one slot move, and preprocessing have allowance R each.
def budget (calls Q R : Nat) := calls*Q+5*R

theorem polynomial (a : Codec J A) (b : Codec J B) (e : Equal a b) (move : Y → Y)
    (x : X) (m d t Q R : Nat)
    (da : a.depth ≤ m^d) (db : b.depth ≤ m^d)
    (cq : Q ≤ m^t) (cr : R ≤ m^t) (one : 1≤m) :
    budget (step a b move x).2 Q R ≤ 9*m^(d+t) := by
  have z : 1≤m^d := Nat.one_le_pow d m one
  have q := Nat.mul_le_mul (show 2*(a.depth+b.depth) ≤ 4*m^d by omega) cq
  have u := Nat.mul_le_mul_right (m^t) z
  rw [Nat.one_mul] at u
  rw [Nat.mul_assoc 4] at q
  rw [budget,queries a b e,Nat.pow_add]
  omega
#print axioms polynomial
end OPAC.Route
