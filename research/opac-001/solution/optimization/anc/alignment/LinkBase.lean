import VariationAllocation
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
def defect (B : Int → Int) (s i : Int) := max 0 (if i=0 then max (-B 0) ((s-B 0+1)/2) else -B i)
def rest (B : Int → Int) (s i : Int) :=
  B i + defect B s i - defect B s (i-1) - defect B s (i+1)
def Test (B : Int → Int) (s : Int) := (∀ i, 0≤rest B s i) ∧ s≤rest B s 0+defect B s 0
theorem parity {B : Int → Int} (fin : finite B) (eq : A.n=expand n 1 B) :
    B 0%2=A.s%2 := by
  have sy := centerSymm A n 1 (by decide) fin eq
  obtain ⟨N,g⟩ := fin
  have even (C : Int → Int) (l : limit C N) (u : ∀ i,C (-i)=C i) (v : ∀ i,0≤C i) :
      expand n 1 C 0 % 2 = C 0 % 2 := by
    let w : Census C N (C 0).toNat := ⟨l,v,u,by have := v 0;omega,rfl⟩
    have z := (slots (family w) n 1).split0 true
    rw [slotsHist,slotsFixed,(familyData w).1,(familyData w).2.1] at z
    have := v 0;omega
  have j := even (fun i => max (B i) 0) (by intro i e;simp [g i e])
    (by intro i;simp [sy]) (by intro i;omega)
  have k := even (fun i => max (-B i) 0) (by intro i e;simp [g i e])
    (by intro i;simp [sy]) (by intro i;omega)
  have e : A.n 0 = expand n 1 (fun i => max (B i) 0) 0 - expand n 1 (fun i => max (-B i) 0) 0 := by
    rw [eq];unfold expand;rw [←totalSub];apply byTerms;intro i _;dsimp;omega
  have := A.split0 true
  omega
-- Low-end differences with a fixed number of steps. The second
-- component counts histogram reads.
def coefficient (P : Int → Int) (h : Nat) : Nat → Int → Int × Nat
| 0,_ => (0,0)
| k+1,i =>
  let v := coefficient P h k (i-OPAC.Fibre.width h 1)
  (P (i-h)-P (i-h-1)+v.1,2+v.2)
theorem calls (P : Int → Int) (h k : Nat) (i : Int) :
    (coefficient P h k i).2=2*k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [coefficient,ih];omega

theorem correctCoeff {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B)
    (k : Nat) (i : Int) (l : i < (k:Int)-N) : (coefficient P h k i).1=B i := by
  induction k generalizing i with
  | zero =>
    rw [f i (Or.inl (by omega))];rfl
  | succ k ih =>
    have d := difference h 1 B (i-h)
    rw [←e,Int.mul_one,Int.sub_add_cancel] at d
    have z : 0<OPAC.Fibre.width h 1 := by unfold OPAC.Fibre.width;omega
    simp only [coefficient,ih (i-OPAC.Fibre.width h 1) (by omega)]
    omega

def recover (P : Int → Int) (h N : Nat) (i : Int) :=
  if i < -(N:Int) ∨ (N:Int)<i then 0 else (coefficient P h (2*N+1) i).1
theorem restoredLink {P B : Int → Int} {h N : Nat} (f : limit B N) (e : P=expand h 1 B) :
    recover P h N=B := by
  funext i;unfold recover
  split
  · rename_i b;exact (f i b).symm
  · exact correctCoeff f e _ i (by omega)
end
end OPAC.Variation.Perm
