import Closure
/-! Fixed-point sensitivity for a fixed symmetric quotient. -/
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {B : Int → Int} {s i : Int}
def capacity (B : Int → Int) := B 0 + 2*B 1 - 2*max 0 (-B 2)
def surcharge (B : Int → Int) (s : Int) := max 0 (s - (B 0).natAbs)

private theorem away (B : Int → Int) (s : Int) (hi : i ≠ 0) :
    defect B s i = max 0 (-B i) := by simp [defect,hi]

private theorem far (B : Int → Int) (s : Int) (hi : i ≠ 0) (a : i ≠ 1) (b : i ≠ -1) :
    rest B s i = rest B 0 i := by
  have u : i-1 ≠ 0 := by omega
  have v : i+1 ≠ 0 := by omega
  simp only [rest,away B _ hi,away B _ u,away B _ v]

private theorem near (sy : ∀ i, B (-i)=B i) (s : Int) :
    rest B s (-1) = rest B s 1 := by
  have h1 : (-1:Int)-1 = -2 := by decide
  simp only [rest,h1, show (-1:Int)+1=0 by decide,show (1:Int)-1=0 by decide,
    show (1:Int)+1=2 by decide,away B s (by decide : (-1:Int)≠0),
    away B s (by decide : (1:Int)≠0),away B s (by decide : (-2:Int)≠0),
    away B s (by decide : (2:Int)≠0),sy 1,sy 2]
  omega

def centreOK (B : Int → Int) (s : Int) :=
  0 ≤ rest B s 0 ∧ 0 ≤ rest B s 1 ∧ s ≤ rest B s 0 + defect B s 0
private theorem centre (sy : ∀ i, B (-i)=B i) (nonneg : 0 ≤ s) :
    centreOK B s ↔ centreOK B 0 ∧ s ≤ capacity B := by
  simp only [centreOK,rest,capacity,defect,show (0:Int)-1= -1 by decide,
    show (0:Int)+1=1 by decide, show (1:Int)-1=0 by decide,show (1:Int)+1=2 by decide,
    sy 1,ite_true,ite_eq_right (by decide : (-1:Int)≠0),
    ite_eq_right (by decide : (1:Int)≠0),ite_eq_right (by decide : (2:Int)≠0)]
  omega

theorem threshold (sy : ∀ i, B (-i)=B i) (nonneg : 0 ≤ s) :
    Test B s ↔ Test B 0 ∧ s ≤ capacity B := by
  have splitTest (t : Int) : Test B t ↔ centreOK B t ∧
      ∀ j, j ≠ 0 → j ≠ 1 → j ≠ -1 → 0 ≤ rest B 0 j := by
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨a 0,a 1,b⟩,fun j u v w => far B t u v w ▸ a j⟩
    · rintro ⟨⟨a,b,c⟩,f⟩
      refine ⟨?_,c⟩
      intro j
      by_cases u : j=0
      · exact u.symm ▸ a
      by_cases v : j=1
      · exact v.symm ▸ b
      by_cases w : j= -1
      · rw [w,near sy];exact b
      rw [far B t u v w]
      exact f j u v w
  rw [splitTest s, splitTest 0, centre sy nonneg]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem differenceD (par : B 0 % 2 = s % 2) (N : Nat) :
    2*(Dsum B s N - Dsum B 0 N) = surcharge B s := by
  have outside (l : List Int) (z : 0 ∉ l) :
      Fibre.total l (defect B s) = Fibre.total l (defect B 0) := by
    apply byTerms;intro i m
    have h : i ≠ 0 := by intro e;exact z (e ▸ m)
    rw [away B s h,away B 0 h]
  have single (l : List Int) (nd : l.Nodup) (z : 0 ∈ l) :
      Fibre.total l (defect B s) - Fibre.total l (defect B 0) =
        defect B s 0 - defect B 0 0 := by
    induction l with
    | nil => simp at z
    | cons j l ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      rw [Fibre.step,Fibre.step]
      by_cases h : j=0
      · subst j;rw [outside l a];omega
      · have := ih b ((List.mem_cons.mp z).resolve_left (Ne.symm h))
        rw [away B s h,away B 0 h];omega
  unfold Dsum
  rw [single _ (ndSpan N) (spanMem.mpr (by omega))]
  simp only [surcharge,defect,ite_true]
  omega

variable {X : Type} {A : World X} {n N : Nat}
theorem fixedPrice (fin : limit B N) (eq : A.n=expand n 1 B) :
    price A n (Dsum B A.s N) = price A n (Dsum B 0 N) +
      (modulus n-1)*surcharge B A.s := by
  have d := differenceD (parity ⟨N,fin⟩ eq) N
  rw [←d]
  unfold price
  generalize modulus n - 1 = a
  generalize (A.all.length:Int) / modulus n = b
  generalize Dsum B A.s N = u
  generalize Dsum B 0 N = v
  simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm a 2]
  omega

theorem fixedOptimum (big : 1 ≤ n) (x : X) (fin : limit B N) (eq : A.n=expand n 1 B) :
    ((∃ F, Laws A n F ∧ Spread A F (modulus n+1)) ↔ Test B 0 ∧ A.s ≤ capacity B) ∧
    Bounds A n (Dsum B A.s N) ∧
    (Test B 0 → A.s ≤ capacity B → Optimal A n (Dsum B A.s N)) := by
  obtain ⟨b,f,o⟩ := universal big x fin eq
  have t := threshold (centerSymm A n 1 (by decide) ⟨N,fin⟩ eq)
    (show 0 ≤ A.s from numPos _ _)
  exact ⟨f.trans t,b,fun a c => o (t.mpr ⟨a,c⟩)⟩
#print axioms fixedOptimum
#print axioms fixedPrice
#print axioms differenceD
#print axioms threshold
end
end OPAC.Variation.Perm

namespace OPAC.Variation.Perm
/-- B = z^(-1) + z in the illustration of the threshold. -/
def twin (i : Int) : Int := if i= -1 ∨ i=1 then 1 else 0

theorem twinExample :
    capacity twin = 2 ∧ Test twin 0 ∧ Test twin 2 ∧
    Dsum twin 0 1 = 0 ∧ Dsum twin 2 1 = 1 ∧
    2*(5-1)*(2+Dsum twin 0 1) = 16 ∧ 2*(5-1)*(2+Dsum twin 2 1) = 24 := by
  have sy (i : Int) : twin (-i)=twin i := by unfold twin;split <;> split <;> omega
  have d (i : Int) : defect twin 0 i = 0 := by
    by_cases e : i=0
    · subst i;decide +kernel
    rw [away twin 0 e];unfold twin;split <;> decide
  have z : Test twin 0 := by
    constructor
    · intro i; simp only [rest,d,Int.sub_zero,Int.add_zero];unfold twin;split <;> decide
    · decide +kernel
  exact ⟨by decide +kernel,z,(threshold sy (by decide : (0:Int)≤2)).mpr ⟨z,by decide +kernel⟩,
    by decide +kernel⟩
#print axioms twinExample
end OPAC.Variation.Perm
