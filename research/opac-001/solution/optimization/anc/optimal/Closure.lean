import Universal
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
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

theorem finiteQ (hp : 3≤p) (h : Int) (os : List (Cycle p)) :
    finite (fun i => count os (q hp h i)) := by
  induction os with
  | nil => exact ⟨0,by simp [count,limit]⟩
  | cons o os ih =>
    obtain ⟨N,g⟩ := ih
    have bd : ∃ M : Nat, ∀ x∈o.xs, -(M:Int)≤x ∧ x≤M := by
      generalize o.xs=xs
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons a xs ih =>
        obtain ⟨m,t⟩ := ih
        refine ⟨m+a.natAbs,fun x u => ?_⟩
        rcases List.mem_cons.mp u with e|e
        · omega
        · have := t x e;omega
    obtain ⟨M,t⟩ := bd
    refine ⟨N+M+h.natAbs+2,fun i v => ?_⟩
    dsimp only
    unfold limit at g
    dsimp only at g
    rw [count_cons,g i (by omega)]
    have := t _ (repSpec hp o (i+h)).1
    have := t _ (repSpec hp o (i+h+1)).1
    unfold q bit
    split <;> split <;> omega

theorem finiteExpand {B : Int → Int} (fin : finite B) (n : Nat) : finite (expand n 1 B) := by
  obtain ⟨M,g⟩ := fin
  refine ⟨M+n,fun i v => ?_⟩
  unfold expand
  rw [byTerms _ (g:=fun _ => 0) (by
    intro j u
    apply g
    have := List.mem_range.mp u
    unfold shift;rw [Int.mul_one];omega),totalConst,Int.mul_zero]

theorem quotient (big : 1≤n) (l : Laws A n F) : ∃ B, finite B ∧ A.n=expand n 1 B := by
  have hp : 3≤modulus n := by unfold modulus period;omega
  let B := fun j => count (extracted l) (q hp n j)
  have fin : finite B := finiteQ hp n _
  refine ⟨B,fin,diffUnique (P:=1) (by decide) (bounded A) (finiteExpand fin n) ?_⟩
  intro m
  rw [difference,Int.mul_one]
  let j := m-1-(n:Int)
  have step : B j-B (j+modulus n)=A.n (j+n)-A.n (j+n+1) := by
    change Fibre.total _ _ - Fibre.total _ _ = _
    rw [←totalSub]
    simp only [qDiff hp]
    rw [totalSub]
    change count _ (hit _) - count _ (hit _) = _
    rw [hitScore l,hitScore l]
  rw [show j+n=m-1 by unfold j;omega,show m-1+1=m by omega,
      show j+modulus n=m+n by unfold j modulus period;omega] at step
  rw [show m+(n:Int)-width n 1=j by unfold j width;omega]
  omega

theorem complete (big : 1≤n) (x : X) :
    (∃ F, Laws A n F ∧ Spread A F (modulus n+1)) ↔
    ∃ B N, limit B N ∧ A.n=expand n 1 B ∧ Test B A.s ∧ B 0%2=A.s%2 ∧
      Bounds A n (Dsum B A.s N) ∧ Optimal A n (Dsum B A.s N) := by
  constructor
  · rintro ⟨F,l,w⟩
    obtain ⟨B,⟨N,fin⟩,eq⟩ := quotient big l
    obtain ⟨b,t,a⟩ := universal big x fin eq
    have g := t.mp ⟨F,l,w⟩
    exact ⟨B,N,fin,eq,g,parity ⟨N,fin⟩ eq,b,a g⟩
  · rintro ⟨B,N,fin,eq,g,_⟩
    exact (universal big x fin eq).2.1.mpr g
#print axioms complete
#print axioms universal
#print axioms quotient
#print axioms parity
