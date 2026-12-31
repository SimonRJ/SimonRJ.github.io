import OptimalCount
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {X Y Z Y' Z' : Type} {A : World X} {F : Bij X X} {h : Nat}
variable {B : World Y} {D : World Z} {B' : World Y'} {D' : World Z'}

theorem zeroTerms {U : Type} (l : List U) (f : U → Int) (non : ∀ x,0≤f x) :
    0≤Fibre.total l f ∧ (Fibre.total l f=0 ↔ ∀ x∈l,f x=0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Fibre.step,List.forall_mem_cons]
    have := non a
    rw [←ih.2]
    omega
theorem slackEquality {Q : Int → Int} {N : Nat} (l : Laws A h F) (hp : 3≤modulus h)
    (fin : limit Q N) (eq : A.n=expand h 1 Q)
    (large : ∀ o∈extracted l, ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N) :
    Cost A F=price A h (Dsum Q A.s N) ↔
      (∀ i∈span N, count (extracted l) (fun o => negQ hp h o i)=defect Q A.s i) ∧
      (∀ o∈extracted l, ∀ d∈cyclic o.xs, -1≤(d-1)/modulus h) := by
  obtain ⟨id,nn⟩ := slackIdentity l hp fin eq large
  have a := zeroTerms (span N) (fun i => count (extracted l) (fun o => negQ hp h o i)-defect Q A.s i)
    (fun i => Int.sub_nonneg_of_le (nn i))
  have b (o : Cycle (modulus h)) := zeroTerms (cyclic o.xs) (deep (modulus h)) (fun d => by unfold deep;omega)
  have c := zeroTerms (extracted l) (fun o => Fibre.total (cyclic o.xs) (deep (modulus h))) (fun o => (b o).1)
  change _=2*(modulus h-1)*Fibre.total (span N) _+
    2*Fibre.total (extracted l) (fun o => Fibre.total (cyclic o.xs) (deep (modulus h))) at id
  have aux (s t : Int) (u : 0≤s) (v : 0≤t) :
      2*(modulus h-1)*s+2*t=0 ↔ s=0 ∧ t=0 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*(modulus h-1) by omega) u
    rw [Int.one_mul] at this
    constructor
    · intro;omega
    · rintro ⟨rfl,rfl⟩;simp
  rw [←Int.sub_eq_zero,id,aux _ _ a.1 c.1,a.2,c.2]
  simp only [Int.sub_eq_zero]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro o
  apply forall_congr'
  intro _
  rw [(b o).2]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  unfold deep;omega
#print axioms slackEquality

theorem noOuter {N : Nat} (l : Laws A h F) (hp : 3≤modulus h)
    (large : ∀ o∈extracted l, ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N)
    (i : Int) (mi : i∉span N) :
    count (extracted l) (fun o => negQ hp h o i)=0 := by
  change Fibre.total _ _=_
  rw [byTerms _ (g:=fun _=>0) (by
    intro o m
    apply no
    intro e
    obtain ⟨a,b⟩ := negData hp h o i e
    have := large o m _ (repSpec hp o (i+h)).1
    have := large o m _ (repSpec hp o (i+h+1)).1
    apply mi;rw [spanMem];omega),totalConst,Int.mul_zero]

theorem largeWindow {Q : Int → Int} (l : Laws A h F) (fin : finite Q) :
    ∃ N, limit Q N ∧ ∀ o∈extracted l, ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N := by
  obtain ⟨r,a⟩ := fin
  obtain ⟨s,b⟩ := bounded A
  refine ⟨r+s+h,fun i e => a i (by omega),?_⟩
  intro o m x v
  have z : x∈Scores A := (weightList l).mem_iff.mp (List.mem_flatMap.mpr ⟨o,m,v⟩)
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp z
  have d := every A b y
  unfold band at d
  omega

abbrev Least (A : World X) (h : Nat) :=
  {F : Bij X X // Laws A h F ∧ Spread A F (modulus h+1) ∧
    ∀ G, Laws A h G → Spread A G (modulus h+1) → Cost A F≤Cost A G}

theorem leastEnumeration {Q : Int → Int} {N M : Nat} (big : 1≤h) (x : X) (fin : limit Q N)
    (eq : A.n=expand h 1 Q) (ok : Test Q A.s) (lim : limit A.n M) :
    Sized (Least A h) (countValue A Q N M) := by
  have hp : 3≤modulus h := by unfold modulus period;omega
  obtain ⟨G,l,_,s,_,e,_⟩ := (universal big x fin eq).2.2 ok
  have g : Spread A G (modulus h+1) := by
    intro y i;have := s y i;unfold optimum at this;split at this <;> omega
  apply (optimalEnumeration big fin eq ok lim).byBij
  exact ⟨fun v => ⟨v.val,v.property.1,v.property.2.1,fun _ t _ => by
      rw [v.property.2.2];exact costUniversal t hp fin eq⟩,
    fun w => ⟨w.val,w.property.1,w.property.2.1,Int.le_antisymm
      (by rw [←e];exact w.property.2.2 G l g) (costUniversal w.property.1 hp fin eq)⟩,
    fun _ => rfl,fun _ => rfl⟩
#print axioms leastEnumeration
#print axioms largeWindow
#print axioms noOuter
