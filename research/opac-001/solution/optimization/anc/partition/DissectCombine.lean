import DissectAxis
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem convertRows (N : Int) (f : Point → Int) :
    coeff (rowsAt N) f =
      total (enum (geoSmall N)) (fun x => geoMass N x * f (pt x)) := by
  unfold coeff rowsAt; rw [List.map_map]
  apply totalBy
  intro x hx
  simp only [Function.comp_apply,exactWt N x ((enumMem _ _).mp hx)]

theorem massSwap (N : Int) (P : G → Bool) :
    mass N (P ∘ swap) = mass N P := by
  unfold mass;rw [←transpose N (fun g => if P g then geoMass N g else 0)]
  apply totalBy
  rintro ⟨q,a,b⟩ hx
  have h := (enumMem _ _).mp hx
  obtain ⟨u,v⟩ := Port.symmetric _ _ _ _ h
  simp only [Function.comp_apply,swap,← exactWt _ _ h,← exactWt _ _ u]
  simp only [pt,v]

def both (f : G → Bool) (x : G) := f x || f (swap x)
theorem twice (N : Int) (P : G → Bool) (h : ∀ x, P x=true → P (swap x)=false) :
    mass N (both P) = 2*mass N P := by
  have eq : mass N (both P) = 1*mass N P + 1*mass N (P ∘ swap) := by
    unfold mass;rw [←linear]
    apply totalBy
    intro x _
    cases w : P x
    · simp [both,w]
    · simp [both,w,h x w]
  rw [eq,massSwap];omega

theorem disjointQ (p g r : Int) (h : allowed p g r) (x : G)
    (w : directed p r x=true) : directed p r (swap x)=false := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    simp [directed,swap,special] at w ⊢ <;> omega
theorem disjointD (p g r : Int) (h : allowed p g r) (x : G)
    (w : axial p r x=true) : axial p r (swap x)=false := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;>
    simp [axial,swap,axis5,axis7] at w ⊢ <;> grind

def pure5 (r i : Int) := if r=1 then e 5 0 i else -c 5 1 i

theorem combine5 (r N i : Int) (h : allowed 5 3 r) :
    coeff (rowsAt N) (simple 5 r mixed i) =
    20*(diff (dd 5 2 (2*r)) i * mass N (directed 5 r) +
       diff (pure5 r) i * mass N (axial 5 r)) := by
  have eq : coeff (rowsAt N) (simple 5 r mixed i) =
    (10*diff (dd 5 2 (2*r)) i)*mass N (both (directed 5 r)) +
    (10*diff (pure5 r) i)*mass N (both (axial 5 r)) := by
    unfold mass;rw [convertRows,←linear]
    apply totalBy
    rintro ⟨f,a,b⟩ _
    cases f <;> simp [simple,diff,pt,selected,pure5,background,both,axial,directed,swap] <;> grind
  rw [eq,twice _ _ (disjointQ _ _ _ h),twice _ _ (disjointD _ _ _ h)]
  grind

theorem combine7 (r N i : Int) (h : allowed 7 4 r) :
    coeff (rowsAt N) (simple 7 r mixed i) =
    28*(diff (cone7 r) i * mass N (directed 7 r) +
       diff (axial7 r) i * mass N (axial 7 r)) := by
  have eq : coeff (rowsAt N) (simple 7 r mixed i) =
    (14*diff (cone7 r) i)*mass N (both (directed 7 r)) +
    (14*diff (axial7 r) i)*mass N (both (axial 7 r)) := by
    unfold mass;rw [convertRows,←linear]
    apply totalBy
    rintro ⟨f,a,b⟩ _
    cases f <;> simp [simple,diff,pt,selected,both,axial,directed,swap] <;> grind
  rw [eq,twice _ _ (disjointQ _ _ _ h),twice _ _ (disjointD _ _ _ h)]
  grind

theorem combinePure7 (r N i : Int) :
    coeff (rowsAt N) (simple 7 r purePart i) =
    28*diff (pure7 r) i * mass N isD := by
  unfold mass;rw [convertRows,←totalMult]
  apply totalBy
  rintro ⟨f,a,b⟩ _
  cases f <;> simp [simple,diff,pt,selected,isD] <;> grind
theorem combinePure5 (r N i : Int) :
    coeff (rowsAt N) (simple 5 r purePart i) =
    20*diff (pure5 r) i * mass N isQ := by
  unfold mass;rw [convertRows,←totalMult]
  apply totalBy
  rintro ⟨f,a,b⟩ _
  cases f <;> simp [simple,diff,pt,selected,isQ,pure5] <;> grind

theorem combineZero (p r N i : Int) :
    coeff (rowsAt N) (simple p r vanishing i) = 0 := by
  unfold coeff
  generalize rowsAt N = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,ih];unfold simple diff selected
    split <;> simp
