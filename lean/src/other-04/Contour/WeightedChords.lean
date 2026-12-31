import FirstFailure
import Contour.SparseComparison

/-!
# Embedding the exceptional-label energy in the selected torus edges

All labels have global ordinals. A later outlier contributes exactly once
for each earlier endpoint. The normalisation kap is the one in
Tilt.Sweep.surplus.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Later
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Later
open Tilt Tilt.Sweep Tilt.Pairs Tilt.Damping

variable {N M r L : ℕ} {n : ℕ → ℕ} {b : Labels}
    {ρ : Radii} {x : T r} {d : ℕ → ℝ} {P : Finset (Edge r)}
    {a R : Edge r → ℝ} {idx : ℕ → Fin r}

abbrev Tag := Σ _l : ℕ, ℕ × ℕ

def tags (N L : ℕ) (n : ℕ → ℕ) (b : Labels) : Finset Tag :=
  (range L).sigma (fun l => b l ×ˢ range (prior N n l))

def edgeOf (idx : ℕ → Fin r) (q : Tag) : Edge r := (idx q.2.1,idx q.2.2)

def nodes (ρ : Radii) (x : T r) (idx : ℕ → Fin r) (i : ℕ) : ℂ :=
  (directions ρ x (idx i)).val

theorem tags_mem (l i j : ℕ) :
    (⟨l,(i,j)⟩ : Tag) ∈ tags N L n b ↔ l < L ∧ i ∈ b l ∧ j < prior N n l := by
  simp [tags]

/-- Only the later coordinate determines the block. -/
theorem distinct_tags (rank : prior N n L ≤ r)
    (localLabel : ∀ l < L, ∀ i ∈ b l, prior N n l ≤ i ∧ i < prior N n (l+1))
    (indexing : ∀ i < r, (idx i).val = i) :
    Set.InjOn (edgeOf idx) (tags N L n b : Set Tag) := by
  rintro ⟨l,i,j⟩ hl ⟨k,u,v⟩ hk eq
  obtain ⟨hl,hi,hj⟩ := (tags_mem l i j).mp hl
  obtain ⟨hk,hu,hv⟩ := (tags_mem k u v).mp hk
  obtain ⟨il,ir⟩ := localLabel l hl i hi
  obtain ⟨ul,ur⟩ := localLabel k hk u hu
  have lcap : prior N n (l+1) ≤ r := (prior_mono hl).trans rank
  have kcap : prior N n (k+1) ≤ r := (prior_mono hk).trans rank
  have first : idx i = idx u := congrArg Prod.fst eq
  have second : idx j = idx v := congrArg Prod.snd eq
  have ei : i = u := (indexing i (by omega)).symm.trans
    ((congrArg Fin.val first).trans (indexing u (by omega)))
  have ej : j = v := (indexing j (by omega)).symm.trans
    ((congrArg Fin.val second).trans (indexing v (by omega)))
  have el : l = k := by
    rcases lt_trichotomy l k with lt|e|gt
    · have p : prior N n (l+1) ≤ prior N n k := prior_mono lt
      omega
    · exact e
    · have p : prior N n (k+1) ≤ prior N n l := prior_mono gt
      omega
  subst k
  subst u
  subst v
  rfl

theorem edge_weight (ρ : Radii) (x : T r) (idx : ℕ → Fin r) (l i j : ℕ)
    (hδ : (rt M)^(a (idx i,idx j)) = d l)
    (hR : R (idx i,idx j) = (prior N n l : ℝ)) :
    angular N n (rt M) d (nodes ρ x idx) l i j * kap =
      surplus (angle ρ x (idx i,idx j)) ((rt M)^(a (idx i,idx j))) M (R (idx i,idx j)) := by
  have eq := Damping.dist (directions ρ x) (idx i) (idx j) 1
  simp only [Chord.D,pow_one] at eq
  simp only [angular,nodes,surplus,V,U,angle,hδ,hR,eq,div_pow]
  ring

theorem surplus_nonnegative (z : Chord.Circle) (δ : ℝ) (m : ℕ) (c : ℝ) :
    0 ≤ surplus z δ m c := by
  have h : 0 ≤ ‖z.val-1‖^2 / δ^2 := by positivity
  unfold surplus V U
  have hm := rt_nonneg m
  exact mul_nonneg kap_pos.le (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right h))
    (mul_nonneg (by positivity) (le_min zero_le_one h)))

theorem subenergy (ρ : Radii) (x : T r)
    (rank : prior N n L ≤ r)
    (localLabel : ∀ l < L, ∀ i ∈ b l, prior N n l ≤ i ∧ i < prior N n (l+1))
    (indexing : ∀ i < r, (idx i).val = i)
    (links : ∀ l < L, ∀ i ∈ b l, ∀ j < prior N n l, (idx i,idx j) ∈ P ∧
      (rt M)^(a (idx i,idx j)) = d l ∧ R (idx i,idx j) = (prior N n l : ℝ)) :
    Later.total N n (angular N n (rt M) d (nodes ρ x idx)) b L * kap ≤
      ∑ e ∈ P, surplus (angle ρ x e) ((rt M)^(a e)) M (R e) := by
  let w (e : Edge r) := surplus (angle ρ x e) ((rt M)^(a e)) M (R e)
  have sub : (tags N L n b).image (edgeOf idx) ⊆ P := by
    intro e he
    obtain ⟨⟨l,i,j⟩,ht,rfl⟩ := mem_image.mp he
    obtain ⟨hl,hi,hj⟩ := (tags_mem l i j).mp ht
    exact (links l hl i hi j hj).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun e _ _ => surplus_nonnegative _ _ _ _))
  rw [sum_image (distinct_tags rank localLabel indexing)]
  unfold tags Later.total
  rw [sum_sigma,sum_mul]
  refine le_of_eq (sum_congr rfl (fun l hl => ?_))
  rw [sum_product,sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  unfold Later.cost
  rw [sum_mul]
  refine sum_congr rfl (fun j hj => ?_)
  have h := links l (mem_range.mp hl) i hi j (mem_range.mp hj)
  exact edge_weight ρ x idx l i j h.2.1 h.2.2

end Contour.Torus.Iterated.Later
