import InventoryProduct

/-! Occupancy assignments for disjoint sets of cycle lengths split and
join without interference, preserving mass, charge and type. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n t N k a b : ℕ} {m u : ℕ → ℕ} {f g : Label → ℕ}

def Apart (m u : ℕ → ℕ) := ∀ d, m d=0 ∨ u d=0

theorem Apart.flip (h : Apart m u) : Apart u m := fun d => (h d).symm

def portion (m : ℕ → ℕ) (f : Label → ℕ) (l : Label) :=
  if m l.length=0 then 0 else f l

theorem slots_mono (h : n≤N) : slots n ⊆ slots N := by
  intro l m
  obtain ⟨a,b⟩ := mem_slots.mp m
  exact mem_slots.mpr ⟨a,by omega⟩

theorem Allowed.lift (h : Allowed n f) (le : n≤N) : Allowed N f :=
  ⟨fun l out => h.1 l (fun t => out (slots_mono le t)),h.2⟩

theorem Allowed.lift_mass (h : Allowed n f) (le : n≤N) :
    slotMass N f = slotMass n f := by
  symm
  exact sum_subset (slots_mono le) (fun l _ out => by rw [h.1 l out,zero_mul])

theorem Allowed.lift_charge (h : Allowed n f) (le : n≤N) :
    slotCharge N f = slotCharge n f := by
  symm
  exact sum_subset (slots_mono le) (fun l _ out => by rw [h.1 l out,zero_mul])

theorem Allowed.lift_type (h : Allowed n f) (le : n≤N) :
    slotType N f = slotType n f := by
  funext d
  symm
  exact sum_subset (slots_mono le) (fun l _ out => by rw [h.1 l out];simp)

theorem Allowed.entry (h : Allowed n f) (e : slotType n f=m) (l : Label) :
    f l≤m l.length := by
  by_cases s : l∈slots n
  · have v := single_le_sum (f:=fun x => if x.length=l.length then f x else 0)
      (fun _ _ => Nat.zero_le _) s
    simp only [if_pos rfl] at v
    rw [←e]
    exact v
  rw [h.1 _ s]
  exact Nat.zero_le _

theorem portion_add (h : Apart m u) (hf : Allowed n f) (ef : slotType n f=m)
    (hg : Allowed t g) (eg : slotType t g=u) : portion m (f+g)=f := by
  funext l
  have x:=hf.entry ef l
  have y:=hg.entry eg l
  have z:=h l.length
  rw [portion,Pi.add_apply]
  split <;> omega

theorem join_allowed (h : Apart m u) (hf : Allowed n f) (ef : slotType n f=m)
    (hg : Allowed t g) (eg : slotType t g=u) (i : n≤N) (j : t≤N) :
    Allowed N (f+g) := by
  constructor
  · intro l out
    rw [Pi.add_apply,(hf.lift i).1 l out,(hg.lift j).1 l out,zero_add]
  intro l odd
  have x:=hf.entry ef l
  have y:=hg.entry eg l
  have z:=h l.length
  have a:=hf.2 l odd
  have b:=hg.2 l odd
  rw [Pi.add_apply]
  omega

theorem join_charge (hf : Allowed n f) (hg : Allowed t g) (i : n≤N) (j : t≤N) :
    slotCharge N (f+g)=slotCharge n f+slotCharge t g := by
  rw [←hf.lift_charge i,←hg.lift_charge j]
  simp only [slotCharge,Pi.add_apply,add_mul,sum_add_distrib]

theorem join_mass (hf : Allowed n f) (hg : Allowed t g) (i : n≤N) (j : t≤N) :
    slotMass N (f+g)=slotMass n f+slotMass t g := by
  rw [←hf.lift_mass i,←hg.lift_mass j]
  simp only [slotMass,Pi.add_apply,add_mul,sum_add_distrib]

theorem join_type (hf : Allowed n f) (hg : Allowed t g) (i : n≤N) (j : t≤N) :
    slotType N (f+g)=slotType n f+slotType t g := by
  rw [←hf.lift_type i,←hg.lift_type j]
  funext d
  rw [Pi.add_apply,slotType,slotType,slotType,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [Pi.add_apply]
  split <;> simp

theorem portion_allowed (p : Partition n m) (h : Allowed N f) :
    Allowed n (portion m f) := by
  constructor
  · intro l out
    unfold portion
    split
    · rfl
    rename_i e
    have le : l.length≤n+1 := le_of_not_gt (fun t => e (p.2.1 _ t))
    apply h.1
    intro t
    exact out (mem_slots.mpr ⟨(mem_slots.mp t).1,le⟩)
  intro l odd
  unfold portion
  split
  · omega
  exact h.2 l odd

theorem portion_type (p : Partition n m) (h : Apart m u) (hf : Allowed N f)
    (e : slotType N f=m+u) (le : n≤N) : slotType n (portion m f)=m := by
  rw [←(portion_allowed p hf).lift_type le]
  funext d
  have v := congrFun e d
  rw [Pi.add_apply] at v
  by_cases z : m d=0
  · rw [z,slotType]
    apply sum_eq_zero
    intro l _
    split
    · rename_i t
      rw [portion,t,if_pos z]
    rfl
  have u0:=(h d).resolve_left z
  rw [u0,add_zero] at v
  apply Eq.trans _ v
  apply sum_congr rfl
  intro l _
  split
  · rename_i t
    rw [portion,t,if_neg z]
  rfl

theorem portion_sum (h : Apart m u) (hf : Allowed N f) (e : slotType N f=m+u) :
    portion m f + portion u f = f := by
  funext l
  have x:=hf.entry e l
  have y:=h l.length
  rw [Pi.add_apply] at x
  rw [Pi.add_apply,portion,portion]
  split_ifs <;> omega

def subassignment (p : Partition n m) (h : Apart m u) (hf : Allowed N f)
    (e : slotType N f=m+u) (le : n≤N) :
    Assignment n m (slotCharge n (portion m f)) :=
  ⟨portion m f,portion_allowed p hf,by
    rw [←mass_from_type,portion_type p h hf e le]
    exact p.2.2,rfl,portion_type p h hf e le⟩

def combine (h : Apart m u) (x : Assignment n m a) (y : Assignment t u b) :
    Assignment (n+t+1) (m+u) (a+b) :=
  ⟨x.val+y.val,by
    obtain ⟨hx,mx,cx,tx⟩ := x.property
    obtain ⟨hy,my,cy,ty⟩ := y.property
    have i : n≤n+t+1 := by omega
    have j : t≤n+t+1 := by omega
    rw [join_mass hx hy i j,join_charge hx hy i j,join_type hx hy i j,mx,my,cx,cy,tx,ty]
    exact ⟨join_allowed h hx tx hy ty i j,by omega,rfl,rfl⟩⟩

#print axioms portion_sum
#print axioms subassignment
#print axioms combine
end
end Valley
