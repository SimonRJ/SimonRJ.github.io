import NecklaceCount

/-! Enumerating the primitive colors by length and degree. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {w : Stream} {r j : ℕ}

theorem Periodic.period_iff (p : Periodic w) (r : ℕ) :
    Shift r w=w ↔ rootLength w ∣ r := by
  constructor
  · intro e
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra h
    have z := p.minimal _ (Nat.pos_of_ne_zero h) ((p.reduce r).symm.trans e)
    exact not_lt_of_ge z (Nat.mod_lt _ p.spec.1)
  rintro ⟨a,rfl⟩
  exact p.mul a

theorem Periodic.repeated (p : Periodic w) (r : ℕ) (h : Shift r w=w) :
    weight w r=ones w*(r/rootLength w) := by
  have t:=weight_mul w p.spec.2 (r/rootLength w)
  rw [Nat.mul_div_cancel' ((p.period_iff r).mp h)] at t
  exact t

def window (w : Stream) (r : ℕ) := (range r).filter w
def word (r : ℕ) (A : Finset ℕ) : Stream := fun i => i%r ∈ A

theorem window_card (w : Stream) (r : ℕ) : (window w r).card = weight w r := by
  rw [window,card_filter]
  rfl

theorem window_word (r : ℕ) (A : Finset ℕ) (sub : A ⊆ range r) :
    window (word r A) r=A := by
  ext i
  simp only [window,word,mem_filter,mem_range]
  constructor
  · rintro ⟨h,m⟩
    rwa [Nat.mod_eq_of_lt h] at m
  intro h
  have t := mem_range.mp (sub h)
  exact ⟨t,by rwa [Nat.mod_eq_of_lt t]⟩

theorem word_period (r : ℕ) (A : Finset ℕ) : Shift r (word r A)=word r A := by
  funext i
  simp only [Shift,word,Nat.add_mod_left]

theorem word_window (h : 0<r) (ret : Shift r w=w) :
    word r (window w r)=w := by
  have p : Periodic w := ⟨r,h,ret⟩
  have e (i) : Shift (i%r) w=Shift i w := by
    rw [p.reduce i,p.reduce (i%r),Nat.mod_mod_of_dvd i ((p.period_iff r).mp ret)]
  funext i
  simp only [word,window,mem_filter,mem_range,Nat.mod_lt i h,true_and]
  exact congrFun (e i) 0

def words (r j : ℕ) := (powersetCard j (range r)).image (word r)

theorem mem_words (hr : 0<r) :
    w∈words r j ↔ Shift r w=w ∧ weight w r=j := by
  constructor
  · intro h
    obtain ⟨A,t,rfl⟩ := mem_image.mp h
    obtain ⟨sub,m⟩ := mem_powersetCard.mp t
    exact ⟨word_period _ _,by rw [←window_card,window_word _ _ sub,m]⟩
  rintro ⟨ret,t⟩
  refine mem_image.mpr ⟨window w r,mem_powersetCard.mpr ⟨filter_subset _ _,?_⟩,word_window hr ret⟩
  rwa [window_card]

theorem words_card (r j : ℕ) : (words r j).card = r.choose j := by
  rw [words,card_image_of_injOn,card_powersetCard,card_range]
  intro A hA B hB e
  have h := congrArg (fun w => window w r) e
  dsimp only at h
  rwa [window_word _ _ (mem_powersetCard.mp hA).1,window_word _ _ (mem_powersetCard.mp hB).1] at h

def nameOf (w : Stream) : Color :=
  if p : Periodic w then Color.ofWord p else Color.ofWord (w:=word 1 ∅) ⟨1,by decide,word_period _ _⟩

theorem Periodic.name (p : Periodic w) : (nameOf w).val=necklace w := by
  rw [nameOf,dif_pos p];rfl

def colors (r j : ℕ) : Finset Color :=
  if r=0 then ∅ else ((words r j).filter (fun w => rootLength w=r)).image nameOf

theorem mem_colors {c : Color} : c∈colors r j ↔ c.val.card=r ∧ load c.val=j := by
  by_cases h : r=0
  · subst r
    simp [colors,c.positive.ne']
  rw [colors,if_neg h]
  constructor
  · intro m
    obtain ⟨w,t,rfl⟩ := mem_image.mp m
    obtain ⟨t,q⟩ := mem_filter.mp t
    obtain ⟨ret,jw⟩ := (mem_words (Nat.pos_of_ne_zero h)).mp t
    have p : Periodic w := ⟨r,Nat.pos_of_ne_zero h,ret⟩
    rw [p.name,p.necklace_size,p.necklace_load,ones,q,jw]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  obtain ⟨w,p,e⟩ := c.property
  rw [e,p.necklace_size] at a
  rw [e,p.necklace_load] at b
  refine mem_image.mpr ⟨w,mem_filter.mpr ⟨(mem_words (Nat.pos_of_ne_zero h)).mpr ?_,a⟩,?_⟩
  · rw [←a]
    exact ⟨p.spec.2,b⟩
  exact Subtype.ext (p.name.trans e.symm)

def primWords (r j : ℕ) := (colors r j).biUnion fun c => c.val

theorem mem_primWords :
    w ∈ primWords r j ↔ Periodic w ∧ rootLength w=r ∧ ones w=j := by
  rw [primWords,mem_biUnion]
  constructor
  · rintro ⟨c,m,h⟩
    obtain ⟨p,e⟩ := Color.info h
    have t:=mem_colors.mp m
    rw [←e,p.necklace_size,p.necklace_load] at t
    exact ⟨p,t⟩
  rintro ⟨p,t⟩
  refine ⟨Color.ofWord p,mem_colors.mpr ?_,p.member⟩
  change (necklace w).card=r ∧ load (necklace w)=j
  rwa [p.necklace_size,p.necklace_load]

theorem primWords_card (r j : ℕ) : (primWords r j).card = r*(colors r j).card := by
  rw [primWords,card_biUnion]
  · rw [sum_congr rfl (g:=fun _ => r) (fun _ h => (mem_colors.mp h).1),sum_const,smul_eq_mul,mul_comm]
  intro c _ d _ neq
  exact disjoint_left.mpr (fun _ h h' => neq (Color.unique h h'))

def repeats (r j : ℕ) :=
  (range (r+1)).filter fun d => 0<d ∧ d∣r ∧ d∣j

theorem mem_repeats (hr : 0<r) {d : ℕ} :
    d∈repeats r j ↔ 0<d ∧ d∣r ∧ d∣j := by
  refine ⟨fun m => (mem_filter.mp m).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hr h.2.1))

theorem words_union (hr : 0<r) (j : ℕ) :
    words r j = (repeats r j).biUnion fun d => primWords (r/d) (j/d) := by
  ext w
  rw [mem_words hr,mem_biUnion]
  constructor
  · rintro ⟨ret,t⟩
    have p : Periodic w := ⟨r,hr,ret⟩
    have dvd := (p.period_iff r).mp ret
    have pos := Nat.div_pos (Nat.le_of_dvd hr dvd) p.spec.1
    have jv := (p.repeated _ ret).symm.trans t
    refine ⟨r/rootLength w,(mem_repeats hr).mpr ⟨pos,Nat.div_dvd_of_dvd dvd,?_⟩,mem_primWords.mpr ⟨p,?_,?_⟩⟩
    · rw [←jv]
      exact dvd_mul_left _ _
    · conv_rhs => lhs;rw [←Nat.mul_div_cancel' dvd]
      rw [Nat.mul_div_cancel _ pos]
    · conv_rhs => lhs;rw [←jv]
      rw [Nat.mul_div_cancel _ pos]
  rintro ⟨d,hd,m⟩
  obtain ⟨_,dr,dj⟩ := (mem_repeats hr).mp hd
  obtain ⟨p,q,b⟩ := mem_primWords.mp m
  have e : rootLength w*d=r := by rw [q,Nat.div_mul_cancel dr]
  have f := p.mul d
  have g := weight_mul w p.spec.2 d
  rw [e] at f g
  exact ⟨f,g.trans (show ones w*d=j by rw [b,Nat.div_mul_cancel dj])⟩

theorem primitive_recurrence (hr : 0<r) (j : ℕ) :
    r.choose j = ∑ d ∈ repeats r j, (r/d) * (colors (r/d) (j/d)).card := by
  rw [←words_card,words_union hr,card_biUnion]
  · simp only [primWords_card]
  intro d hd e he neq
  apply disjoint_left.mpr
  intro w m n
  obtain ⟨p,q,_⟩ := mem_primWords.mp m
  have a := (mem_primWords.mp n).2.1
  apply neq
  apply Nat.eq_of_mul_eq_mul_left p.spec.1
  calc
    _ = r := by rw [q,Nat.div_mul_cancel ((mem_repeats hr).mp hd).2.1]
    _ = _ := by rw [a,Nat.div_mul_cancel ((mem_repeats hr).mp he).2.1]

#print axioms mem_colors
#print axioms words_union
#print axioms primWords_card
#print axioms primitive_recurrence
end
end Valley
