import AllTypes

/-! The moment input for mixed types needs only be verified on single
blocks. The two-sided finite moment functional agrees with the actual
coefficients, including the original zero padding in reflected products. -/
namespace CoreStep
open OPAC016 RawMoments FinalCut Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ → ℕ} {S A B : Finset ℕ} {μ σ : Finset ℕ → F}

def oriented (n : ℕ → ℕ) (S : Finset ℕ) (b : Bool) := ScaleBridge.raw (turnRow n S b)

theorem reverse_oriented (n : ℕ → ℕ) (S : Finset ℕ) :
    oriented n S true = rev (mass n S) (raw n S) :=
  (rev_smooth (mass n S) (row n S)).symm

theorem oriented_product (a : Eligible n A) (b : Eligible n B) (h : Disjoint A B)
    (q : S=A∪B) (d : Bool) :
    oriented n S d = Split.product (oriented n A d) (oriented n B d) := by
  have eq : raw n S = Split.product (raw n A) (raw n B) := a.live.raw_product b.live h q
  cases d
  · exact eq
  rw [reverse_oriented,reverse_oriented,reverse_oriented,eq,q,mass_union n h,Nat.cast_add]
  exact rev_product (raw_neg n A) (raw_top a.live) (raw_neg n B) (raw_top b.live)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem coeff_mult (X Y : Row F) (s : F) (k : ℕ) : (X.mult Y s).coeff k =
    ∑ i ∈ range (k+1), X.coeff i*Y.coeff (k-i) := by
  let I := (range (k+1)).filter (fun i => i ∈ X.support ∧ k-i ∈ Y.support)
  have back : (∑ i ∈ I, X.coeff i * Y.coeff (k-i)) =
      ∑ i ∈ range (k+1), X.coeff i * Y.coeff (k-i) := by
    apply sum_subset (filter_subset _ _)
    intro j hj out
    by_cases v : j ∈ X.support
    · have t : k-j ∉ Y.support := fun e => out (mem_filter.mpr ⟨hj,v,e⟩)
      simp only [Row.coeff,if_neg t,mul_zero]
    simp only [Row.coeff,if_neg v,zero_mul]
  rw [←back,Row.coeff]
  split
  · simp only [Row.mult]
    refine sum_bij' (fun j _ => j.1) (fun i _ => (i,k-i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [mem_filter,mem_product] at h
      simp only [I,mem_filter,mem_range,show k-i=j by omega,h.1.1,h.1.2,and_self,and_true]
      omega
    · intro i h
      simp only [I,mem_filter,mem_range] at h
      exact mem_filter.mpr ⟨mem_product.mpr h.2,by dsimp only;omega⟩
    · rintro ⟨i,j⟩ h
      simp only [mem_filter] at h
      exact Prod.ext rfl (show k-i=j by omega)
    · exact fun _ _ => rfl
    · rintro ⟨i,j⟩ h
      simp only [mem_filter,mem_product] at h
      simp only [show k-i=j by omega,Row.coeff,if_pos h.1.1,if_pos h.1.2]
  · rename_i miss
    symm
    apply sum_eq_zero
    intro i h
    simp only [I,mem_filter,mem_range] at h
    exact (miss (mem_image.mpr ⟨(i,k-i),mem_product.mpr h.2, show i+(k-i)=k by omega⟩)).elim

def Represents16 (v : ZSeq) (N : ℕ) (m s : F) : Prop :=
  ∃ (ρ : F) (X : Row F), 0 < ρ ∧ X.Good ∧ X.center=m ∧ X.scale=s ∧
    X.support ⊆ range (N+1) ∧ ∀ i : ℕ, ρ*X.coeff i=(v i:F)

theorem Represents16.prod {u v : ZSeq} {i j : ℕ} {p q a b s : F}
    (x : Represents16 u i p a) (y : Represents16 v j q b)
    (hs : 0 ≤ s) (z : s^2=a^2+b^2) :
    Represents16 (Split.product u v) (i+j) (p+q) s := by
  obtain ⟨c,X,hc,hx,rfl,rfl,ix,ex⟩ := x
  obtain ⟨d,Y,hd,hy,rfl,rfl,jy,ey⟩ := y
  refine ⟨c*d,X.mult Y s,mul_pos hc hd,hx.mul hy hs z,rfl,rfl,?_,?_⟩
  · intro k hk
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hk
    obtain ⟨f,g⟩ := mem_product.mp h
    have t := mem_range.mp (ix f)
    have w := mem_range.mp (jy g)
    exact mem_range.mpr (show u+v < i+j+1 by omega)
  intro k
  rw [coeff_mult,product_nat,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,← ex,← ey]
  ring

/-- The moment bounds here are only on single lengths. The midpoint
and central comparisons still range over nonempty collections. -/
structure BlockConditions (n : ℕ → ℕ) (μ σ : Finset ℕ → F) : Prop where
  add : ∀ A B, Eligible n A → Eligible n B → Disjoint A B →
    μ (A∪B) = μ A + μ B ∧ σ (A∪B)^2 = σ A^2 + σ B^2
  nonneg : ∀ S, Eligible n S → 0 ≤ σ S
  single : ∀ S, Eligible n S → S.card ≤ 1 → ∀ d,
    Represents16 (oriented n S d) (mass n S) (loc n S d (μ S)) (σ S)
  mid : ∀ S, Eligible n S → ∀ d (ρ : F) (U : ℕ → F), 0 < ρ →
    (∀ i : ℕ, ρ*U i=(oriented n S d i:F)) →
    (∑ i ∈ range (mass n S+1), U i) = 1 →
    TailData.Midpoint U (mass n S+1) (σ S)
  anchor : ∀ S, Eligible n S → ∀ d, ∃ l h : ℤ,
    (l:F) ≥ loc n S d (μ S)+192/100*σ S ∧ l ≤ h ∧
      (h:F) ≤ loc n S d (μ S)+258/100*σ S ∧ 2*oriented n S d h ≤ oriented n S d l
  slope : ∀ S, Eligible n S → ∀ d (i : ℤ), 6/100*σ S ≤ (i:F)-loc n S d (μ S) →
    (i:F)-loc n S d (μ S) ≤ 26/10*σ S → diff (turnRow n S d) i < 0
  cc : ∀ S, Eligible n S → ∀ i : ℤ, |(i:F)+1/2-μ S| ≤ 2/10*σ S →
    row n S (i-1)+row n S (i+1) ≤ 2*row n S i

theorem BlockConditions.products (e : BlockConditions n μ σ) (v : Eligible n S) (d : Bool) :
    Represents16 (oriented n S d) (mass n S) (loc n S d (μ S)) (σ S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases le_or_gt S.card 1 with one|more
    · exact e.single S v one d
    obtain ⟨A,B,sa,sb,x,y,h,eq⟩ := breakSet v more
    obtain ⟨z,t⟩ := e.add A B x y h
    have p := (ih A sa x).prod (ih B sb y) (e.nonneg S v) (by rw [eq,t])
    have id : loc n S d (μ S) = loc n A d (μ A)+loc n B d (μ B) := by
      rw [eq,z]
      cases d
      · rfl
      simp only [loc,if_true,mass_union n h,Nat.cast_add]
      ring
    rw [oriented_product x y h eq,id,show mass n S=mass n A+mass n B by rw [eq,mass_union n h]]
    exact p

theorem BlockConditions.estimates (e : BlockConditions n μ σ) : Estimates16 n μ σ := by
  refine ⟨e.add,?_,fun S v => e.slope S v false,?_,e.cc⟩
  · intro S v d
    obtain ⟨ρ,X,hp,g,c,s,cov,ex⟩ := e.products v d
    have t := g.padded cov
    have l := g.large
    rw [c,s] at t
    rw [s] at l
    refine ⟨l,e.anchor S v d,ρ,X.coeff,hp,fun i _ => ex i,t,e.mid S v d ρ X.coeff hp ex ?_⟩
    simpa only [moment,pow_zero,mul_one] using t.zero
  intro S v i l h
  have id : (((mass n S:ℤ)-i : ℤ):F)-loc n S true (μ S) = μ S-(i:F) := by
    simp only [Int.cast_sub,Int.cast_natCast,loc,if_true];ring
  have t := e.slope S v true ((mass n S:ℤ)-i) (by rw [id];exact l) (by rw [id];exact h)
  have r := reflectDiff ((mass n S:ℤ)-1) (row n S) i
  rw [show (mass n S:ℤ)-1+1-i=(mass n S:ℤ)-i by omega] at r
  change diff (rev ((mass n S:ℤ)-1) (row n S)) ((mass n S:ℤ)-i)<0 at t
  omega

theorem allTypesBlocks (fl : ∀ x : F, ∃ k : ℤ, (k:F) ≤ x ∧ x < (k:F)+1)
    (est : ∀ m, ∃ μ σ : Finset ℕ → F, BlockConditions m μ σ)
    (one : ∀ m, Singles16 m)
    (small : ∀ n m, Valley.Partition n m → (¬∃ S, Eligible m S) → Turn (diff (actual n m)))
    (pieces : ∀ n m, Valley.Partition n m → (∃ S, Eligible m S) →
      Factors m (Valley.active n m)) : Valley.Problem := by
  apply allTypes16 fl _ one small pieces
  intro m
  obtain ⟨f,g,h⟩ := est m
  exact ⟨f,g,h.estimates⟩

#print axioms oriented_product
#print axioms coeff_mult
#print axioms Represents16.prod
#print axioms BlockConditions.products
#print axioms BlockConditions.estimates
#print axioms allTypesBlocks
end
end CoreStep
