import BoundExec
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.Variation.Perm OPAC.Variation
noncomputable section
open Classical
variable {r : Bool} {n h : Nat} {e : Int}

theorem setting (v : 2≤n) (p : 0<h) (c : Coefficients (world r v) h e) : Setting r n h := by
  obtain ⟨B,l,g,t⟩ := available v c
  have z : (PartitionDP.preload r n).1.length=n+2 := by
    rw [(PartitionDP.histogram r n).1];simp [PartitionDP.keys]
  exact ⟨v,p,(inventory (checked p z l g t)).balance p⟩

theorem boundedBent (v : 2≤n) (c : Coefficients (world r v) h e) :
    ∃ T M, limit T M ∧ ((Fibre.raw T M).length:Int)=e ∧
      ∀ b∈board r n h, b.bent=true → (b.count:Int)≤T b.i := by
  obtain ⟨C,T,N,M,s,t,a,b,q,w,y⟩ := c
  have f : finite (OPAC.Variation.Perm.combine C T) := by
    refine ⟨N+M+1,?_⟩
    intro i u
    rw [OPAC.Variation.Perm.combine,a.lim i (by omega),b.lim (i+1) (by omega),b.lim i (by omega),b.lim (i-1) (by omega)]
    rfl
  have z : limit (world r v).n n := by
    rw [census r v];apply finiteMass;rw [(PartitionDP.histogram r n).1];simp [PartitionDP.keys]
  have g := support f q z (centerSymm _ h 1 (by decide) f q)
  refine ⟨T,M,b.lim,?_,?_⟩
  · have u := (familyData b).2.2
    rw [y] at u
    change (((Fibre.raw T M).attachWith _ _).length:Int)=e at u
    simpa using u
  rw [census] at q
  rw [fixedMass] at w
  unfold board
  rw [listed g q]
  intro d m j
  obtain ⟨i,_,l⟩ := List.mem_flatMap.mp m
  have t := adjacentBound a b _ i (show (get (PartitionDP.preload r n).1 0:Int)≤C 0+T 0 by
    have := a.cap;have := b.cap;omega) (i+1) (by omega)
  have u := b.pos i
  have x := b.pos (i+1)
  simp only [rowsFor,plan,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl
  · contradiction
  · dsimp only;omega

namespace Setting
variable (s : Setting r n h)
include s
theorem highBound (c : Coefficients (world r s.big) h e) :
    num (world r s.big).toEnum (fun x => diff (world r s.big) s.perm x=modulus h+1)≤e := by
  obtain ⟨T,M,lim,g,t⟩ := boundedBent s.big c
  rw [numLen,←g]
  apply Int.ofNat_le.mpr
  apply smaller _ ((world r s.big).nodup.filter _) _
    (fun x y => ∃ b∈board r n h, b.bent=true ∧ b.i=y.1 ∧
      position h (board r n h) b (b.i-h-1) y.2=address r n x.val)
  · intro x u
    simp only [List.mem_filter,decide_eq_true_eq] at u
    obtain ⟨b,m,j,a,v,q⟩ := s.large x u.2
    have z := t b m j
    exact ⟨(b.i,a),(rawMem lim _).mpr (by dsimp;omega),b,m,j,rfl,q⟩
  · rintro x y z ⟨b,m,j,i,w⟩ ⟨d,k,p,q,l⟩
    have u := uniqueTag (board r n h) (distinctDeck _ _ _) b d m k (i.trans q.symm) (j.trans p.symm)
    subst d
    exact s.extAddr _ _ (w.symm.trans l)

theorem optimal (big : 2≤h) (c : Coefficients (world r s.big) h e) (lo : Lower s.laws e) :
    Attains s.laws e := by
  have z := price _ _ _ big s.laws s.jumps
  have u := s.highBound c
  have g : 0<2*(modulus h-1) := by unfold modulus Variation.Perm.period;omega
  have t := Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add_left u (((world r s.big).all.length:Int)/modulus h)) (Int.le_of_lt g)
  have eq := Int.le_antisymm (Int.le_trans (Int.le_of_eq z) t) lo.2.2.1
  have k := charge big s.laws
  rw [eq] at k
  have p := Int.le_of_mul_le_mul_left k g
  have a := lo.2.2.2 s.spread
  exact ⟨s.spread,s.jumps,by omega,eq⟩
end Setting
end
#print axioms Setting.optimal
end OPAC.Engine
