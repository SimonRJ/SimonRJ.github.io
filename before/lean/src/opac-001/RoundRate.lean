import Direct
namespace OPAC.Strip
variable {X : Type} {d : Nat} {P : X → Prop} {c : X → Int}
variable (a : Net P c d)
def proposal (x : X) := a.run (x,0)
theorem receiver (h : 0<d) (x : X) (v : P x) (z : c x%2=0) :
    let y := (proposal a x).1
    P y ∧ hit a y ∧ c y%2 ≠ 0 ∧ (proposal a x).2 < d := by
  obtain ⟨⟨b,l⟩,e,t⟩ := a.spec (x,0) ⟨v,h⟩
  let y := (proposal a x).1
  have odd : c y%2≠0 := by rw [←z];exact t
  have w := (a.spec (y,port a y) ⟨b,legal a h y⟩).2.2
  change c (out a y)%2 ≠ c y%2 at w
  have eq : port a (out a y)=0 := ite_eq_left (by omega : c (out a y)%2=0)
  refine ⟨b,?_,odd,l⟩
  change (a.run (y,port a y)).2 = port a (out a y)
  rw [eq]
  unfold port
  rw [ite_eq_right odd]
  generalize f : List.find? _ _ = u
  cases u with
  | none =>
    have q := List.find?_eq_none.mp f (proposal a x).2 (List.mem_range.mpr l)
    have r : (a.run (y,(proposal a x).2)).2=0 := congrArg Prod.snd e
    simp [r] at q
  | some j => have r := List.find?_some f; exact eq_of_beq r

def ticket (x : X) := (out a (proposal a x).1,(proposal a x).2)
theorem capacity (h : 0<d) (L : List X) (nd : L.Nodup)
    (all : ∀ x, x ∈ L ↔ P x ∧ c x%2=0) :
    L.length ≤ (L.filter fun x => decide (hit a x)).length * d := by
  let K := L.filter fun x => decide (hit a x)
  let slots := K.flatMap fun x => (List.range d).map (Prod.mk x)
  have len : slots.length = K.length*d := by
    unfold slots
    induction K with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  have win (x : X) (v : x ∈ L) :
      (ticket a x).1 ∈ K ∧ (ticket a x).2 < d ∧
      out a (ticket a x).1 = (proposal a x).1 := by
    obtain ⟨u,z⟩ := (all x).mp v
    obtain ⟨b,t,w,l⟩ := receiver a h x u z
    obtain ⟨q,i,e,g⟩ := pair a h _ b t
    change c (proposal a x).1 % 2 ≠ 0 at w
    have even : c (out a (proposal a x).1)%2=0 := by omega
    exact ⟨List.mem_filter.mpr ⟨(all _).mpr ⟨q,even⟩,decide_eq_true i⟩,l,e⟩
  have inj : (L.map (ticket a)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y u v ne eq
    apply ne
    have same : proposal a x = proposal a y :=
      Prod.ext (by rw [←(win x u).2.2,←(win y v).2.2,eq]) (show (ticket a x).2 = (ticket a y).2 from congrArg Prod.snd eq)
    have back (x : X) (m : x ∈ L) : a.run (proposal a x)=(x,0) :=
      (a.spec (x,0) ⟨((all x).mp m).1,h⟩).2.1
    exact congrArg Prod.fst ((back x u).symm.trans ((congrArg a.run same).trans (back y v)))
  have sub : L.map (ticket a) ⊆ slots := by
    intro z v
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp v
    exact List.mem_flatMap.mpr ⟨_,(win x u).1,List.mem_map.mpr ⟨_,List.mem_range.mpr (win x u).2.1,rfl⟩⟩
  simpa only [List.length_map,len] using inj.length_le_of_subset sub

theorem decay {d : Nat} (m : Nat → Nat)
    (mono : ∀ i, m (i+1) ≤ m i)
    (step : ∀ i, m i ≤ (m i - m (i+1))*d) (k : Nat) :
    m k * d^k ≤ m 0 * (d-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := step k
    have r : m (k+1)*d ≤ m k*(d-1) := by
      rw [Nat.sub_mul] at s
      rw [Nat.mul_sub,Nat.mul_one]
      by_cases z : m k=0
      · have := mono k; simp [z] at this; simp [this]
      omega
    rw [Nat.pow_succ',Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ r) (by rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ ih)

def offers (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => offers m k + m k

theorem totalOffers {d : Nat} (m : Nat → Nat)
    (mono : ∀ i, m (i+1) ≤ m i)
    (step : ∀ i, m i ≤ (m i - m (i+1))*d) (k : Nat) :
    offers m k + m k*d ≤ m 0*d := by
  induction k with
  | zero => simp [offers]
  | succ k ih =>
    have s := step k
    have u := Nat.mul_le_mul_right d (mono k)
    rw [Nat.sub_mul] at s
    rw [offers]
    omega
#print axioms capacity
#print axioms decay
#print axioms totalOffers
end OPAC.Strip
