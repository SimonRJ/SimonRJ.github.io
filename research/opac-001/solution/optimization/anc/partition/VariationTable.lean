import VariationInventory
namespace OPAC.Variation
set_option maxRecDepth 160000
set_option maxHeartbeats 160000000

def ways : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | _+1,0,_,l => if l=0 then 1 else 0
  | _+1,_+1,0,_ => 0
  | _+1,_+1,_+1,0 => 0
  | f+1,n+1,b+1,l+1 =>
    if n<l ∨ (b+1)*(l+1)<n+1 then 0 else
    (if b≤n then ways f (n-b) (b+1) l else 0) + ways f (n+1) b (l+1)

def mult (n : Nat) (m : Int) :=
  (((List.range n).map (fun (j : Nat) => if m ≤ j then ways (n*2) (n-(j+1)) (j+1) ((j:Int)-m).toNat else 0)).sum:Int)

def upperCount (p r b : Int) (n : Nat) :=
  (((List.range (n*2+1)).map (fun (i : Nat) =>
    let m := (i:Int)-n
    let t := max (2-(n:Int)) (min ((n:Int)-2) m)
    if t%p=r%p ∧ b≤t then mult n m else 0))).sum

def inter (n : Nat) (p : Int) (k : Nat) :=
  (List.range (2*k-1)).map fun (t : Nat) =>
    let j := 2-(n:Int)+p*(t+1:Int)
    upperCount p (j-1) (j+p-1) n - upperCount p j (j+p) n

private theorem box {b : Nat} {x : Shape} (v : Valid b x) :
    x.length ≤ x.sum ∧ x.sum ≤ b*x.length := by
  induction x generalizing b with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨p,h,z⟩ := v
    obtain ⟨c,d⟩ := ih z
    have w := Nat.mul_le_mul_right xs.length h
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem waysSpec (f n b l : Nat) (u : n+b<f) :
    ways f n b l=((enumP f n b).filter (fun x => decide (x.length=l))).length := by
  induction f generalizing n b l with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero =>
      cases l <;> simp [ways,enumP]
    | succ n =>
      cases b with
      | zero => simp [ways,enumP]
      | succ b =>
        cases l with
        | zero =>
          rw [ways]
          symm
          apply List.length_eq_zero_iff.mpr
          apply List.filter_eq_nil_iff.mpr
          intro x m a
          have s := (spec _ _ _ _ u).mp m
          have := box s.1
          have h := of_decide_eq_true a
          rw [h,Nat.mul_zero] at this
          omega
        | succ l =>
          rw [ways]
          split
          · symm
            apply List.length_eq_zero_iff.mpr
            apply List.filter_eq_nil_iff.mpr
            intro x m a
            have s := (spec _ _ _ _ u).mp m
            have := box s.1
            rw [of_decide_eq_true a] at this
            omega
          · rw [enumP,List.filter_append,List.length_append,ih (n+1) b (l+1) (by omega)]
            split
            · rw [ih _ _ _ (by omega),List.filter_map,List.length_map]
              simp [Function.comp_def]
            · simp

private theorem fuel (n b f g : Nat) (u : n+b<f) (v : n+b<g) (pred : Shape → Bool) :
    ((enumP f n b).filter pred).length=((enumP g n b).filter pred).length := by
  have h : (enumP f n b).Perm (enumP g n b) := by
    rw [List.perm_ext_iff_of_nodup (unique _ _ _ u) (unique _ _ _ v)]
    exact fun x => (spec _ _ _ x u).trans (spec _ _ _ x v).symm
  exact (h.filter _).length_eq

private theorem first (n b f : Nat) (m : Int) (u : n+(b+1)<f) :
    ((((enumP f n (b+1)).map ((b+1)::·)).filter fun x => decide (rank x=m)).length)=
    if m ≤ (b:Int) then ways ((n+(b+1))*2) n (b+1) ((b:Int)-m).toNat else 0 := by
  rw [List.filter_map,List.length_map]
  split
  · rw [waysSpec _ _ _ _ (by omega),←fuel _ _ f ((n+(b+1))*2) u (by omega)]
    congr 1
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    change decide (rank ((b+1)::x)=m)=true ↔ decide (x.length=((b:Int)-m).toNat)=true
    simp [rank]
    omega
  · rw [List.length_eq_zero_iff]
    apply List.filter_eq_nil_iff.mpr
    intro x _
    change ¬ decide (rank ((b+1)::x)=m)=true
    simp [rank]
    omega

private theorem sumRows (n b f : Nat) (m : Int) (u : n+1+b<f) (q : b≤n+1) :
    ((enumP f (n+1) b).filter (fun x => decide (rank x=m))).length =
      ((List.range b).map (fun (j : Nat) =>
         if m ≤ j then ways ((n+1)*2) (n+1-(j+1)) (j+1) ((j:Int)-m).toNat else 0)).sum := by
  induction b generalizing f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => simp [enumP]
  | succ b ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [enumP,ite_eq_left (show b≤n by omega),List.filter_append,List.length_append,
          ih f (by omega) (by omega),first _ _ _ _ (by omega),List.range_succ,List.map_append,
          List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      rw [show n-b+(b+1)=n+1 by omega,show n+1-(b+1)=n-b by omega,Nat.add_comm];simp

theorem multSpec (n : Nat) (m : Int) (g : 0<n) :
    mult n m=(((parts n).filter fun x => decide (rank x=m)).length:Int) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold parts mult
    rw [sumRows _ _ _ _ (by omega) (by omega)]

private def tally (xs : List Shape) (n : Nat) (f : Int → Bool) (i : Nat) : Int :=
  let m := (i:Int)-n
  if f m then ((xs.filter (fun x => decide (rank x=m))).length:Int) else 0

private theorem addShape (xs : List Shape) (n : Nat) (f : Int → Bool)
    (x : Shape) (k : Nat) (b : -(n:Int)≤rank x) :
    ((List.range k).map (tally (x::xs) n f)).sum =
      ((List.range k).map (tally xs n f)).sum +
      if rank x + n < k ∧ f (rank x) then 1 else 0 := by
  induction k with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.sum_nil]
    split <;> omega
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    have u : tally (x::xs) n f k=tally xs n f k+
        if rank x=(k:Int)-n ∧ f (rank x) then 1 else 0 := by
      by_cases q : rank x=(k:Int)-n
      · simp [tally,q]
        split <;> omega
      · simp [tally,q]
    rw [u]
    cases g : f (rank x) <;> simp <;> (split <;> split <;> split <;> omega)

private theorem tallied (xs : List Shape) (n : Nat) (f : Int → Bool)
    (m : ∀ x∈xs, -(n:Int)≤rank x ∧ rank x≤(n:Int)) :
    ((List.range (n*2+1)).map (tally xs n f)).sum =
    ((xs.filter (fun x => f (rank x))).length:Int) := by
  induction xs with
  | nil =>
    have z (k : Nat) : ((List.range k).map (tally [] n f)).sum=0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ,List.map_append,List.sum_append,ih]
        simp [tally]
    rw [z]
    simp
  | cons x xs ih =>
    have v := m x (by simp)
    rw [addShape _ _ _ _ _ v.1,ih (fun t u => m t (List.mem_cons_of_mem _ u))]
    have l : rank x+n < ((n*2+1:Nat):Int) := by omega
    cases g : f (rank x) <;> simp [g] <;> omega

def clip (n : Nat) (m : Int) := max (2-(n:Int)) (min ((n:Int)-2) m)

def modified (n : Nat) := (parts n).map fun x => clip n (rank x)

theorem upperSpec (n : Nat) (p r b : Int) (g : 4≤n) :
    upperCount p r b n=upper p r b (modified n) := by
  let f := fun m => decide ((clip n m)%p=r%p ∧ b≤clip n m)
  have v := tallied (parts n) n f (by
    intro x m;have := extremeShapes g m;omega)
  unfold upper modified
  rw [List.filter_map,List.length_map]
  refine Eq.trans ?_ v
  unfold upperCount
  congr 1
  apply List.map_congr_left
  intro i _
  unfold tally
  dsimp only [f]
  rw [multSpec _ _ (by omega)]
  simp only [decide_eq_true_eq]
  rfl

def coeff (p j : Int) (xs : List Int) := upper p (j-1) (j+p-1) xs-upper p j (j+p) xs

theorem interSpec (n : Nat) (p : Int) (k : Nat) (g : 4≤n) :
    inter n p k = (List.range (2*k-1)).map (fun (t : Nat) =>
      coeff p (2-(n:Int)+p*(t+1:Int)) (modified n)) := by
  unfold inter
  apply List.map_congr_left
  intro t _
  dsimp only [coeff]
  rw [upperSpec _ _ _ _ g,upperSpec _ _ _ _ g]

#print axioms waysSpec
#print axioms multSpec
#print axioms upperSpec
#print axioms interSpec
end OPAC.Variation
