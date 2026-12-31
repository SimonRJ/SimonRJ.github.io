import TailDigits

/-! Simultaneous packed evaluation of partition numbers and distinct
odd partition numbers. Width k uses k binary bits per coefficient. -/
namespace OPAC.Tail.Packed

def restricted (b n : Nat) := (enumP (n+b+1) n b).length

theorem restrictEq (f n b : Nat) (h : n+b<f) :
    (enumP f n b).length=restricted b n := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (unique _ _ _ h) (unique (n+b+1) n b (by omega))).mpr
  intro x
  rw [spec _ _ _ _ h,spec _ _ _ _ (by omega)]

theorem restrictStep (b n : Nat) : restricted (b+1) n=restricted b n +
    (if b+1≤n then restricted (b+1) (n-(b+1)) else 0) := by
  cases n with
  | zero => simp [restricted,enumP]
  | succ n =>
    rw [restricted,enumP,List.length_append]
    rw [restrictEq _ (n+1) b (by omega)]
    by_cases q : b≤n
    · rw [ite_eq_left q,ite_eq_left (by omega),List.length_map,restrictEq _ (n-b) _ (by omega),
        Nat.succ_sub_succ_eq_sub,Nat.add_comm]
    · simp [q]

theorem restrictAll (b n : Nat) (h : n≤b) : restricted b n=P n := by
  unfold restricted P
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (unique _ _ _ (by omega)) (ndParts n)).mpr
  intro x
  rw [spec _ _ _ _ (by omega),Port.partsEq]
  constructor
  · exact fun v => ⟨(cap v.1).1,v.2⟩
  · rintro ⟨v,g⟩
    have := widthSum x
    exact ⟨mono v (by omega),g⟩

theorem baseBound (n b : Nat) (h : 0<n) :
    restricted b n + 2^(n-b) ≤ 2^n := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n outer =>
    induction b with
    | zero =>
      cases n with
      | zero => omega
      | succ n => simp [restricted,enumP]
    | succ b ih =>
      rw [restrictStep]
      by_cases q : b+1≤n
      · rw [ite_eq_left q]
        have t : restricted (b+1) (n-(b+1)) ≤ 2^(n-(b+1)) := by
          by_cases e : n=b+1
          · subst n;simp [restricted,enumP]
          have := outer (n-(b+1)) (by omega) (b+1) (by omega)
          exact Nat.le_trans (Nat.le_add_right _ _) this
        rw [show n-b=n-(b+1)+1 by omega,Nat.pow_succ] at ih
        omega
      · rw [ite_eq_right q,show n-(b+1)=n-b by omega];omega

theorem pBound (n : Nat) : P n ≤ 2^n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    have v := baseBound (n+1) (n+1) (by omega)
    rw [restrictAll _ _ (by omega)] at v
    exact Nat.le_trans (Nat.le_add_right _ _) v

theorem sBound (n : Nat) : s n ≤ P n :=
  (ndSelf n).length_le_of_subset (fun _ h => (List.mem_filter.mp h).1)

theorem initSeries {f : Digits} (h : f 0=1) (z : ∀ i, f (i+1)=0)
    (B K : Nat) : table B K f 1 := by
  intro r _
  cases r with
  | zero => simp [Nat.mod_one]
  | succ r =>
    have t : series B f (r+1)=1 := by
      induction r with
      | zero => simp [series,h]
      | succ r ih => rw [series,z,ih (by omega),Nat.mul_zero,Nat.add_zero]
    rw [t]

def allP (B K : Nat) : Nat → Nat
| 0 => 1
| b+1 => iterateFactor B K (b+1) (allP B K b)

theorem allPSpec (B K b : Nat) (p : 1<B) : table B K (restricted b) (allP B K b) := by
  induction b with
  | zero => exact initSeries (by rfl) (fun _ => rfl) _ _
  | succ b ih =>
    rw [allP]
    exact repeatUpdate (by omega) (restrictStep b) ih (factorEq B K (b+1) _ p (by omega))

theorem allPRead (K n : Nat) (h : n<K) :
    digit (2^K) (allP (2^K) K K) n = P n := by
  have p : 1<2^K := by
    have q := Nat.pow_lt_pow_right (a:=2) (by omega) (show 0<K by omega)
    simpa using q
  have f (i : Nat) (u : i<K) : restricted K i<2^K := by
    rw [restrictAll _ _ (by omega)]
    exact Nat.lt_of_le_of_lt (pBound i) (Nat.pow_lt_pow_right (by omega) u)
  rw [digitSpec (by omega) f (allPSpec _ _ _ p) h,restrictAll _ _ (by omega)]

def allS (B K : Nat) : Nat → Nat
| 0 => 1
| b+1 =>
  let x := allS B K b
  (x+B^(2*b+1)*x)%B^K

theorem sStep (b n : Nat) : sAux (b+1) n = sAux b n +
    (if 2*b+1≤n then sAux b (n-(2*b+1)) else 0) := by
  cases n with
  | zero => simp [sAux]
  | succ n => simp [sAux]

theorem allSSpec (B K b : Nat) : table B K (sAux b) (allS B K b) := by
  induction b with
  | zero => exact initSeries (by rfl) (fun _ => rfl) _ _
  | succ b ih =>
    exact update (sStep b) ih (fun n h => ih _ (by omega)) (Nat.mod_mod _ _)

theorem sLarge (b n : Nat) (u : n≤2*b) : sAux b n=s n := by
  rw [sAuxSpec,s]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (ndBand _ _) (ndSelf _)).mpr
  intro x
  rw [memBand,memSelf]
  constructor
  · rintro ⟨a,e,t,_⟩
    exact ⟨a,e,t⟩
  · rintro ⟨a,e,t⟩
    refine ⟨a,e,t,?_⟩
    cases x with
    | nil => exact Nat.zero_le _
    | cons k l =>
      obtain ⟨_,_,_,f,_,q,_⟩ := peel a t
      rw [List.sum_cons] at e
      change k≤_
      omega

theorem allSRead (K n : Nat) (h : n<K) :
    digit (2^K) (allS (2^K) K (K/2)) n = s n := by
  have f (i : Nat) (u : i<K) : sAux (K/2) i < 2^K := by
    rw [sLarge _ _ (by omega)]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (sBound i) (pBound i))
      (Nat.pow_lt_pow_right (by omega) u)
  rw [digitSpec (Nat.pow_pos (by omega)) f (allSSpec _ _ _) h,sLarge _ _ (by omega)]

#print axioms allPRead
#print axioms allSRead
end OPAC.Tail.Packed
