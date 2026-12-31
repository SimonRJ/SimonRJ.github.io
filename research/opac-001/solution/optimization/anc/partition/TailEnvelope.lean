import TailRecurrence

/-! A uniform bound for a periodic polynomial. Absolute coefficients
are evaluated at 1000. A period block of degree at most four and
absolute weight W contributes at most W (n/1000)^4 for n≥1000. -/
namespace OPAC.Durfee.PF

def peak : List Int → Nat
| [] => 0
| x::xs => max x.natAbs (peak xs)

def weight (b : Nat) : Rows → Nat
| [] => 0
| x::xs => peak x+b*weight b xs

def totalWeight : Blocks → Nat
| [] => 0
| (_,r)::s => weight 1000 r+totalWeight s

theorem atBound (h : Nat) (r : List Int) (x : Int) :
    (atResidue h r x).natAbs≤peak r := by
  have cap (r : List Int) (v : Int) (q : v∈r) : v.natAbs≤peak r := by
    induction r with
    | nil => simp at q
    | cons a r ih =>
      rw [peak]
      rcases List.mem_cons.mp q with b|b
      · subst a;exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih b) (Nat.le_max_right _ _)
  rw [atResidue]
  cases e : r[(x%h).toNat]? with
  | none => exact Nat.zero_le _
  | some v => exact cap r v (List.mem_of_getElem? e)

theorem shortBound {b : Nat} {x : Int} (u : x.natAbs≤b) (h : Nat) (r : Rows) :
    (evalRows h r x).natAbs≤weight b r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    rw [evalRows,weight]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (atBound _ _ _) (Nat.mul_le_mul u ih)

theorem rowBound {n : Nat} {x : Int} (u : x.natAbs≤n) (v : 1000≤n) (h : Nat)
    (r : Rows) (d : Nat) (l : r.length≤d+1) :
    1000^d*(evalRows h r x).natAbs ≤ weight 1000 r*n^d := by
  induction d generalizing r with
  | zero =>
    cases r with
    | nil => simp [evalRows,weight]
    | cons a r =>
      have t : r=[] := by simpa using l
      rw [t,evalRows,evalRows,weight,weight]
      simpa using atBound h a x
  | succ d ih =>
    cases r with
    | nil => simp [evalRows,weight]
    | cons a r =>
      have b := ih r (by simp at l;omega)
      rw [evalRows,weight]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
      rw [Nat.mul_add,Int.natAbs_mul,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_comm (peak a)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left v _) (atBound _ _ _)
      · have g := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul u b)
        rw [Nat.pow_succ,Nat.pow_succ]
        grind

theorem noiseBound {n : Nat} {x : Int} (u : x.natAbs≤n) (v : 1000≤n)
    (s : Blocks) (l : s.all (fun (_,r) => decide (r.length≤5))=true) :
    1000^4*(quasi s x).natAbs ≤ totalWeight s*n^4 := by
  induction s with
  | nil => simp [quasi,totalWeight]
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at l
    rw [quasi,totalWeight]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (rowBound u v h r 4 l.1) (ih l.2)

def envelope (p : Rows) (s : Blocks) (B : Nat) := decide (weight 35 p≤B*1000^4 ∧
  totalWeight s≤B*1000^4) && s.all (fun (_,r) => decide (r.length≤5))

theorem approx {d i B : Nat} {p : Rows} {s : Blocks} (a : check d i ((1,p)::s)=true)
    (b : envelope p s B=true) (n x : Int) (h : 1000<n) (l : -35≤x) (v : x≤n) :
    evalRows 1 p x - B*n^4 ≤ scaled*Y d i x ∧
    scaled*Y d i x ≤ evalRows 1 p x+B*n^4 := by
  simp only [envelope,Bool.and_eq_true,decide_eq_true_eq] at b
  have g : 1000≤n.natAbs := by omega
  have u : (scaled*Y d i x-evalRows 1 p x).natAbs≤B*n.natAbs^4 := by
    rw [exactOfCheck a,cut]
    split
    · rw [Int.zero_sub,Int.natAbs_neg]
      exact Nat.le_trans (shortBound (b:=35) (by omega) _ _)
        (Nat.le_trans b.1.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)))
    · rw [quasi,show evalRows 1 p x + quasi s x - evalRows 1 p x=quasi s x by omega]
      have t := noiseBound (x:=x) (by omega) g s b.2
      have e := Nat.mul_le_mul_right (n.natAbs^4) b.1.2
      rw [Nat.mul_comm B, Nat.mul_assoc] at e
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans t e) (by decide)
  have w : ((scaled*Y d i x-evalRows 1 p x).natAbs:Int)≤↑(B*n.natAbs^4) := by omega
  rw [Int.natCast_mul,Int.natCast_pow,Int.natAbs_of_nonneg (show 0≤n by omega)] at w
  omega

#print axioms approx
end OPAC.Durfee.PF
