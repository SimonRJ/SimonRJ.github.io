import CrankJZ
namespace OPAC.Crank.JZ

theorem Gswap (a b : Nat) (f : U) (l : 0<a) (t : 0<b) : G a (G b f)=G b (G a f) := by
  have H (k : Nat) : ∀ n : Int, n<k → G a (G b f) n=G b (G a f) n := by
    induction k with
    | zero =>
      intro n e;rw [Gneg _ _ (by omega),Gneg _ _ (by omega)]
    | succ k ih =>
      intro n e
      by_cases s : n<0
      · rw [Gneg _ _ s,Gneg _ _ s]
      have y (a b : Nat) (l : 0<a) (i : Int) :
          G a (G b f) i=G b f i+G a (G b f) (i-a) := by
        by_cases q : i<0
        · rw [Gneg _ _ q,Gneg _ _ q,Gneg _ _ (by omega)];rfl
        exact Gstep _ _ l _ (by omega)
      have p := y a b l (n-b)
      have q := y b a t (n-a)
      rw [show n-b-a=n-a-b by omega] at p
      rw [y a b l n,y b a t n,Gstep b f t n (by omega),Gstep a f l n (by omega)]
      rw [ih (n-b) (by omega),ih (n-a-b) (by omega)] at p
      rw [ih (n-a) (by omega)]
      omega
  funext n;exact H (n.toNat+1) n (by omega)

theorem Gblock (a b : Nat) (f : U) (l : 0<a) :
    G a (block b f)=block b (G a f) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    cases b with
    | zero => rfl
    | succ b => simp only [block] at ih ⊢;rw [Gswap _ _ _ l (by omega),ih]

theorem blockSwap (a b : Nat) (f : U) : block a (block b f)=block b (block a f) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases a with
    | zero => rfl
    | succ a => simp only [block] at ih ⊢;rw [ih,Gblock _ _ _ (by omega)]

theorem Plow (a : Nat) : low (P a) := by
  intro n l
  cases a with
  | zero => exact ite_eq_right (by omega)
  | succ a => cases a with
    | zero => exact ite_eq_right (by omega)
    | succ => exact Gneg _ _ l

theorem PPlow (a b : Nat) : low (PP a b) := by
  intro n l
  cases a with
  | zero => exact Plow b n l
  | succ a => cases a with
    | zero => exact Plow b n l
    | succ => exact Gneg _ _ l

theorem PPswap (a b : Nat) : PP a b=PP b a := blockSwap _ _ _
theorem Rlow (a b : Nat) : low (R a b) := fun _ e => Gneg _ _ e

theorem Gpos (a : Nat) (f : U) (p : ∀ i, 0≤f i) (n : Int) : 0≤G a f n := by
  have e (k : Nat) (m : Int) : 0≤geo a f k m := by
    induction k generalizing m with
    | zero => exact Int.le_refl _
    | succ k ih => rw [geo];split <;> have := p m <;> have := ih (m-a) <;> omega
  exact e _ _

theorem blockPos (a : Nat) (f : U) (p : ∀ i, 0≤f i) (n : Int) : 0≤block a f n := by
  induction a generalizing n with
  | zero => exact p n
  | succ a ih =>
    cases a with
    | zero => exact p n
    | succ => exact Gpos _ _ ih n

theorem Ppos (r : Nat) (n : Int) : 0≤P r n :=
  blockPos _ _ (by intro i;unfold unit;split <;> omega) n

theorem PPpos (r s : Nat) (n : Int) : 0≤PP r s n :=
  blockPos _ _ (Ppos s) n

theorem Gfull (r : Nat) (f : U) (l : low f) (p : 0<r) (n : Int) :
    G r f n=f n+G r f (n-r) := by
  by_cases s : n<0
  · rw [Gneg _ _ s,l _ s,Gneg _ _ (by omega)];rfl
  exact Gstep _ _ p _ (by omega)

theorem Pstep (r : Nat) (p : 1≤r) (n : Int) :
    P (r+1) n=P r n+P (r+1) (n-↑(r+1:Nat)) := by
  cases r with
  | zero => omega
  | succ r => exact Gfull _ _ (Plow _) (by omega) n

theorem PPstep (r s : Nat) (p : 1≤r) (n : Int) :
    PP (r+1) s n=PP r s n+PP (r+1) s (n-↑(r+1:Nat)) := by
  cases r with
  | zero => omega
  | succ r => exact Gfull _ _ (PPlow _ _) (by omega) n

theorem PPright (r s : Nat) (p : 1≤s) (n : Int) :
    PP r (s+1) n=PP r s n+PP r (s+1) (n-↑(s+1:Nat)) := by
  rw [PPswap r _,PPswap r _,PPstep s r p]

theorem Rstep (r s : Nat) (n : Int) :
    R r s n=PP r s n+R r s (n-1) := Gfull _ _ (PPlow _ _) (by decide) _

theorem Rnext (r s : Nat) (p : 1≤r) (n : Int) :
    R (r+1) s n=R r s n+R (r+1) s (n-↑(r+1:Nat)) := by
  have e : R (r+1) s=G (r+1) (R r s) := by
    cases r with
    | zero => omega
    | succ r => exact Gswap 1 _ _ (by decide) (by omega)
  rw [e,Gfull _ _ (Rlow _ _) (by omega) n]
theorem Rright (r s : Nat) (p : 1≤s) (n : Int) :
    R r (s+1) n=R r s n+R r (s+1) (n-↑(s+1:Nat)) := by
  have e (a b : Nat) : R a b=R b a := by unfold R;rw [PPswap]
  rw [e r _,e r _,Rnext _ _ p]
end OPAC.Crank.JZ
