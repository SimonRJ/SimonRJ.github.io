import DurfeePF

/-! A periodic polynomial of degree < r and period h is annihilated
by any product containing r differences at multiples of h. -/
namespace OPAC.Durfee.PF

def killed (h : Nat) : Nat → Series → Prop
| 0,f => ∀ n, f n=0
| d+1,f => killed h d (delta h f)

theorem killZero (h d : Nat) : killed h d (fun _ => 0) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => rw [killed,show delta h (fun _ => 0)=(fun _ => 0) by funext n;simp [delta]]; exact ih

theorem killAdd {h d : Nat} {f g : Series} (u : killed h d f) (v : killed h d g) :
    killed h d (fun n => f n+g n) := by
  induction d generalizing f g with
  | zero => intro n;dsimp only;rw [u n,v n,Int.add_zero]
  | succ d ih =>
    rw [killed,show delta h (fun n => f n+g n)=(fun n => delta h f n+delta h g n) by
      funext n; simp only [delta];omega]
    exact ih u v

theorem killShift {h d : Nat} {f : Series} (u : killed h d f) (b : Int) :
    killed h d (fun n => f (n-b)) := by
  induction d generalizing f with
  | zero => exact fun _ => u _
  | succ d ih =>
    rw [killed,show delta h (fun n => f (n-b))=(fun n => delta h f (n-b)) by
      funext n; simp only [delta];rw [show n-h-b=n-b-h by omega]]
    exact ih u

theorem killScale {h d : Nat} {f : Series} (u : killed h d f) (b : Int) :
    killed h d (fun n => b*f n) := by
  induction d generalizing f with
  | zero => intro n;dsimp only;rw [u n,Int.mul_zero]
  | succ d ih =>
    rw [killed,show delta h (fun n => b*f n)=(fun n => b*delta h f n) by
      funext n; simp only [delta,Int.mul_sub]]
    exact ih u

theorem killLinear {h d : Nat} {f : Series} (u : killed h d f) :
    killed h (d+1) (fun n => n*f n) := by
  induction d generalizing f with
  | zero =>
    rw [show (fun n => n*f n)=(fun _ => 0) by funext n;rw [u n,Int.mul_zero]]
    exact killZero _ _
  | succ d ih =>
    rw [killed,show delta h (fun n => n*f n)=
      (fun n => n*delta h f n + h*f (n-h)) by funext n;simp only [delta];grind]
    exact killAdd (ih u) (killScale (killShift u _) _)

theorem killDelta {h d : Nat} {f : Series} (u : killed h d f) (a : Nat) :
    killed h d (delta a f) := by
  induction d generalizing f with
  | zero => intro n;rw [delta,u n,u _,Int.sub_zero]
  | succ d ih =>
    rw [killed,deltaSwap]
    exact ih u

theorem killStep {h d : Nat} {f : Series} (u : killed h d f) (a : Nat) :
    killed h (d-1) (delta (a*h) f) := by
  cases d with
  | zero => exact killDelta u _
  | succ d =>
    induction a with
    | zero =>
      rw [show delta (0*h) f=(fun _ => 0) by funext n;simp [delta]]
      exact killZero _ _
    | succ a ih =>
      rw [show delta ((a+1)*h) f=(fun n => delta h f n+delta (a*h) f (n-h)) by
        funext n; simp only [delta,Nat.add_mul,Nat.one_mul,Int.natCast_add]
        rw [show n-h-↑(a*h)=n-(↑(a*h)+↑h) by omega];omega]
      exact killAdd u (killShift ih _)

theorem killClear {h d : Nat} {f : Series} (p : 0<h) (u : killed h d f) (a : Nat) :
    killed h (d-a/h) (clear a f) := by
  induction a with
  | zero => simpa only [Nat.zero_div,Nat.sub_zero,clear] using u
  | succ a ih =>
    rw [clear]
    have b := Nat.div_add_mod a h
    have z := Nat.mod_lt a p
    by_cases u : a%h+1=h
    · have g : a+1=(a/h+1)*h := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm];omega
      rw [g,Nat.mul_div_cancel _ p,Nat.sub_add_eq]
      exact killStep ih _
    · have g : (a+1)/h=a/h := by
        have t : a+1=h*(a/h)+(a%h+1) := by omega
        rw [t,Nat.mul_add_div p,Nat.div_eq_of_lt (show a%h+1<h by omega),Nat.add_zero]
      rw [g]
      exact killDelta ih _

abbrev Rows := List (List Int)
abbrev Blocks := List (Nat × Rows)

def atResidue (h : Nat) (r : List Int) (n : Int) : Int :=
  r[(n%h).toNat]?.getD 0

def evalRows (h : Nat) : Rows → Series
| [],_ => 0
| r::rs,n => atResidue h r n + n*evalRows h rs n

def quasi : Blocks → Series
| [],_ => 0
| (h,r)::s,n => evalRows h r n + quasi s n

theorem killRows (h : Nat) (r : Rows) : killed h r.length (evalRows h r) := by
  induction r with
  | nil => exact killZero h 0
  | cons a r ih =>
    have t : killed h (r.length+1) (atResidue h a) := by
      rw [killed,show delta h (atResidue h a)=(fun _ => 0) by
        funext n;simp [delta,atResidue,Int.sub_emod_right]]
      exact killZero _ _
    exact killAdd t (killLinear ih)

def inRange (a b : Nat) (s : Blocks) := s.all fun (h,r) =>
  decide (0<h ∧ r.length≤a/h+b/h)

theorem killQuasi (a b : Nat) (s : Blocks) (u : inRange a b s=true) :
    ∀ n, clear a (clear b (quasi s)) n=0 := by
  have lin (a : Nat) (f g : Series) :
      clear a (fun n => f n+g n)=(fun n => clear a f n+clear a g n) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      funext n
      simp only [clear,ih,delta]
      omega
  induction s with
  | nil =>
    have q := killClear (by decide : 0<1) (killClear (by decide : 0<1) (killZero 1 0) b) a
    rw [Nat.zero_sub,Nat.zero_sub] at q
    exact q
  | cons v s ih =>
    obtain ⟨h,r⟩ := v
    simp only [inRange,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at u
    have q := killClear u.1.1 (killClear u.1.1 (killRows h r) b) a
    rw [show r.length-b/h-a/h=0 by have := u.1.2;omega] at q
    intro n
    rw [show quasi ((h,r)::s)=(fun n => evalRows h r n + quasi s n) by rfl,
      lin,lin];dsimp only;rw [q n,ih u.2 n,Int.add_zero]

#print axioms killQuasi
end OPAC.Durfee.PF
