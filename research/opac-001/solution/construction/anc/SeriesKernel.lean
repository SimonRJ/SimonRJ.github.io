import ResidualCount
namespace Strip.Series
inductive Poly where
| mono (i c : Nat)
| add (a b : Poly)
| mul (a b : Poly)
open Poly

def terms : Poly → List Nat
| mono i c => List.replicate c i
| add a b => terms a ++ terms b
| mul a b => (terms a).flatMap fun i => (terms b).map (i+·)
def size : Poly → Nat
| mono _ c => c
| add a b => size a+size b
| mul a b => size a*size b
theorem length (p : Poly) : (terms p).length=size p := by
  induction p with
  | mono => simp [terms,size]
  | add a b ih jh => simp [terms,size,ih,jh]
  | mul a b ih jh =>
    rw [terms,size,←ih,←jh]
    generalize terms a=l
    induction l with
    | nil => simp
    | cons i l t => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,Nat.succ_mul,t,Nat.add_comm]

def eval (b : Nat) (l : List Nat) := (l.map (b^·)).sum
theorem mult (b : Nat) (l r : List Nat) :
    eval b (l.flatMap fun i => r.map (i+·))=eval b l*eval b r := by
  have q (i : Nat) : eval b (r.map (i+·))=b^i*eval b r := by
    induction r with
    | nil => simp [eval]
    | cons j r u => simp only [eval,List.map_cons,List.sum_cons,Nat.pow_add,Nat.mul_add] at *;rw [u]
  induction l with
  | nil => simp [eval]
  | cons i l ih =>
    rw [List.flatMap_cons]
    simp only [eval,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_mul] at *
    rw [q,ih]

def fast (b n : Nat) : Poly → Nat
| mono i c => if i≤n then (c*b^i)%b^(n+1) else 0
| add a d => (fast b n a+fast b n d)%b^(n+1)
| mul a d => (fast b n a*fast b n d)%b^(n+1)
theorem packed (b n : Nat) (p : Poly) : fast b n p=eval b (terms p)%b^(n+1) := by
  induction p with
  | mono i c =>
    have a : eval b (List.replicate c i)=c*b^i := by
      induction c with
      | zero => simp [eval]
      | succ c ih =>
        simp only [eval,List.replicate_succ,List.map_cons,List.sum_cons,Nat.succ_mul] at *
        rw [ih,Nat.add_comm]
    rw [fast,terms,a]
    split
    · rfl
    · exact (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (by omega)) _)).symm
  | add a d ih jh =>
    rw [fast,terms,ih,jh,←Nat.add_mod]
    simp [eval,List.sum_append]
  | mul a d ih jh => rw [fast,terms,ih,jh,←Nat.mul_mod,mult]

theorem decompose (b n : Nat) (u : 0<b) (l : List Nat) :
    ∃ x y, eval b l=x+b^n*l.count n+b^(n+1)*y ∧
      x*b≤l.length*b^n ∧ x+b^n*l.count n≤l.length*b^n := by
  induction l with
  | nil => exact ⟨0,0,by simp [eval]⟩
  | cons i l ih =>
    obtain ⟨x,y,e,v,g⟩ := ih
    rw [show eval b (i::l)=b^i+eval b l from rfl,e,List.length_cons,Nat.succ_mul,List.count_cons]
    rcases (show i<n ∨ i=n ∨ n<i by omega) with a|a|a
    · have t := Nat.pow_le_pow_right u (show i+1≤n by omega)
      rw [Nat.pow_succ] at t
      have f := Nat.pow_le_pow_right u (Nat.le_of_lt a)
      refine ⟨b^i+x,y,?_⟩
      simp only [beq_iff_eq,ite_eq_right (Nat.ne_of_lt a),Nat.add_zero,Nat.add_mul];omega
    · subst i;refine ⟨x,y,?_⟩
      simp only [beq_self_eq_true,ite_true,Nat.mul_succ];omega
    · obtain ⟨j,z⟩ := Nat.pow_dvd_pow b (show n+1≤i by omega)
      refine ⟨x,y+j,?_⟩
      simp only [beq_iff_eq,ite_eq_right (Nat.ne_of_gt a),Nat.add_zero,Nat.mul_add];omega

def coefficient (p : Poly) (n : Nat) := (terms p).count n
theorem extract (b n : Nat) (p : Poly) (h : size p<b) :
    coefficient p n=fast b n p/b^n := by
  have u : 0<b := by omega
  have t := Nat.pow_pos (n:=n) u
  obtain ⟨x,y,e,v,g⟩ := decompose b n u (terms p)
  rw [length] at v g
  have z : x<b^n := by
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt v (by rw [Nat.mul_comm (b^n) b];exact Nat.mul_lt_mul_of_pos_right h t : size p*b^n<b^n*b))
  have q : x+b^n*(terms p).count n<b^(n+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (b^n) b]
    exact Nat.lt_of_le_of_lt g (Nat.mul_lt_mul_of_pos_right h t)
  rw [packed,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q,Nat.add_mul_div_left _ _ t,
    Nat.div_eq_of_lt z,Nat.zero_add];rfl
end Strip.Series
