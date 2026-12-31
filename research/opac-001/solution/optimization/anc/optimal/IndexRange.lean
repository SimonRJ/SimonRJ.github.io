import PrefixRoute
namespace OPAC.Route.Slots
def index : Path → Nat
| [] => 0
| b::p => 2*index p + b.toNat

theorem fits (p : Path) : index p < 2^p.length := by
  induction p with
  | nil => decide
  | cons b p ih =>
    rw [index,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

def low (L : Nat) (p : Path) := index p * 2^(L-p.length)
def mass (N L : Nat) : Counts :=
  fun p => min (N-low L p) (2^(L-p.length))
theorem step (L n : Nat) (p : Path) (h : n+1+p.length=L) (b : Bool) :
    low L (b::p) = low L p + if b then 2^n else 0 := by
  simp only [low,index,List.length_cons,show L-(p.length+1)=n by omega,
    show L-p.length=n+1 by omega,Nat.pow_succ,Nat.add_mul]
  rw [Nat.mul_comm 2,Nat.mul_assoc,Nat.mul_comm 2]
  cases b <;> simp
theorem bounded (L : Nat) (p : Path) (h : p.length ≤ L) :
    low L p + 2^(L-p.length) ≤ 2^L := by
  have t := Nat.mul_le_mul_right (2^(L-p.length)) (fits p)
  rw [Nat.succ_mul,← Nat.pow_add,Nat.add_sub_of_le h] at t
  exact t
theorem valid (N L n : Nat) (p : Path) (h : n+p.length=L) :
    Tree (mass N L) n p := by
  induction n generalizing p with
  | zero => simp [Tree,mass,show L=p.length by omega];omega
  | succ n ih =>
    rw [Tree]
    constructor
    · simp only [mass,step L n p h,List.length_cons,show L-(p.length+1)=n by omega,
        show L-p.length=n+1 by omega,Nat.pow_succ]
      simp;omega
    · intro b;apply ih;rw [List.length_cons];omega
theorem root (N L : Nat) (ok : N≤2^L) : mass N L []=N := by
  simp [mass,low,index,Nat.min_eq_left ok]
theorem terminal (N L : Nat) (p : Path) (h : p.length=L) :
    mass N L p = 1 ↔ index p < N := by
  simp [mass,low,h];omega
theorem position (N L n : Nat) (p w : Path) (h : n+p.length=L)
    (ok : Leaf (mass N L) n p w) :
    low L p + (enc (mass N L) p w).1 = index (w.reverse ++ p) := by
  induction n generalizing p w with
  | zero =>
    have e := ok.1
    have a : w=[] := List.length_eq_zero_iff.mp e
    simp [a,enc,low,show L=p.length by omega]
  | succ n ih =>
    have e := ok.1
    cases w with
    | nil => simp at e
    | cons b w =>
      have v : Leaf (mass N L) n (b::p) w := by
        simpa [Leaf] using ok
      have a := ih (b::p) w (by rw [List.length_cons];omega) v
      have t := (encode (valid N L n (b::p) (by rw [List.length_cons];omega)) v).1
      rw [step L n p h] at a
      simp only [enc,List.reverse_cons,List.append_assoc,List.singleton_append]
      cases b
      · simpa using a
      · simp only [mass,step L n p h,List.length_cons,show L-(p.length+1)=n by omega] at t ⊢
        simp at a t ⊢
        omega
theorem decoded (N L i : Nat) (ok : N≤2^L) (hi : i<N) :
    index (dec (mass N L) L [] i).1.reverse = i ∧ (dec (mass N L) L [] i).2=L := by
  obtain ⟨v,e,t⟩ := decode (valid N L L [] rfl) (i:=i) (by rwa [root N L ok])
  have a := position N L L [] _ rfl v
  simp [low,index,e] at a
  exact ⟨a.symm,t⟩
#print axioms decoded
#print axioms bounded
#print axioms terminal
-- One charge per prefix update, doubling or arithmetic primitive in the final expression.
def scan : Path → Nat × Nat
| [] => (0,0)
| b::p => let x := scan p; (2*x.1+b.toNat,x.2+1)
def width : Nat → Nat × Nat
| 0 => (1,0)
| n+1 => let x := width n; (x.1*2,x.2+1)
def query (N L : Nat) (p : Path) :=
  let x := scan p
  let w := width (L-x.2)
  (min (N-x.1*w.1) w.1,x.2+w.2+4)
theorem cost (N L : Nat) (p : Path) (h : p.length ≤ L) :
    query N L p = (mass N L p,L+4) := by
  have a : scan p = (index p,p.length) := by
    clear h
    induction p with
    | nil => rfl
    | cons b p ih => simp [scan,index,ih]
  have b : ∀ n, width n = (2^n,n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [width,ih,Nat.pow_succ]
  simp [query,a,b,mass,low,Nat.add_sub_of_le h]
#print axioms cost
end OPAC.Route.Slots
