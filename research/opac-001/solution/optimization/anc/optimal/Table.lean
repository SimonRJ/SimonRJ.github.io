import PrefixRoute
namespace OPAC.Route
structure Machine (S : Nat) where
  start : Fin S
  go : Fin S → Bool → Fin S
  final : Fin S → Bool
namespace Machine
variable {S : Nat} (m : Machine S)
def run : Path → Fin S
| [] => m.start
| b::p => m.go (run p) b

def count : Nat → Fin S → Nat
| 0,i => (m.final i).toNat
| n+1,i => count n (m.go i false) + count n (m.go i true)

def read : List Nat → Nat → Nat × Nat
| [],_ => (0,1)
| a::_,0 => (a,1)
| _::xs,i+1 => let r := read xs i; (r.1,r.2+1)
theorem access (xs : List Nat) (i : Nat) :
    (read xs i).1 = xs[i]?.getD 0 ∧ (read xs i).2 ≤ i+1 := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons a xs ih =>
    cases i with
    | zero => simp [read]
    | succ i => simp [read,(ih i).1,(ih i).2]

def emit (xs : List (Nat × Nat)) := (xs.map Prod.fst,(xs.map Prod.snd).sum)
theorem bill (xs : List (Nat × Nat)) (q : Nat) (h : ∀ x ∈ xs, x.2 ≤ q) :
    (emit xs).2 ≤ xs.length*q := by
  induction xs with
  | nil => simp [emit]
  | cons a xs ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    have r := ih h.2
    simp only [emit,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

def cell (xs : List Nat) (i : Fin S) :=
  let a := read xs (m.go i false).val
  let b := read xs (m.go i true).val
  (a.1+b.1,a.2+b.2+3)
def build : Nat → List Nat × Nat
| 0 => (List.ofFn (m.count 0),S)
| n+1 =>
  let t := build n
  let u := emit (List.ofFn (m.cell t.1))
  (u.1,t.2+u.2)
theorem table (n : Nat) :
    (m.build n).1 = List.ofFn (m.count n) ∧
    (m.build n).2 ≤ S+n*(S*(2*S+3)) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    simp only [build,ih.1]
    constructor
    · simp [emit,List.map_ofFn,Function.comp_def,cell,(access _ _).1,
        count]
    · have h := bill (List.ofFn (m.cell (List.ofFn (m.count n)))) (2*S+3) (by
        intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        unfold cell
        have a := (access (List.ofFn (m.count n)) (m.go i false).val).2
        have b := (access (List.ofFn (m.count n)) (m.go i true).val).2
        dsimp
        omega)
      rw [List.length_ofFn] at h
      rw [Nat.succ_mul]
      omega

def query (L : Nat) (p : Path) :=
  let t := m.build (L-p.length)
  let r := read t.1 (m.run p).val
  (r.1,t.2+r.2+p.length)
def oracle (L : Nat) : Counts := fun p => (m.query L p).1
theorem value (L : Nat) (p : Path) :
    m.oracle L p = m.count (L-p.length) (m.run p) := by
  simp [oracle,query,(m.table _).1,(access _ _).1]
theorem charge (L : Nat) (p : Path) (h : p.length ≤ L) :
    (m.query L p).2 ≤ 2*S+L*(S*(2*S+3))+L := by
  have a := (m.table (L-p.length)).2
  have b := (access (m.build (L-p.length)).1 (m.run p).val).2
  have := Nat.mul_le_mul_right (S*(2*S+3)) (Nat.sub_le L p.length)
  simp only [query]
  omega
theorem valid (L n : Nat) (p : Path) (h : n+p.length=L) :
    Tree (m.oracle L) n p := by
  induction n generalizing p with
  | zero =>
    rw [Tree,value,show L-p.length=0 by omega,count]
    cases m.final (m.run p) <;> decide
  | succ n ih =>
    rw [Tree]
    constructor
    · simp only [value,List.length_cons,show L-p.length=n+1 by omega,
        show L-(p.length+1)=n by omega,count,run]
    · intro b;apply ih;simp;omega
theorem bits (n : Nat) (i : Fin S) : m.count n i ≤ 2^n := by
  induction n generalizing i with
  | zero => rw [count];cases m.final i <;> decide
  | succ n ih =>
    rw [count,Nat.pow_succ]
    have := ih (m.go i true)
    have := ih (m.go i false)
    omega
#print axioms valid
#print axioms charge
#print axioms bits
def rate (S L : Nat) := 2*S+L*(S*(2*S+3))+L+1
def rank (L : Nat) (p : Path) : Path → Nat × Nat
| [] => (0,0)
| b::w =>
  let q := m.query L (false::p)
  let r := rank L (b::p) w
  ((if b then q.1 else 0)+r.1,r.2+(q.2+1))
def unrank (L : Nat) : Nat → Path → Nat → Path × Nat
| 0,_,_ => ([],0)
| n+1,p,i =>
  let q := m.query L (false::p)
  let b := decide (q.1 ≤ i)
  let r := unrank L n (b::p) (if b then i-q.1 else i)
  (b::r.1,r.2+(q.2+1))
theorem rank_bound (L : Nat) (p w : Path) (h : w.length+p.length=L) :
    (m.rank L p w).1 = (enc (m.oracle L) p w).1 ∧
    (m.rank L p w).2 ≤ w.length*rate S L := by
  induction w generalizing p with
  | nil => simp [rank,enc]
  | cons b w ih =>
    rw [List.length_cons] at h
    have e := ih (b::p) (by rw [List.length_cons];omega)
    have t := m.charge L (false::p) (by rw [List.length_cons];omega)
    simp only [rank,enc,e.1,oracle,List.length_cons,Nat.succ_mul w.length,rate] at *
    exact ⟨trivial,by omega⟩
theorem unrank_bound (L n : Nat) (p : Path) (i : Nat) (h : n+p.length=L) :
    (m.unrank L n p i).1 = (dec (m.oracle L) n p i).1 ∧
    (m.unrank L n p i).2 ≤ n*rate S L := by
  induction n generalizing p i with
  | zero => simp [unrank,dec]
  | succ n ih =>
    let q := m.query L (false::p)
    let b := decide (q.1 ≤ i)
    have e := ih (b::p) (if b then i-q.1 else i) (by rw [List.length_cons];omega)
    have t := m.charge L (false::p) (by rw [List.length_cons];omega)
    simp only [unrank,dec,oracle,Nat.succ_mul n,rate,b,q] at *
    exact ⟨by rw [e.1];rfl,by omega⟩
theorem roundTrip (L : Nat) (w : Path) (ok : Leaf (m.oracle L) L [] w) :
    let i := m.rank L [] w
    let r := m.unrank L L [] i.1
    r.1 = w ∧ i.2+r.2 ≤ 2*L*rate S L := by
  have a := m.rank_bound L [] w (by simp [ok.1])
  have b := m.unrank_bound L L [] (m.rank L [] w).1 rfl
  have e := encode (m.valid L L [] rfl) ok
  dsimp
  rw [ok.1] at a
  refine ⟨by rw [b.1,a.1,e.2.1],?_⟩
  rw [Nat.mul_assoc];omega
#print axioms roundTrip
end Machine
end OPAC.Route
