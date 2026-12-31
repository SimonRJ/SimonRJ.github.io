import CrankCoords
import PathCount
namespace OPAC.CrankPath
open Crank PartitionDP
def rest (k : Nat) (x : Shape) := x.filter (fun i => i != k)
theorem splitAtTop {k : Nat} {x : Shape} (h : Bare (k+2) x) :
    Bare (k+1) (rest (k+2) x) ∧ List.replicate (x.count (k+2)) (k+2) ++ rest (k+2) x = x := by
  induction x with
  | nil => simp [rest,Bare,Valid]
  | cons i l ih =>
    obtain ⟨⟨a,b,c⟩,p⟩ := h
    have m : ∀ j∈l, 2≤j := fun j u => p j (by simp [u])
    by_cases e : i=k+2
    · subst i
      obtain ⟨f,z⟩ := ih ⟨c,m⟩
      simp [rest,List.replicate_succ] at f z ⊢
      exact ⟨f,z⟩
    · have low : ∀ j∈i::l, j≠k+2 := by
        have v : Valid (k+1) (i::l) := ⟨a,by omega,c⟩
        suffices ∀ x : Shape, ∀ b, Valid b x → b≤k+1 → ∀ j∈x, j≠k+2 from
          this _ _ v (by omega)
        intro x
        induction x with
        | nil => simp
        | cons y ys r =>
          intro d g w j u
          rcases List.mem_cons.mp u with rfl|t
          · have := g.2.1;omega
          · exact r _ g.2.2 (Nat.le_trans g.2.1 w) j t
      have u : (i::l).count (k+2)=0 := List.count_eq_zero_of_not_mem (fun t => low _ t rfl)
      have v : rest (k+2) (i::l) = i::l := List.filter_eq_self.mpr (by simpa using low)
      rw [u,v];exact ⟨⟨⟨a,by omega,c⟩,p⟩,rfl⟩

def digits : Nat → Shape → List Nat
| 0,_ => []
| k+1,x => x.count (k+2)::digits k (rest (k+2) x)
def unpack : Nat → List Nat → Shape
| k+1,i::l => List.replicate i (k+2) ++ unpack k l
| _,_ => []
theorem inverse (k : Nat) (x : Shape) (h : Bare (k+1) x) :
    (digits k x).length=k ∧ unpack k (digits k x)=x := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => exact ⟨rfl,rfl⟩
    | cons i l => have := h.1.2.1;have := h.2 i (by simp);omega
  | succ k ih =>
    obtain ⟨v,e⟩ := splitAtTop h
    obtain ⟨w,y⟩ := ih _ v
    rw [digits,unpack,List.length_cons,w,y,e];exact ⟨rfl,rfl⟩

theorem joinTop (k i : Nat) (x : Shape) (h : Bare (k+1) x) :
    let y := List.replicate i (k+2) ++ x
    Bare (k+2) y ∧ y.count (k+2)=i ∧ rest (k+2) y=x ∧ y.sum=(k+2)*i+x.sum := by
  have q : Bare (k+2) x := ⟨mono h.1 (by omega),h.2⟩
  obtain ⟨_,e⟩ := splitAtTop q
  have t : x.count (k+2)=0 := by
    apply Classical.byContradiction;intro bad
    cases x with
    | nil => simp at bad
    | cons j l =>
      have z := h.1.2.1
      cases v : (j::l).count (k+2) with
      | zero => contradiction
      | succ a => rw [v,List.replicate_succ,List.cons_append] at e;have := (List.cons.inj e).1;omega
  rw [t] at e
  induction i with
  | zero => simpa using And.intro q (And.intro t e)
  | succ i ih =>
    dsimp only at ih ⊢
    obtain ⟨⟨a,b⟩,c,d,f⟩ := ih
    rw [List.replicate_succ,List.cons_append]
    refine ⟨⟨⟨by omega,Nat.le_refl _,a⟩,?_⟩,?_,?_,?_⟩
    · intro j v;rcases List.mem_cons.mp v with rfl|l
      · omega
      exact b j l
    · simp [c]
    · simpa [rest] using d
    · rw [List.sum_cons,f,Nat.mul_succ];omega
def mass : Nat → List Nat → Nat
| k+1,i::xs => (k+2)*i+mass k xs
| _,_ => 0
theorem unpackSpec (k : Nat) (xs : List Nat) (len : xs.length=k) :
    Bare (k+1) (unpack k xs) ∧ digits k (unpack k xs)=xs ∧ (unpack k xs).sum=mass k xs := by
  induction xs generalizing k with
  | nil => simp at len;subst k;exact ⟨⟨trivial,by simp [unpack]⟩,rfl,rfl⟩
  | cons a l ih =>
    rw [List.length_cons] at len
    subst k
    obtain ⟨h,e,g⟩ := ih _ rfl
    obtain ⟨q,w,v,z⟩ := joinTop _ a _ h
    rw [unpack,digits,w,v,e,z,g,mass]
    exact ⟨q,rfl,rfl⟩

def limit (u : Nat) : Nat → Word → Prop
| k+1,(i,_)::l => (k+2≤u ∨ i=0) ∧ limit u k l
| _,_ => True

theorem countsRows (p : Word) (r u v k : Nat) :
    accept false ⟨.free,r,u,v,k+1⟩ p ↔
      p.length=k ∧ limit u k p ∧
      (let t := mass k (p.map Prod.fst)+mass k (p.map Prod.snd)
       t≤r ∧ (0<u ∨ t=r)) := by
  induction p generalizing r k with
  | nil =>
    cases k <;> simp [accept,terminal,limit,mass] <;> omega
  | cons x p ih =>
    rcases x with ⟨a,b⟩
    cases k with
    | zero => simp [accept,step]
    | succ k =>
      simp only [accept,step,List.length_cons,List.map_cons,mass,limit]
      simp
      constructor
      · rintro ⟨w,⟨l,rfl⟩,e⟩
        rw [ih] at e
        simp only [show k+1+1=k+2 by rfl,Nat.mul_add] at l e ⊢
        exact ⟨e.1,⟨l.1,e.2.1⟩,by omega⟩
      · intro e
        refine ⟨_,⟨?_,rfl⟩,(ih _ _).mpr ?_⟩
        · simp only [show k+1+1=k+2 by rfl,Nat.mul_add];exact ⟨e.2.1.1,by omega⟩
        · simp only [show k+1+1=k+2 by rfl,Nat.mul_add];exact ⟨e.1,e.2.1.2,by omega⟩

def scan : Mode → Word → Prop
| m,[] => m≠.first
| m,(i,j)::l => (m=.fixed → i=j) ∧ (m=.first → i≤j) ∧ scan (if i=j then m else .free) l
theorem free (p : Word) : scan .free p := by
  induction p with
  | nil => simp [scan]
  | cons x p ih => cases x;simp [scan,ih]

theorem modeLaw (p : Word) (rank : Bool) (r u v k : Nat) (m : Mode) :
    accept rank ⟨m,r,u,v,k⟩ p ↔ accept rank ⟨.free,r,u,v,k⟩ p ∧ scan m p := by
  induction p generalizing r u v k m with
  | nil => simp [scan,accept,terminal,and_comm]
  | cons x p ih =>
    rcases x with ⟨i,j⟩
    cases rank <;> simp [accept,scan,step] <;>
      simp only [and_assoc,exists_and_left] <;> grind
#print axioms countsRows
#print axioms inverse
#print axioms unpackSpec
#print axioms modeLaw
end OPAC.CrankPath
