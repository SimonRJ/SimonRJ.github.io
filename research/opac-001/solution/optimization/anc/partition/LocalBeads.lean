import Main
/-! Agreement of the recursive bead operations with the displayed
    coordinates. Rows are numbered from zero. Each occupied position in
    the first list is stored increased by one. -/
namespace OPAC.Local
open Beads
set_option maxHeartbeats 1200000

def row (x : Shape) (i : Nat) := width (x.drop i)

theorem rowBound (x : Shape) (v : IsPart x) (i : Nat) : row x i ≤ width x := by
  induction i generalizing x with
  | zero => simp [row]
  | succ i ih =>
    cases x with
    | nil => simp [row,width]
    | cons a l =>
      obtain ⟨u,w⟩ := cap v.2.2
      exact Nat.le_trans (ih _ u) w

theorem stair (k : Nat) (x : Shape) (v : Valid k x) (i : Nat) (hi : i<k) :
    row (holes k x) i=row (conjugate x) i+k-i := by
  induction k generalizing x i with
  | zero => omega
  | succ k ih =>
    have e : (conjugate x).tail=conjugate (cut x) := by
      by_cases z : x=[]
      · subst x;rfl
      rw [conjStep (cap v).1 z];rfl
    cases i with
    | zero =>
      simp only [row,List.drop_zero,holes,(conjAux _ x (cap v).1 rfl).2.1]
      simp [width,Nat.add_assoc]
    | succ i =>
      have t := ih _ (cutSpec v).1 i (by omega)
      have w (l : Shape) : row l (i+1)=row l.tail i := by cases l <;> simp [row]
      rw [w,w (conjugate x),e,holes,List.tail_cons,t];omega

def indices (x : Shape) (t : Int) (a b : Shape) :=
  (∀ i : Nat, (i<a.length ↔ 0<(row x i:Int)+t-i) ∧
    (i<a.length → (row a i:Int)=(row x i:Int)+t-i)) ∧
  Valid b.length (x.drop a.length) ∧ b=holes b.length (x.drop a.length)

theorem emptyPositions (t : Int) (x : Shape) (v : IsPart x) (h : (width x:Int)+t≤0) :
    indices x t [] (holes (-t).toNat x) := by
  have u := mono v (show width x≤(-t).toNat by omega)
  have a := (holesSpec _ _ u).2.1
  simp only [indices,List.length_nil,List.drop_zero,a]
  exact ⟨fun i => by have := rowBound x v i;omega,u,True.intro⟩

theorem positions (k : Nat) (x : Shape) (t : Int) (v : IsPart x) (g : level t x≤k) :
    indices x t (code k t x).1 (code k t x).2 := by
  induction k generalizing x t with
  | zero =>
    unfold level at g
    exact emptyPositions _ _ v (by omega)
  | succ k ih =>
    rw [code]
    split
    · rename_i p
      have e : Valid (width x) x.tail := by
        cases x with
        | nil => trivial
        | cons a l => exact v.2.2
      obtain ⟨v',l⟩ := cap e
      have h : level (t-1) x.tail≤k := by unfold level at *;omega
      obtain ⟨q,s,b⟩ := ih _ _ v' h
      let a := (code k (t-1) x.tail).1
      let z := (code k (t-1) x.tail).2
      change indices x t (level t x :: a) z
      have d : x.drop (level t x :: a).length=x.tail.drop a.length := by
        cases x <;> simp
      refine ⟨?_,by rw [d];exact s,by rw [d];exact b⟩
      intro i
      cases i with
      | zero =>
        simp only [row,List.drop_zero,List.length_cons]
        change (_ ↔ 0<(width x:Int)+t-(0:Nat)) ∧
          (_ → (level t x:Int)=(width x:Int)+t-(0:Nat))
        unfold level
        omega
      | succ i =>
        have w (l : Shape) : row l (i+1)=row l.tail i := by cases l <;> simp [row]
        have r : (i<a.length ↔ 0<(row x.tail i:Int)+(t-1)-i) ∧
            (i<a.length → (row a i:Int)=(row x.tail i:Int)+(t-1)-i) := q i
        rw [List.length_cons,w,w,List.tail_cons]
        omega
    · exact emptyPositions _ _ v (by omega)

theorem beadFormula (x : Shape) (t : Int) (v : IsPart x) :
    let a := (encode t x).1
    let b := (encode t x).2
    let d := a.length
    let c := b.length
    let μ := x.drop d
    (c:Int)=d-t ∧ Valid c μ ∧
    (∀ i : Nat, (i<d ↔ 0≤(row x i:Int)+t-(i+1)) ∧
      (i<d → (row a i:Int)-1=(row x i:Int)+t-(i+1))) ∧
    (∀ i : Nat, i<c → row b i=row (conjugate μ) i+c-i) := by
  intro a b d c μ
  obtain ⟨q,g,y⟩ : indices x t a b := positions _ _ _ v (Nat.le_refl _)
  have z : (d:Int)-c=t := (forward t x v).charge
  refine ⟨by omega,g,?_,?_⟩
  · intro i
    have := q i
    unfold d
    omega
  · intro i u
    have h : b=holes c μ := y
    exact (congrArg (fun bs => row bs i) h).trans (stair _ _ g i u)
#print axioms beadFormula
end OPAC.Local
