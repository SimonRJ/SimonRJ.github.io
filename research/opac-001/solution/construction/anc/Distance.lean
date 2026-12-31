import Tails
namespace Strip
open OPAC OPAC.Port OPAC.Port.Hybrid Classical
noncomputable section
-- Sum of the parts of each diagonal hook lost in the second diagram.
def deleted : D → D → Nat
| [],_ => 0
| z::d,[] => (read (z::d)).sum
| z::d,w::e =>
   (width (read (z::d))-width (read (w::e)))+
   ((read (z::d)).length-(read (w::e)).length)+deleted d e
theorem deletedLe {d : D} (s : shape d) (e : D) : deleted d e≤(read d).sum := by
  induction d generalizing e with
  | nil => exact Nat.zero_le _
  | cons z d ih =>
    cases e with
    | nil => exact Nat.le_refl _
    | cons w e =>
      obtain ⟨l,x⟩ := z;obtain ⟨m,y⟩ := w
      rw [shape] at s
      obtain ⟨_,_,a,b,c⟩ := wrapped s.1 (validRead s.2)
      have := ih s.2 e
      rw [deleted,read,read]
      have f : 0<width (wrap m y (read e)) := by unfold wrap width;simp;omega
      have g : 0<(wrap m y (read e)).length := by unfold wrap;simp
      omega
theorem deletedEq {d e : D} (s : shape d) (v : shape e) (a : d.length=e.length) :
    (deleted d e:Int)=loss d.length (read d) (read e) := by
  induction d generalizing e with
  | nil => rfl
  | cons z d ih =>
    cases e with
    | nil => contradiction
    | cons w e =>
      obtain ⟨l,x⟩ := z;obtain ⟨m,y⟩ := w
      rw [shape] at s v
      rw [deleted,List.length_cons,loss,read,read,(wrapped s.1 (validRead s.2)).2.1,
          (wrapped v.1 (validRead v.2)).2.1,←ih s.2 v.2 (by simpa using a)]
      omega
theorem sameSize (h : Int) (d : D) : (move h d).length=d.length := by
  induction d with
  | nil => rfl
  | cons z t ih => cases z; rw [move];split <;> simp [ih]
variable {s : Bool} {n : Nat}
def dist (ok : good s n) (d : D) : Nat := deleted d (T.code (step ok (read d)))
theorem capDist (ok : good s n) {d : D} (v : shape d) (c : cost d=n) : dist ok d≤n := by
  unfold dist;exact Nat.le_trans (deletedLe v _) (Nat.le_of_eq ((measure v).2.trans c))
theorem moveDist (ok : good s n) {d : D} (v : shape d) (u : live (T.half s) d) :
    (dist ok d:Int)=first (T.half s) d*(delta (T.half s) d).natAbs := by
  have a : T.U s (read d) := by rw [T.U,T.enc v];exact u
  have w := (whole (T.hp s) d u v).2.2.1
  rw [dist,fastStep ok a,T.S,T.enc v,T.enc w,deletedEq v w (sameSize _ _).symm]
  exact (movement (T.hp s) v u).2.2.2
theorem early {h : Int} (hp : h=2 ∨ h=3) {d : D} (v : shape d) (k : Nat)
    (b : ¬narrow 14 k d) : live h d ∧ first h d≤k := by
  induction k generalizing d with
  | zero => exact (b trivial).elim
  | succ k ih =>
    cases d with
    | nil => exact (b trivial).elim
    | cons z t =>
      obtain ⟨l,a⟩ := z;rw [shape] at v
      rw [first,live];split
      · rename_i w;exact ⟨.inl w,by omega⟩
      · rename_i w
        have p := window hp v.1 w
        have r : thin 14 (l,a) := by simp only [thin];omega
        obtain ⟨u,t⟩ := ih v.2 (fun f => b ⟨r,f⟩)
        exact ⟨.inr u,by omega⟩
theorem earlyDist (ok : good s n) {d : D} (v : shape d) (k : Nat) (b : ¬narrow 14 k d) :
    dist ok d≤4*k := by
  obtain ⟨u,t⟩ := early (T.hp s) v k b
  have a := (movement (T.hp s) v u).1
  have := T.hp s
  have j := Nat.mul_le_mul t (show (delta (T.half s) d).natAbs≤4 by omega)
  have f := moveDist ok v u
  rw [←Int.natCast_mul] at f
  rw [Nat.mul_comm k] at j;omega
