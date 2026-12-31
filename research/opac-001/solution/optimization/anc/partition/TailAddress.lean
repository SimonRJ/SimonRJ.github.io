import TailCompact

/-! A four-part header stores the omitted index. The two forms have
equal weight. In the odd form the index is read from part three, and
in the even form from part four. Lower and equal filler parts can be
discarded without locating the end of the header. -/
namespace OPAC.Tail

def header (a j b : Nat) (xs : Shape) : Shape :=
  if b<j then (2*a+1)::(2*a+1)::(a+j-1)::(a+b)::xs
  else (2*a)::(2*a)::(a+b+1)::(a+j)::xs

def readIndex (x : Shape) : Nat :=
  if width x%2=0 then width x.tail.tail.tail-width x/2
  else width x.tail.tail+1-width x/2

structure Box (a j b : Nat) (xs y : Shape) : Prop where
  part : Wall (width y) y
  weight : y.sum=6*a+j+1+b+xs.sum
  head : ∃ c z, y=c::c::z
  len : width y/2=a
  index : readIndex y=j
  low : ∀ i, i<a → y.count i=xs.count i

theorem headSpec {a j b : Nat} {xs : Shape} (p : 2≤a) (u : 1≤j) (l : j<a)
    (z : b<a) (v : Wall a xs) : Box a j b xs (header a j b xs) := by
  rw [header]
  split
  · have A := addRow (liftWall v (show a≤a+b by omega)) (show a+b≤a+j-1 by omega) (by omega)
    have C := addRow A (show a+j-1≤2*a+1 by omega) (by omega)
    have D := addRow C (Nat.le_refl _) (by omega)
    refine ⟨addRow D (Nat.le_refl _) (by omega),?_,⟨_,_,rfl⟩,?_,?_,?_⟩
    · simp only [List.sum_cons];omega
    · change (2*a+1)/2=a;omega
    · unfold readIndex;split <;> simp [width] at * <;> omega
    · intro i hi
      simp only [List.count_cons,beq_iff_eq]
      rw [ite_eq_right (show a+b≠i by omega),ite_eq_right (show a+j-1≠i by omega),
        ite_eq_right (show 2*a+1≠i by omega)]
      omega
  · have A := addRow (liftWall v (show a≤a+j by omega)) (show a+j≤a+b+1 by omega) (by omega)
    have C := addRow A (show a+b+1≤2*a by omega) (by omega)
    have D := addRow C (Nat.le_refl _) (by omega)
    refine ⟨addRow D (Nat.le_refl _) (by omega),?_,⟨_,_,rfl⟩,?_,?_,?_⟩
    · simp only [List.sum_cons];omega
    · change 2*a/2=a;omega
    · unfold readIndex;split <;> simp [width] at * <;> omega
    · intro i hi
      simp only [List.count_cons,beq_iff_eq]
      rw [ite_eq_right (show a+j≠i by omega),ite_eq_right (show a+b+1≠i by omega),
        ite_eq_right (show 2*a≠i by omega)]
      omega

def lowerDigits (l : Nat) (y : Shape) : Digits :=
  fun i => if 1≤i ∧ i≤l then y.count i else 0

def smallBody (t l : Nat) (d : Digits) :=
  let j := best d l
  let x := store false (compressed d j) l
  let a := l+1
  let r := t-(x.sum+(6*a+j+1))
  header a j (r%a) (List.replicate (r/a) a ++ x)

def smallRead (N : Nat) (y : Shape) :=
  let l := width y/2-1
  rebuild l (expandDigit ((N-l*l)/2) l (readIndex y) (lowerDigits l y))

theorem smallSpec {N t l : Nat} {d : Digits} (h : 902≤N) (w : N≤2*t+24)
    (size : N=l*l+2*wt d l) (a : 1≤l) (b : l≤12) (bd : Bounded l d) :
    Target t (smallBody t l d) ∧ 4≤width (smallBody t l d) ∧
    width (smallBody t l d)<28 ∧ smallRead N (smallBody t l d)=rebuild l d := by
  let j := best d l
  let x := store false (compressed d j) l
  let r := t-(x.sum+(6*(l+1)+j+1))
  let y := smallBody t l d
  obtain ⟨u,v,_⟩ := bestSpec d l a
  have pos : 1≤j := u
  have cap : j≤l := v
  have z : compressed d j 1=0 := by simp [compressed]
  have V : Wall l x := storeWall false _ _ (fun _ => z)
  have D : Wall (l+1) (List.replicate (r/(l+1)) (l+1) ++ x) :=
    addCopies _ (liftWall V (show l≤l+1 by omega)) (Nat.le_refl _) (by omega)
  have H : Box (l+1) j (r%(l+1)) (List.replicate (r/(l+1)) (l+1) ++ x) y :=
    headSpec (by omega) pos (by omega) (Nat.mod_lt _ (by omega)) D
  have W : x.sum + (6*(l+1)+j+1) ≤ t := reserve h w size a b
  have L := H.len
  have U : y.sum=t := by
    rw [H.weight,List.sum_append,List.sum_replicate_nat,Nat.mul_comm (r/(l+1))]
    have Z := Nat.div_add_mod r (l+1)
    have T : r + (x.sum+(6*(l+1)+j+1))=t := Nat.sub_add_cancel W
    omega
  refine ⟨⟨H.part.1,U,H.part.2,H.head⟩,?_,?_,?_⟩
  · change 4≤width y;omega
  · change width y<28;omega
  have recov : lowerDigits l y=compressed d j := by
    funext i
    rw [lowerDigits]
    split
    · rename_i iok
      rw [H.low i (by omega),List.count_append,List.count_replicate,
        ite_eq_right (by simp;omega),Nat.zero_add]
      exact pullStore false _ _ _ (fun _ => z) iok.1 iok.2
    · rename_i iok
      have r : i≠1 := by omega
      have q : i≠j := by omega
      rw [compressed,ite_eq_right r,ite_eq_right q]
      by_cases k : i=0
      · subst i;exact bd.1.symm
      · exact (bd.2 i (by omega)).symm
  change smallRead N y=_
  unfold smallRead
  dsimp only
  rw [show width y/2-1=l by omega,recov,H.index,show (N-l*l)/2=wt d l by omega,
    undoCompress _ _ _ pos cap]

#print axioms smallSpec
end OPAC.Tail
