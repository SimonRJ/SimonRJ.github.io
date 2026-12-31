import CrankSquare
/-!
A bijective comparison of the two fixed sets, with no appeal to any
partition identity. Parity of the number of residual ones decides
whether the Durfee excess diagram contains a part equal to its cap.
-/
namespace OPAC.Crank
open Port Fibre
variable {n : Nat}

def pack (u : Nat) (a : Shape) (e : Nat) : Nat × Shape :=
  if e%2=0 then (u,u::add a (e/2)) else (u+1,add a (e/2))
def unpack (r : Nat) (m : Shape) : Nat × Shape × Nat :=
  if width m=r then (r,strip m.tail,2*ones m.tail)
  else (r-1,strip m,2*ones m+1)

theorem packSpec {u e n : Nat} {a : Shape} (p : 0<u) (h : Bare u a)
    (s : u*(u+2)+2*a.sum+e=n) :
    let z := pack u a e
    Valid z.1 z.2 ∧ z.1*z.1+2*z.2.sum=n ∧ unpack z.1 z.2=(u,a,e) := by
  obtain ⟨v,k,l,c⟩ := addSpec h p (e/2)
  have := (cap v).2
  rw [Nat.mul_add] at s
  unfold pack
  split
  · dsimp only
    refine ⟨⟨p,Nat.le_refl _,v⟩,?_,?_⟩
    · rw [List.sum_cons];omega
    · simp only [unpack,show width (u::add a (e/2))=u by rfl,↓reduceIte,List.tail_cons,k,l]
      rw [show 2*(e/2)=e by omega]
  · dsimp only
    refine ⟨mono v (by omega),?_,?_⟩
    · rw [Nat.succ_mul,Nat.mul_succ];omega
    · rw [unpack,ite_eq_right (by omega),k,l,show 2*(e/2)+1=e by omega,Nat.add_sub_cancel]

theorem unpackSpec {r n : Nat} {m : Shape} (hi : 2≤n) (h : Valid r m)
    (s : r*r+2*m.sum=n) :
    let z := unpack r m
    0<z.1 ∧ Bare z.1 z.2.1 ∧ z.1*(z.1+2)+2*z.2.1.sum+z.2.2=n ∧
      pack z.1 z.2.1 z.2.2=(r,m) := by
  have p : 0<r := by
    by_cases t : r=0
    · subst r;cases m <;> simp [Valid] at * <;> omega
    · omega
  unfold unpack
  split
  · rename_i e
    cases m with
    | nil => change 0=r at e;omega
    | cons i l =>
      change i=r at e;subst i
      obtain ⟨b,k⟩ := stripSpec h.2.2
      have t := (addSpec b p (ones l)).2.2.2
      rw [k] at t
      refine ⟨p,b,?_,?_⟩
      · rw [List.sum_cons] at s
        dsimp only [List.tail_cons]
        rw [Nat.mul_add];omega
      · dsimp only [List.tail_cons]
        rw [pack,ite_eq_left (by omega),show 2*ones l/2=ones l by omega,k]
  · rename_i e
    obtain ⟨g,w⟩ := cap h
    have g' := mono g (show width m≤r-1 by omega)
    have t : 0<r-1 := by
      by_cases q : r=1
      · subst r;cases m <;> simp [Valid] at * <;> omega
      · omega
    obtain ⟨b,k⟩ := stripSpec g'
    have c := (addSpec b t (ones m)).2.2.2
    rw [k] at c
    refine ⟨t,b,?_,?_⟩
    · dsimp only
      have id : (r-1)*(r-1+2)+1=r*r := by
        cases r with
        | zero => omega
        | succ r => simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ];omega
      omega
    · dsimp only
      rw [pack,ite_eq_right (by omega),show (2*ones m+1)/2=ones m by omega,k,show r-1+1=r by omega]

def packFixed (d : FixedData n) : Durfee n :=
  ⟨pack d.val.1 d.val.2.1 d.val.2.2,by
    obtain ⟨p,g,s⟩ := d.property
    exact ⟨(packSpec p g s).1,(packSpec p g s).2.1⟩⟩
def unpackSquare (hi : 2≤n) (d : Durfee n) : FixedData n :=
  ⟨unpack d.val.1 d.val.2,by
    obtain ⟨p,g,s,_⟩ := unpackSpec hi d.property.1 d.property.2
    exact ⟨p,g,s⟩⟩
def packBijection (hi : 2≤n) : Bij (FixedData n) (Durfee n) where
  f := packFixed
  g := unpackSquare hi
  left d := Subtype.ext (packSpec d.property.1 d.property.2.1 d.property.2.2).2.2
  right d := Subtype.ext (unpackSpec hi d.property.1 d.property.2).2.2.2

def fixedBijection (hi : 2≤n) : Bij (Fixed hi) (Dihedral.SelfConj n) :=
  ((fixedParameters hi).trans (packBijection hi)).trans (squareCoordinates n).symm

#print axioms fixedBijection
end OPAC.Crank
