import CoreChargeInverse
namespace OPAC.Core.Charges

structure Five where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
deriving DecidableEq, Repr

namespace Five
def sum (x : Five) := x.a+x.b+x.c+x.d+x.e
def L (x : Five) := x.b+2*x.c+3*x.d+4*x.e
def Q (x : Five) := x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d+x.e*x.e-
                     (x.a*x.b+x.b*x.c+x.c*x.d+x.d*x.e+x.e*x.a)
def charge (x : Five) : Five :=
  ⟨x.a+x.e,-x.a+x.b+x.e,-x.b+x.c,-x.c+x.d-x.e,-x.d-x.e⟩
def rho (x : Five) : Five := ⟨x.e,x.a,x.b,x.c,x.d⟩
def T (x : Five) : Five := ⟨x.a,x.b+x.e,x.c+x.e,x.d,-x.e⟩
def Z (x : Five) := x.rho.L
def sq (x : Five) := x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d+x.e*x.e
def energy (x : Five) := 2*x.sq-x.sum
def alpha (y : Five) : Five :=
  let u := (3*y.a+2*y.b+y.c-y.e-1)/5
  ⟨y.a-u,y.a+y.b-2*u,y.a+y.b+y.c-2*u,-y.e-u,u⟩

theorem zero (x : Five) : x.charge.sum=0 := by unfold sum charge;dsimp;omega
theorem back (x : Five) (h : x.sum=1) : x.charge.alpha=x := by
  cases x
  simp [sum,charge,alpha] at *
  omega
theorem weight (x : Five) (h : x.sum=1) : 1+x.charge.b+x.charge.c-2*x.charge.e=x.L := by
  simp [charge,sum,L] at *;omega

set_option maxHeartbeats 1200000 in
theorem quadratic (x : Five) (h : x.sum=1) :
    5*x.charge.sq+2*x.charge.L=10*x.Q-2 := by
  have e : 5*x.charge.sq+2*x.charge.L-10*x.Q =
      -2 + 2*(5*x.e-1)*(x.sum-1) := by
    simp only [charge,sq,L,Q,sum]
    grind
  simp only [h,Int.sub_self,Int.mul_zero] at e
  omega

theorem rotation (x : Five) (h : x.sum=1) :
    x.rho.sum=1 ∧ x.rho.Q=x.Q ∧ x.Z=x.L+1-5*x.e := by
  simp only [Z,L,rho,Q,sum] at *;omega
theorem pair (x : Five) (h : x.sum=1) :
    x.T.sum=1 ∧ x.T.T=x ∧ x.T.Q=x.Q+x.e ∧ x.T.Z=x.Z+5*x.e := by
  have e : x.T.Q=x.Q+x.e*x.sum := by simp only [Q,T,sum];grind
  rw [h,Int.mul_one] at e
  refine ⟨?_,?_,e,?_⟩
  · simp only [sum,T] at *;omega
  · cases x;simp [T];omega
  · simp only [Z,L,rho,T];omega
end Five

def lower (c j : Int) := if c%2=0 then c/2+j else (c+1)/2-j
def upper (c j : Int) := c-lower c j
def recover (x y : Int) := if (x+y)%2=0 then x-(x+y)/2 else (x+y+1)/2-x
def tri (j : Int) := 2*j*j-j
def sign (x : Int) : Int := if x%2=0 then 1 else -1
def loc (i x y : Int) := 5*x*x+i*x+5*y*y+(i+5)*y

theorem localInverse (x y : Int) :
    lower (x+y) (recover x y)=x ∧ upper (x+y) (recover x y)=y := by
  unfold upper lower recover;split <;> omega
theorem localBack (c j : Int) : recover (lower c j) (upper c j)=j := by
  unfold upper recover lower
  split <;> split <;> omega

theorem localEnergy (i c j : Int) :
    2*loc i (lower c j) (upper c j)=5*c*c+(2*i+5)*c+10*tri j := by
  have e (x y : Int) :
      2*loc i x y=5*(x+y)*(x+y)+(2*i+5)*(x+y)+5*(x-y)*(x-y-1) := by
    unfold loc;grind
  rw [e,show lower c j+upper c j=c by unfold upper;omega]
  by_cases t : c%2=0
  · rw [show lower c j-upper c j=2*j by unfold upper lower;rw [ite_eq_left t];omega]
    unfold tri;grind
  · rw [show lower c j-upper c j=1-2*j by unfold upper lower;rw [ite_eq_right t];omega]
    unfold tri;grind

def join (c j : Five) : Vector
| 0 => lower c.a j.a
| 1 => lower c.b j.b
| 2 => lower c.c j.c
| 3 => lower c.d j.d
| 4 => lower c.e j.e
| 5 => upper c.a j.a
| 6 => upper c.b j.b
| 7 => upper c.c j.c
| 8 => upper c.d j.d
| 9 => upper c.e j.e
| _ => 0

def project (v : Vector) : Five := ⟨five v 0,five v 1,five v 2,five v 3,five v 4⟩
def residual (v : Vector) : Five := ⟨recover (v 0) (v 5),recover (v 1) (v 6),
    recover (v 2) (v 7),recover (v 3) (v 8),recover (v 4) (v 9)⟩

theorem split_join (c j : Five) : project (join c j)=c ∧ residual (join c j)=j := by
  cases c;cases j
  constructor
  · simp [project,five,join,upper];omega
  · simp [residual,join,localBack]

theorem join_split (v : Vector) (i : Nat) (u : i<10) : join (project v) (residual v) i=v i := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [project,residual,five,join,(localInverse ..).1,(localInverse ..).2]

theorem ten_join (c j : Five) : ten (join c j)=c.sum := by
  simp [ten,join,upper,Five.sum];omega

theorem size_join (c j : Five) :
    2*size (join c j)=5*c.sq+2*c.L+5*c.sum+10*j.energy := by
  have e (v : Vector) : size v = loc 0 (v 0) (v 5)+loc 1 (v 1) (v 6)+loc 2 (v 2) (v 7)+
      loc 3 (v 3) (v 8)+loc 4 (v 4) (v 9) := by
    simp [size,ten,loc];omega
  rw [e]
  simp only [join,Int.mul_add,localEnergy]
  simp only [Five.sq,Five.L,Five.sum,Five.energy,tri]
  grind

theorem size_lattice (a j : Five) (h : a.sum=1) :
    size (join a.charge j)=5*(a.Q+j.energy)-1 := by
  have := size_join a.charge j
  have := a.quadratic h
  have := a.zero
  omega

#print axioms size_lattice
end OPAC.Core.Charges
