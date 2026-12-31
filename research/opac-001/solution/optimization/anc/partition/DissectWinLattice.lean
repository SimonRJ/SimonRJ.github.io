import DissectWinExpand
/-!
The orthogonal change of coordinates for four Jacobi sums.
All identities are integral, and the two mod-3 constraints specify
the image lattice exactly.
-/
namespace OPAC.Crank.Op.Win
noncomputable section
open Dissect (sigma)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

abbrev V := Int × Int × Int × Int
abbrev P := Int × Int

def X (t : V) := t.1+t.2.2.1+t.2.2.2
def Y (t : V) := t.2.1+t.2.2.1-t.2.2.2
def U (t : V) := -t.1-t.2.1+t.2.2.1
def Vv (t : V) := -t.1+t.2.1+t.2.2.2
def cost (t : V) := tri t.1+tri t.2.1+tri t.2.2.1+tri t.2.2.2
def size (t : V) := t.1+t.2.1+t.2.2.1+t.2.2.2
def plain (x y u v : Int) := x*x-3*x+y*y-y+u*u+u+v*v-v
def back (x y u v : Int) : V := ((x-u-v)/3,(y-u+v)/3,(x+y+u)/3,(x-y+v)/3)
def good (x y : Int) := (x+y)%3≠2 ∧ (x-y)%3≠1
instance (x y : Int) : Decidable (good x y) := by unfold good;infer_instance
def allowed (t : V) := good (X t) (Y t)
instance (t : V) : Decidable (allowed t) := by unfold allowed;infer_instance

theorem legal (t : V) : (X t+Y t+U t)%3=0 ∧ (X t-Y t+Vv t)%3=0 := by
  unfold X Y U Vv;omega

theorem backId (t : V) : back (X t) (Y t) (U t) (Vv t)=t := by
  rcases t with ⟨a,b,c,d⟩
  simp [back,X,Y,U,Vv];omega

theorem inverse (x y u v : Int) (h : (x+y+u)%3=0 ∧ (x-y+v)%3=0) :
    X (back x y u v)=x ∧ Y (back x y u v)=y ∧ U (back x y u v)=u ∧
    Vv (back x y u v)=v := by
  simp only [back,X,Y,U,Vv];omega

theorem costEq (t : V) : 6*cost t=plain (X t) (Y t) (U t) (Vv t) := by
  have a := productEven t.1;have b := productEven t.2.1
  have c := productEven t.2.2.1;have d := productEven t.2.2.2
  unfold cost X Y U Vv plain
  grind

theorem costNN (t : V) : 0≤cost t :=
  Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (bnd _).1 (bnd _).1) (bnd _).1) (bnd _).1

theorem sizeEq (t : V) : 3*size t=3*X t+Y t-U t+Vv t := by unfold size X Y U Vv;omega

def flip (t : V) : V :=
  if U t%3=1 then back (X t) (Y t) (-1-U t) (Vv t)
  else back (X t) (Y t) (U t) (1-Vv t)

theorem flipSpec (t : V) (h : ¬allowed t) :
    X (flip t)=X t ∧ Y (flip t)=Y t ∧ ¬allowed (flip t) ∧ flip (flip t)=t ∧
    cost (flip t)=cost t ∧ sigma (size (flip t))= -sigma (size t) := by
  have l := legal t
  have cs := costEq (flip t)
  have ct := costEq t
  have a := sizeEq (flip t)
  have b := sizeEq t
  unfold allowed good at h
  by_cases e : U t%3=1
  · have q : flip t=back (X t) (Y t) (-1-U t) (Vv t) := ite_eq_left e
    have g : X (flip t)=X t ∧ Y (flip t)=Y t ∧ U (flip t)= -1-U t ∧ Vv (flip t)=Vv t := by
      rw [q];apply inverse;omega
    obtain ⟨x,y,u,v⟩ := g
    rw [x,y,u,v] at cs a
    refine ⟨x,y,by unfold allowed good;rw [x,y];exact h,?_,?_,?_⟩
    · rw [flip,ite_eq_left (show U (flip t)%3=1 by omega),x,y,u,v,show -1-(-1-U t)=U t by omega,backId]
    · rw [show plain (X t) (Y t) (-1-U t) (Vv t)=plain (X t) (Y t) (U t) (Vv t) by unfold plain;grind] at cs
      omega
    · unfold sigma;split <;> split <;> omega
  · have q : flip t=back (X t) (Y t) (U t) (1-Vv t) := ite_eq_right e
    have g : X (flip t)=X t ∧ Y (flip t)=Y t ∧ U (flip t)=U t ∧ Vv (flip t)=1-Vv t := by
      rw [q];apply inverse;omega
    obtain ⟨x,y,u,v⟩ := g
    rw [x,y,u,v] at cs a
    refine ⟨x,y,by unfold allowed good;rw [x,y];exact h,?_,?_,?_⟩
    · rw [flip,ite_eq_right (show ¬U (flip t)%3=1 by omega),x,y,u,v,show 1-(1-Vv t)=Vv t by omega,backId]
    · rw [show plain (X t) (Y t) (U t) (1-Vv t)=plain (X t) (Y t) (U t) (Vv t) by unfold plain;grind] at cs
      omega
    · unfold sigma;split <;> split <;> omega

def L (x y a : Int) := if (x+y)%3=0 then 3*a else -1-3*a
def R (x y b : Int) := if (x-y)%3=0 then -3*b else 1+3*b
def push (a b x y : Int) := back x y (L x y a) (R x y b)
def A (t : V) := if (X t+Y t)%3=0 then U t/3 else (-1-U t)/3
def B (t : V) := if (X t-Y t)%3=0 then (-Vv t)/3 else (Vv t-1)/3

theorem pushSpec (a b x y : Int) (h : good x y) :
    X (push a b x y)=x ∧ Y (push a b x y)=y ∧ U (push a b x y)=L x y a ∧
    Vv (push a b x y)=R x y b := by
  unfold push;apply inverse
  unfold L R;unfold good at h;(repeat' split) <;> omega

theorem fromPush (a b x y : Int) (h : good x y) :
    A (push a b x y)=a ∧ B (push a b x y)=b := by
  obtain ⟨p,q,u,v⟩ := pushSpec a b x y h
  rw [A,B,p,q,u,v];unfold L R;(repeat' split) <;> omega

theorem toPush (t : V) (h : allowed t) : push (A t) (B t) (X t) (Y t)=t := by
  have e := legal t
  unfold allowed good at h
  have l : L (X t) (Y t) (A t)=U t := by unfold L A;(repeat' split) <;> omega
  have r : R (X t) (Y t) (B t)=Vv t := by unfold R B;(repeat' split) <;> omega
  rw [push,l,r,backId]

def q (x y : Int) := cost (push 0 0 x y)
def s (x y : Int) := sigma (size (push 0 0 x y))

theorem qEq (x y : Int) (h : good x y) : 6*q x y=x*x-3*x+y*y-y := by
  obtain ⟨p,r,u,v⟩ := pushSpec 0 0 x y h
  rw [q,costEq,p,r,u,v]
  unfold L R plain;(repeat' split) <;> omega

theorem costPush (a b x y : Int) (h : good x y) :
    cost (push a b x y)=Franklin.pentWeight a+Franklin.pentWeight b+q x y := by
  obtain ⟨p,r,u,v⟩ := pushSpec a b x y h
  have e := costEq (push a b x y)
  rw [p,r,u,v] at e
  have le : L x y a*L x y a+L x y a=3*(2*Franklin.pentWeight a) := by
    rw [pentEq];unfold L;split <;> grind
  have re : R x y b*R x y b-R x y b=3*(2*Franklin.pentWeight b) := by
    rw [pentEq];unfold R;split <;> grind
  have z := qEq x y h;unfold plain at e;omega

theorem signPush (a b x y : Int) (h : good x y) :
    sigma (size (push a b x y))=sigma a*(sigma b*s x y) := by
  obtain ⟨p,r,u,v⟩ := pushSpec a b x y h
  obtain ⟨p',r',u',v'⟩ := pushSpec 0 0 x y h
  have e := sizeEq (push a b x y)
  have g := sizeEq (push 0 0 x y)
  rw [p,r,u,v] at e
  rw [p',r',u',v'] at g
  rw [s,←sigmaAdd,←sigmaAdd]
  have pe : (size (push a b x y))%2=(a+(b+size (push 0 0 x y)))%2 := by
    unfold L R at e g
    (repeat' split at e) <;> (repeat' split at g) <;> omega
  unfold sigma;rw [pe]

#print axioms flipSpec
#print axioms costPush
#print axioms signPush
