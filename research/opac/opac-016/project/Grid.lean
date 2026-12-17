import Horner

namespace Grid
open Horner TailData
set_option maxHeartbeats 2000000

def D : ℤ := 196608000
def S : ℤ := (4*D)^8
def L : ℤ := 4292*(D/3000)
def f : ℤ := 163*(D/1000)
def lo (r : Record) := (r.lo:ℤ)*(D/100)
def hi (r : Record) := (r.hi:ℤ)*(D/100)
def t (r : Record) := hi r + 27*(D/1000)
def k (r : Record) := 2*lo r - 137*(D/1000)
def u (r : Record) := 2*lo r - f
def v (r : Record) := 2*hi r - f
def span := 32*D
def base (r : Record) : P :=
  (List.range 9).map (fun j => r.raw[j]?.getD 0 * (4*D)^(8-j))

def add3 (a b c : ℤ) : P → P
 | [] => [a,b,c]
 | i::[] => [a+i,b,c]
 | i::j::[] => [a+i,b+j,c]
 | i::j::k::p => (a+i)::(b+j)::(c+k)::p

def pen (r : Record) (m h a b c : ℤ) : P :=
 let e := S*r.eNum
 add3 (S*r.gNum*6*D^2*h-e*(6*D*L+a)) (e*(6*D-b)) (-e*c)
   (linear (6*D*m) (-6*D) (base r))

def before (r : Record) (m : ℤ) := pen r m 0 0 0 0
def line (r : Record) (m h a : ℤ) := pen r m h (-20*(a-f)*a) (20*(a-f)) 0
def quad (r : Record) (m h : ℤ) := pen r m h (5*f*f) (-10*f) 5

def right (r : Record) (m : ℤ) : Bool :=
  segment (before r m) L (lo r) 12 &&
   (if r.lo = 300 then
     segment (line r m 0 (lo r)) (lo r) (u r) 12 && ray (quad r m 0) (u r) 1 span
    else
     segment (line r m 0 (lo r)) (lo r) (t r) 12 &&
     segment (line r m 1 (lo r)) (t r) (u r) 12 &&
     segment (quad r m 1) (u r) (k r) 12 &&
     segment (quad r m (-1)) (k r) (v r) 12 &&
     ray (line r m (-1) (hi r)) (v r) 1 span)

def test (r : Record) : Bool :=
 ray (linear (-1) 0 (base r)) L (-1) span &&
 right r (-(11*(D/100))) && right r (11*(D/100))

variable {F : Type*} [Field F]
theorem eval_three (a b c : ℤ) (p : P) (x : F) :
    eval x (add3 a b c p) = a+b*x+c*x^2+eval x p := by
  match p with
  | [] | [_] | [_,_] | _::_::_::_ => simp [add3,eval];ring

theorem base_eval [CharZero F] (r : Record) (y : F) :
    eval ((D:F)*y) (base r) = S*10^12 * TailDrop.poly 8 r.cs y := by
  unfold TailDrop.poly
  simp only [show 8+1=(9:ℕ) by decide]
  simp only [show (9:ℕ)=Nat.succ 8 from rfl]
  dsimp [base,List.range,List.range.loop,eval]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Record.cs,S,D]
  norm_num
  ring
end Grid
