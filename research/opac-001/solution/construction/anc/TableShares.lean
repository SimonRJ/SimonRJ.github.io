import SeriesKernel
namespace Strip.Series
open Poly
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def geom (i : Nat) : Nat → Poly
| 0 => mono 0 1
| j+1 => mul (geom i j) (add (mono 0 1) (mono (i*2^j) 1))
def num (h i : Nat) : Nat → Poly
| 0 => mono 0 0
| j+1 => add (num h i j) (mono (i*j) (remaining h (j+1)).toNat)
def factor (h i : Nat) :=
  if h=0 then mul (geom i 10) (geom i 10) else
    mul (num h i (2*(2*h+1))) (geom (i*2*(2*h+1)) 10)
def product (h : Nat) : Nat → Poly
| 0 => mono 0 1
| d+1 => mul (product h d) (factor h (d+1))
def series (h : Nat) : Nat → Poly
| 0 => mono 0 1
| d+1 => add (series h d) (mul (mono ((d+1)^2) 1) (product h (d+1)))
def percent (a b : Nat) := (2*1000000*(a-b)+a)/(2*a)
def row (h n d a b z : Nat) :=
  d^2≤n ∧ n<(d+1)^2 ∧ n<1024 ∧ coefficient (series 0 d) n=a ∧
  coefficient (series h d) n=b ∧ percent a b=z

theorem check (h n d a b z : Nat)
    (t : d^2≤n ∧ n<(d+1)^2 ∧ n<1024 ∧ size (series 0 d)<2^640 ∧
    size (series h d)<2^640 ∧ fast (2^640) n (series 0 d)/(2^640)^n=a ∧
    fast (2^640) n (series h d)/(2^640)^n=b ∧ percent a b=z) :
    row h n d a b z := by
  obtain ⟨u,v,l,x,y,g,f,e⟩ := t
  exact ⟨u,v,l,(extract _ _ _ x).trans g,(extract _ _ _ y).trans f,e⟩
theorem share54 : row 2 54 7 386155 64970 831751 := by apply check;decide +kernel
#print axioms share54
theorem share254 : row 2 254 15 313891991306665 2253772051760 992820 := by apply check;decide +kernel
#print axioms share254
theorem share504 : row 2 504 22 2869289850802400662045 1703543674151625320 999406 := by apply check;decide +kernel
#print axioms share504
theorem share75 : row 3 75 8 8118264 2200793 728908 := by apply check;decide +kernel
#print axioms share75
theorem share355 : row 3 355 18 387632532919029223 8990549522269000 976807 := by apply check;decide +kernel
#print axioms share355
theorem share705 : row 3 705 26 76364642479247406973532354 244331065510626474430351 996800 := by apply check;decide +kernel
#print axioms share705
end Strip.Series
