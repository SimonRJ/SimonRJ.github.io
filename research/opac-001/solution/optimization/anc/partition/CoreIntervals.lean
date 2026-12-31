import CoreSort
namespace OPAC.Core
abbrev stamp (x : Shape) := (bg x, crank x)
def upto (n k : Nat) := (fast (n+k+1) n k).map stamp
def block (n k : Nat) := (((fast (n+k) (n-k) k).filter (can k)).map (k::·)).map stamp

theorem full (n : Nat) : keys n = upto n n := by
  unfold keys upto
  rw [← computed_eq, computed, Nat.two_mul]

theorem extension {n k : Nat} {x y : List Key} (h : k+1 ≤ n)
    (a : (block n (k+1)).Perm x)
    (b : (upto n k).Perm y) :
    (upto n (k+1)).Perm (x++y) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold upto
    rw [fast,ite_eq_left (show k≤n by omega),List.map_append]
    unfold block at a
    rw [Nat.succ_sub_succ_eq_sub] at a
    exact a.append b

def interval (z : Key) : List Key :=
  [(z.1,z.2),(z.1,z.2+1),(z.1,z.2+2),(z.1,z.2+3),(z.1,z.2+4)]

def intervals (l : List Key) := l.flatMap interval

def special : List Key := [(0,-1),(0,1),(0,2),(0,3),(0,5)]
def exceptional := (List.replicate 4 special).flatten
def unitSlots := intervals (List.replicate 4 (0,0))

end OPAC.Core
