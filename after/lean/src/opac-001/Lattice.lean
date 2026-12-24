import Std
namespace OPAC.Lattice

-- All energies in the first part are doubled to keep calculations integral.
def T (x : Int) := x*(x-1)
def Q (a b : Int) := a*a+4*a*b+b*b+a+b
def D (a b : Int) := 3*a*a+3*b*b+a+b
def shift (k i : Int) := 2*i-2+T k

theorem mirror (m : Int) : T (1-m)=T m := by unfold T; grind
theorem raw (k i m : Int) :
    i+k*k-3-k*(m+k)=i-k*m-3 ∧
    T m + shift k i - T (m+k) = 2*(i-k*m-1) := by
  unfold shift T; constructor <;> grind
theorem rawWeight (k i m : Int) :
    (i-k*(2*m+1))-k*(-1-m)=i-k*m ∧
    k * T (-1-m) + 2*(i-k*(2*m+1)) = k*T m+2*i := by
  unfold T; constructor <;> grind

theorem translations (a b : Int) :
    Q (a-1) (b+1) = Q a b + shift 1 (a-b) ∧
    Q (a+1) b = Q a b + shift 2 (a+2*b+1) ∧
    Q (a-1) b = Q a b + shift 2 (-a-2*b) ∧
    D (a+1) (b-1) = D a b + shift 3 (1+3*(a-b)) ∧
    D (a+1) (b+1) = D a b + shift 3 (2+3*(a+b)) ∧
    Q (a+1) (b+1) = Q a b + shift 3 (2+3*(a+b)) ∧
    D (a-1) (b-1) = D a b + shift 3 (-3*(a+b)) ∧
    Q (a-1) (b-1) = Q a b + shift 3 (-3*(a+b)) := by
  unfold Q D shift T
  repeat' apply And.intro
  all_goals grind

theorem reflected (a b : Int) :
    D (-1-a) b + 2*(-1-a-b) = D a b+2*(a-b) ∧
    D (-1-a) b + 2*(-1-a+b) = D a b+2*(a+b) ∧
    Q (-1-a) (-1-b)+2*(-2-a-b) = Q a b+2*(a+b) := by
  unfold D Q
  repeat' apply And.intro
  all_goals grind

def E (n j : Int) := n*n+n-3*j*j-j
theorem two (n j : Int) :
    E (n+1) j - (n+1) = E n j + n+1 ∧
    E (2*j) j - 2*j = T j ∧ E (-2*j) j + 2*j = T j := by
  unfold E T
  repeat' apply And.intro
  all_goals grind

-- Actual weights below, not doubled.  The two bases have centred
-- indices r and r-3. The offsets count the six-step translations.
def cost (b u : Int) := u*(3*u+b)
theorem six (b u : Int) : cost b (u+1) = cost b u + (b+6*u)+3 := by
  unfold cost; grind

theorem strict (b u : Int) (lo : -2 ≤ b) (hi : b ≤ 2) (h : u≠0) :
    0 < cost b u := by
  unfold cost
  by_cases p : u>0
  · exact Int.mul_pos p (by omega)
  · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)

theorem flatTie (r u : Int) (h : r=0 ∨ r=1) :
    0 ≤ cost (r-3) u ∧ (cost (r-3) u = 0 ↔ u=0 ∨ (r=0 ∧ u=1)) := by
  by_cases hu : u=0
  · subst u; simp [cost]
  by_cases tie : r=0 ∧ u=1
  · obtain ⟨rfl,rfl⟩ := tie; decide
  have g : 0 < cost (r-3) u := by
    unfold cost
    by_cases p : u>0
    · exact Int.mul_pos p (by omega)
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  omega

theorem weightedDrop (r u : Int) (h : r=0 ∨ r=1) :
    (u≠0 → 0 < cost (r-3) u + 2*u) ∧
    0 < cost r u + 2*u + 1 := by
  constructor
  · rw [show cost (r-3) u+2*u=cost (r-1) u by unfold cost; grind]
    exact strict _ _ (by omega) (by omega)
  · rw [show cost r u+2*u+1=cost ((1-r)-3) (-u)+1 by unfold cost; grind]
    have g := (flatTie (1-r) (-u) (by omega)).1
    omega

theorem twoDrop (u : Int) (h : u≠0) : 0 < T (2*u)+2*u := by
  rw [show T (2*u)+2*u=4*(u*u) by unfold T; grind]
  have g : 0 < u*u := by
    by_cases p : u>0
    · exact Int.mul_pos p p
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  omega
#print axioms translations
#print axioms reflected
#print axioms two
#print axioms flatTie
#print axioms weightedDrop
#print axioms twoDrop
end OPAC.Lattice
