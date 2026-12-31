import DurfeePF

/-!
Partial fraction constituents of T₅, scaled by 1440. The initial
polynomial and the two periodic corrections are candidates only.
The independent finite-difference checks certify the entire sequence.
-/
namespace OPAC.Durfee.Start

/-- Six decimal digits per entry, constant coefficient first. -/
def digit (t n : Nat) : Int := ((t/1000000^n%1000000 : Nat) : Int)
def phase : Nat → Nat
| 1 => 164700150480165420151200164700151920163980151200166140150480163980152640164700150480165420151200164700151920163980151200166140150480163980152640164700150480165420151200164700151920163980151200166140150480163980152640164700150480165420151200164700151920163980151200166140150480163980152640164700150480165420151200164700151920163980151200166140150480163980152640
| 2 => 302400303120301680302400302400301680303120302400300960303120303120300960302400303120301680302400302400301680303120302400300960303120303120300960302400303120301680302400302400301680303120302400300960303120303120300960302400303120301680302400302400301680303120302400300960303120303120300960302400303120301680302400302400301680303120302400300960303120303120300960
| 3 => 207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560207810214920208170214560
| 4 => 68064067776068256068064067200068544067776067776068544067200068064068256067776068064067680068064067776068256068064067200068544067776067776068544067200068064068256067776068064067680068064067776068256068064067200068544067776067776068544067200068064068256067776068064067680068064067776068256068064067200068544067776067776068544067200068064068256067776068064067680
| 5 => 9030008040008910007680009030007560009390007680008550008040009390007200009030008040008910007680009030007560009390007680008550008040009390007200009030008040008910007680009030007560009390007680008550008040009390007200009030008040008910007680009030007560009390007680008550008040009390007200009030008040008910007680009030007560009390007680008550008040009390007200
| _ => 0
def initial : Nat → Nat
| 1 => 151200135360097920089280060480053280034560030240017280015840007200007200002880002880000000001440
| 2 => 300960246240197280154080119520090720066240047520033120021600014400008640004320002880001440000000
| 3 => 214560167040136800100800079200054720041760025920018720010080007200002880001440000000000000000000
| 4 => 67680053280040320030240021600014400010080005760002880001440000000000000000000000000000000000000
| 5 => 7200007200004320002880001440001440000000000000000000000000000000000000000000000000000000000000
| _ => 0
def quad : Nat → Int
| 1 => 1980
| 2 => 3960
| 3 => 2970
| 4 => 1056
| 5 => 150
| _ => 0
def evenL : Nat → Int
| 1 => -28800
| 2 => -59400
| 3 => -45000
| 4 => -15840
| 5 => -2160
| _ => 0
def oddL : Nat → Int
| 1 => -30600
| 2 => -59400
| 3 => -44100
| 4 => -15840
| 5 => -2340
| _ => 0

open PF

def drift (i : Nat) (n : Int) := if n%2=0 then evenL i else oddL i
def fringe (i : Nat) (r : Nat) := digit (phase i) r
def model (i : Nat) (n : Int) : Int :=
  if n<0 then 0 else if n<16 then digit (initial i) n.toNat else
  quad i*n*n+drift i n*n+fringe i (n%60).toNat

theorem neg (i : Nat) : low (model i) := by
  intro n hn;rw [model,ite_eq_left hn]

def cubic (f : Series) (a : Int) :=
  ∀ n : Int, a≤n → f (n+180) - 3*f (n+120) + 3*f (n+60) - f n=0

theorem law (i : Nat) : cubic (model i) 16 := by
  intro n h
  have v (m : Int) (l : 16≤m) (z : m%60=n%60) (d : m%2=n%2) :
      model i m=quad i*m*m+drift i n*m+fringe i (n%60).toNat := by
    simp only [model,ite_eq_right (show ¬m<0 by omega),ite_eq_right (show ¬m<16 by omega),
      z,drift,d]
  rw [v (n+180) (by omega) (by omega) (by omega),v (n+120) (by omega) (by omega) (by omega),
    v (n+60) (by omega) (by omega) (by omega),v n h rfl rfl]
  grind

theorem stepLaw (k : Nat) {f : Series} {a : Int} (h : cubic f a) : cubic (delta k f) (a+k) := by
  intro n l
  have x := h n (by omega)
  have y := h (n-k) (by omega)
  unfold delta
  rw [show n+180-k=n-k+180 by omega,show n+120-k=n-k+120 by omega,show n+60-k=n-k+60 by omega]
  omega
theorem afterClear (i : Nat) : cubic (clear 5 (model i)) 31 :=
  stepLaw 5 (stepLaw 4 (stepLaw 3 (stepLaw 2 (stepLaw 1 (law i)))))

theorem vanish {f : Series} (h : cubic f 31) (t : ∀ n : Int, 70≤n → n<250 → f n=0) :
    ∀ n : Int, 70≤n → f n=0 := by
  suffices a : ∀ k : Nat, ∀ n : Int, 70≤n → n<k → f n=0 from
    fun n hn => a (n.toNat+1) n hn (by omega)
  intro k
  induction k with
  | zero => intro n hn ne;omega
  | succ k ih =>
    intro n hn e
    by_cases w : n<250
    · exact t n hn w
    have j := h (n-180) (by omega)
    rw [Int.sub_add_cancel,ih (n-180+120) (by omega) (by omega),ih (n-180+60) (by omega) (by omega),
        ih (n-180) (by omega) (by omega)] at j
    omega

theorem zeroG (a b : Nat) (n : Int) (z : (a:Int)*b<n ∨ n<0) :
    gauss a b n=0 := by
  induction a generalizing b n with
  | zero => simp only [gauss];split <;> omega
  | succ a ih =>
    cases b with
    | zero => simp only [gauss,unit];split <;> omega
    | succ b =>
      simp only [Int.natCast_succ,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one] at z
      simp only [gauss];rw [ih b n (by omega),ih (b+1) _ (by
        simp only [Int.natCast_succ,Int.mul_add,Int.mul_one];omega),Int.add_zero]

def offset (i : Nat) : Int := ((i*(i-1)/2 : Nat):Int)
theorem support (i : Nat) (e : 1≤i) (d : i≤5) (t : Int) (h : 70≤t ∨ t<0) :
    g i (t-offset i)=0 := by
  have a : 0≤offset i ∧ offset i≤10 := by
    have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  unfold g delta
  rw [zeroG _ _ _ (by omega),zeroG _ _ _ (by omega),zeroG _ _ _ (by omega)]
  omega
#print axioms afterClear
