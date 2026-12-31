import TailPayload

/-! Choosing the missing digit, encoding its address in the largest part,
and proving that sufficient weight remains for the filler. -/
namespace OPAC.Tail

def value (d : Digits) (i : Nat) := i*d i

def best (d : Digits) : Nat → Nat
| 0 => 1
| l+1 =>
  let j := best d l
  if value d j < value d (l+1) then l+1 else j

theorem bestSpec (d : Digits) (l : Nat) (h : 1≤l) :
    1≤best d l ∧ best d l≤l ∧
    ∀ i, 1≤i → i≤l → value d i≤value d (best d l) ∧
      (value d i = value d (best d l) → best d l≤i) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases z : l=0
    · subst l
      have e : best d 1=1 := by simp [best]
      rw [e]
      refine ⟨by omega,by omega,?_⟩
      intro i h t;rw [show i=1 by omega];simp
    obtain ⟨a,b,c⟩ := ih (by omega)
    rw [best]
    dsimp only
    split
    · refine ⟨by omega,by omega,?_⟩
      intro i hi g
      by_cases y : i=l+1
      · subst i;simp
      · have := c i hi (by omega)
        omega
    · refine ⟨by omega,by omega,?_⟩
      intro i hi g
      by_cases y : i=l+1
      · subst i;omega
      · exact c i hi (by omega)

theorem wtMax (d : Digits) (l M : Nat) (g : ∀ i, 1≤i → i≤l → value d i≤M) :
    wt d l≤l*M := by
  induction l with
  | zero => simp [wt,tot]
  | succ l ih =>
    have a := ih (fun i j k => g i j (by omega))
    have b := g (l+1) (by omega) (by omega)
    unfold value at b
    rw [wtStep,Nat.succ_mul l M]
    omega

structure Plan where
  sm : Bool
  l : Nat
  j : Nat
deriving DecidableEq

def plan (l : Nat) (d : Digits) : Plan :=
  if l≤12 then ⟨true,l,best d l⟩ else ⟨false,l,1⟩

def triBase (l : Nat) := l*(l-1)/2
def smallTop (l j : Nat) := 51 + 2*(triBase l+j-1)
def Plan.top (p : Plan) := if p.sm then smallTop p.l p.j else 2*p.l+2
def Plan.a (p : Plan) := if p.sm then 26 else p.l+1

def locate (z : Nat) : Nat → Nat
| 0 => 0
| k+1 => if triBase (k+1)≤z then k+1 else locate z k

def readPlan (w : Nat) : Plan :=
  if w%2=0 then ⟨false,(w-2)/2,1⟩
  else
    let z := (w-51)/2
    let l := locate z 12
    ⟨true,l,z-triBase l+1⟩

set_option maxHeartbeats 1000000 in
theorem smallTable : ∀ l j : Fin 13, 1≤j.val → j.val≤l.val →
    51≤smallTop l.val j.val ∧ smallTop l.val j.val≤205 ∧ extra l.val≤90 ∧
    readPlan (smallTop l.val j.val) = ⟨true,l.val,j.val⟩ := by
  decide +kernel

def payload (p : Plan) (d : Digits) := store p.sm (blank d p.j) p.l

structure Ready (t l : Nat) (d : Digits) (p : Plan) : Prop where
  len : p.l=l
  pos : 1≤p.j
  le : p.j≤l
  big : p.sm=false → p.j=1
  bound : ceiling p.sm l<p.a
  enough : 2≤p.a
  top : 2*p.a-1≤p.top
  tall : 28≤p.top
  back : readPlan p.top=p
  room : (payload p d).sum + 2*p.top + p.a ≤ t

theorem feasible {N t l : Nat} {d : Digits} (hi : 16000≤N)
    (lo : N≤2*t+24) (g : N=l*l+2*wt d l) :
    Ready t l d (plan l d) := by
  have nz : 1≤l := by
    by_cases z : l=0
    · subst l; simp [wt,tot] at g;omega
    · omega
  rw [plan]
  split
  · rename_i sm
    let j := best d l
    obtain ⟨x,y,b⟩ := bestSpec d l nz
    have pos : 1≤j := x
    have le : j≤l := y
    have w := wtMax d l (value d j) (fun i u v => (b i u v).1)
    have q := Nat.le_trans w (Nat.mul_le_mul_right (value d j) sm)
    unfold value at q
    obtain ⟨L,U,e,H⟩ := smallTable ⟨l,by omega⟩ ⟨j,by omega⟩ pos le
    change 51≤smallTop l j at L
    change smallTop l j≤205 at U
    change extra l≤90 at e
    have f := Nat.mul_le_mul sm sm
    have c := storeCost true (blank d j) l
    have z := blankCost d j l pos
    rw [ite_eq_left le] at z
    rw [ite_eq_left rfl] at c
    change Ready t l d ⟨true,l,j⟩
    refine ⟨rfl,pos,le,by simp,?_,by change 2≤26;omega,?_,?_,H,?_⟩
    · change 2*l+1<26;omega
    · change 2*26-1≤smallTop l j;omega
    · change 28≤smallTop l j;omega
    · change (store true (blank d j) l).sum+2*smallTop l j+26≤t
      omega
  · rename_i big
    have y : 13≤l := by omega
    have f : 10*l+34 ≤ l*l := by
      obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le y
      rw [e,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
    have c := storeCost false (blank d 1) l
    have z := blankCost d 1 l (by omega)
    rw [ite_eq_left nz] at z
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at c
    refine ⟨rfl,Nat.le_refl _,nz,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
    · change l<l+1;omega
    · change 2≤l+1;omega
    · change 2*(l+1)-1≤2*l+2;omega
    · change 28≤2*l+2;omega
    · change readPlan (2*l+2)=_
      rw [readPlan,ite_eq_left (by omega),show (2*l+2-2)/2=l by omega]
    · change (store false (blank d 1) l).sum+2*(2*l+2)+(l+1)≤t
      omega

#print axioms bestSpec
#print axioms feasible
end OPAC.Tail
