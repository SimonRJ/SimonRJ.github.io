import CoreRoute
namespace OPAC.Core.Charges.Odd

def pick (m : Bool) (z : Five) := if m then z.c else z.e
def rest (m : Bool) (z : Five) := if m then z.e else z.c
def mode (x : Five) := decide (sign x.charge.a≠sign x.charge.c)
def M (z : Five) := z.b+z.d
def D (z : Five) := z.b-z.d
def W (m : Bool) (z : Five) := z.a+pick m z
def K (m : Bool) (z : Five) := z.a-pick m z

theorem energy (m : Bool) (z : Five) : z.energy =
    residualW (M z)+D z*D z+residualW (W m z)+K m z*K m z+
    2*rest m z*rest m z-rest m z := by
  cases m <;> simp [Five.energy,Five.sq,Five.sum,residualW,M,D,W,K,pick,rest] <;> grind

def rebuild (m : Bool) (z : Five) (d w : Int) : Five :=
  let a := (w+K m z)/2
  let b := (1-M z+d)/2
  let c := (w-K m z)/2
  let e := (1-M z-d)/2
  if m then ⟨a,b,c,e,z.e⟩ else ⟨a,b,z.c,e,c⟩

theorem rebuild_spec (m : Bool) (z : Five) (d w : Int) (p : d%2=(D z+1)%2)
    (q : w%2=W m z%2) :
    let y := rebuild m z d w
    M y=1-M z ∧ D y=d ∧ W m y=w ∧ K m y=K m z ∧ rest m y=rest m z := by
  cases m <;> simp [rebuild,M,D,W,K,pick,rest] at * <;> omega

theorem unique {m : Bool} {y z : Five} (u : M y=M z) (v : D y=D z)
    (w : W m y=W m z) (k : K m y=K m z) (r : rest m y=rest m z) : y=z := by
  cases y; cases z; cases m <;> simp [M,D,W,K,pick,rest] at * <;> omega

theorem opposite {x : Five} (g : x.sum=1) (e : x.e=1) (h : ¬Bad x) :
    sign (pick (mode x) x.charge)= -sign x.charge.a := by
  simp only [pick,mode,decide_eq_true_eq]
  unfold Bad at h
  split <;> simp only [Five.sum,Five.charge] at * <;> unfold sign at * <;> grind

theorem signs {x : Five} (g : x.sum=1) (p : x.e%2=1) :
    sign x.charge.d=sign x.charge.b ∧
    sign x.T.charge.a=sign x.charge.a ∧ sign x.T.charge.b= -sign x.charge.b ∧
    sign x.T.charge.c=sign x.charge.c ∧ sign x.T.charge.d= -sign x.charge.b ∧
    sign x.T.charge.e=sign x.charge.e := by
  unfold Five.sum at g
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold sign <;> split <;> split <;> simp only [Five.charge,Five.T] at * <;> omega

def oddLinear (m : Bool) (x z : Five) :=
  sign x.charge.a*z.a+sign (pick m x.charge)*pick m z+sign (rest m x.charge)*rest m z

theorem separate {x : Five} (m : Bool) (g : x.sum=1) (p : x.e%2=1) (z : Five) :
    bgTheta x z=beta x.charge+oddLinear m x z-sign x.charge.b*M z ∧
    bgTheta x.T z=beta x.charge+oddLinear m x z-sign x.charge.b*(1-M z) := by
  obtain ⟨u,a,b,c,d,e⟩ := signs g p
  have h : beta x.T.charge=beta x.charge-sign x.charge.b := by
    rw [beta,beta,u,a,b,c,d,e];omega
  cases m <;> simp [bgTheta,linear,oddLinear,M,pick,rest,h,u,a,b,c,d,e] <;> grind

theorem bg {x y z : Five} (m : Bool) (g : x.sum=1) (p : x.e%2=1)
    (q : M y=1-M z) (k : K m y=K m z) (r : rest m y=rest m z)
    (v : W m y=W m z ∨ sign (pick m x.charge)= -sign x.charge.a) :
    bgTheta x y=bgTheta x.T z := by
  rw [(separate m g p y).1,(separate m g p z).2,q]
  have s : oddLinear m x y=oddLinear m x z := by
    unfold K at k
    unfold oddLinear
    rw [r]
    rcases v with h|h
    · unfold W at h
      rw [show y.a=z.a by omega, show pick m y=pick m z by omega]
    · rw [h, Int.neg_mul, Int.neg_mul, ←Int.sub_eq_add_neg, ←Int.sub_eq_add_neg,
        ←Int.mul_sub,←Int.mul_sub,k]
  rw [s]

#print axioms bg
#print axioms rebuild_spec
end OPAC.Core.Charges.Odd
