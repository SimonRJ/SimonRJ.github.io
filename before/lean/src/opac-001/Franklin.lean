import Beads
namespace OPAC.Franklin
open Beads

def bar : Nat → Nat → Shape → Shape
| 0,_,z => z
| n+1,b,z => (b+n+1)::bar n b z

def run : Shape → Nat
| [] => 0
| a::z => if a=width z+1 then run z+1 else 1

def bot : Shape → Nat
| [] => 0
| a::z => if z=[] then a else bot z

@[simp] theorem bw (n b : Nat) (z : Shape) : width (bar (n+1) b z) = b+n+1 := rfl
@[simp] theorem bl (n b : Nat) (z : Shape) : (bar n b z).length=n+z.length := by
  induction n with
  | zero => simp [bar]
  | succ n ih => rw [bar,List.length_cons,ih];omega

theorem drop (n b : Nat) (z : Shape) : (bar n b z).drop n = z := by
  induction n with
  | zero => simp [bar]
  | succ n ih => simpa [bar] using ih

theorem barSum (n b : Nat) (z : Shape) :
    2*(bar n b z).sum = n*(2*b+n+1)+2*z.sum := by
  induction n with
  | zero => simp [bar]
  | succ n ih => rw [bar,List.sum_cons];grind

theorem bs (n b : Nat) (z : Shape) :
    Strict (bar (n+1) b z) ↔ Strict z ∧ width z ≤ b := by
  induction n with
  | zero => change width z < b+0+1 ∧ Strict z ↔ Strict z ∧ width z ≤ b; simp [and_comm];omega
  | succ n ih =>
    rw [bar,Strict,bw,ih]
    simp

theorem bottom (n b : Nat) (z : Shape) :
    bot (bar (n+1) b z) = if z=[] then b+1 else bot z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bar,bot,ite_eq_right (by simp [bar]),ih]

theorem br (n b : Nat) (z : Shape) :
    run (bar (n+1) b z) = if b=width z then run z+(n+1) else n+1 := by
  induction n with
  | zero => simp [bar,run]
  | succ n ih =>
    rw [bar,run,bw,ite_eq_left (by omega),ih]
    split <;> omega

theorem runBounds {x : Shape} (h : x≠[]) : 0<run x ∧ run x ≤ x.length := by
  have u : ∀ l : Shape, run l ≤ l.length := by
    intro l
    induction l with
    | nil => simp [run]
    | cons a l ih => rw [run,List.length_cons];split <;> omega
  refine ⟨?_,u _⟩
  cases x with
  | nil => contradiction
  | cons a l => rw [run];split <;> omega

theorem botBounds {x : Shape} (v : Strict x) (h : x≠[]) :
    0 < bot x ∧ bot x ≤ width x := by
  induction x with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,vl⟩ := v
    change 0 < bot (a::l) ∧ bot (a::l) ≤ a
    rw [bot]; split
    · omega
    · rename_i g; have := ih vl g; omega

theorem decomp {x : Shape} (v : Strict x) {n : Nat} (h : n+1 ≤ run x) :
    ∃ b z, x = bar (n+1) b z := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => simp [run] at h
    | cons a l =>
      have := v.1
      exact ⟨a-1,l,by simp [bar];omega⟩
  | succ n ih =>
    cases x with
    | nil => simp [run] at h
    | cons a l =>
      rw [run] at h
      split at h
      · rename_i e
        obtain ⟨b,z,rfl⟩ := ih v.2 (by omega)
        rw [bw] at e
        exact ⟨b,z,by rw [e];rfl⟩
      · omega

theorem unsnoc (z : Shape) (v : Strict z) (h : z≠[]) :
    ∃ w, z=w++[bot z] ∧ Strict w ∧ (w=[] ∨ bot z < bot w) := by
  induction z with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,vl⟩ := v
    by_cases e : l=[]
    · subst l; exact ⟨[],by simp [bot],trivial,.inl rfl⟩
    obtain ⟨w,eq,sw,lt⟩ := ih vl e
    rw [bot,ite_eq_right e]
    have t := (botBounds vl e).2
    refine ⟨a::w,by rw [List.cons_append,← eq],⟨?_,sw⟩,.inr ?_⟩
    · cases w with
      | nil => simp [width];omega
      | cons b xs => rw [eq] at ha; exact ha
    · rw [bot];split <;> grind

theorem snoc (w : Shape) (v : Strict w) (s : Nat) (p : 0<s)
    (l : w=[] ∨ s < bot w) :
    Strict (w++[s]) ∧ bot (w++[s])=s ∧
    width (w++[s]) = if w=[] then s else width w := by
  induction w with
  | nil => simp [Strict,bot,width,p]
  | cons a w ih =>
    obtain ⟨ha,vw⟩ := v
    have e := l.resolve_left (by simp)
    rw [bot] at e
    have ll : w=[] ∨ s < bot w := by split at e <;> simp_all
    obtain ⟨t,b,h⟩ := ih vw ll
    rw [List.cons_append,bot,ite_eq_right (by simp)]
    refine ⟨⟨?_,t⟩,b,by simp [width]⟩
    rw [h]
    split at e <;> split <;> first | omega | contradiction

def flip (x : Shape) :=
  let t := run x
  let s := bot x
  if s ≤ t then
    if s < x.length then bar s (width x - s + 1) ((x.drop s).dropLast) else x
  else
    if t < x.length ∨ t+1 < s then bar t (width x - t - 1) (x.drop t ++ [t]) else x

def Pair (x y : Shape) := Strict x ∧ Strict y ∧ flip x=y ∧ flip y=x ∧
    x.sum=y.sum ∧ x.length=y.length+1

theorem pair (n b : Nat) (w : Shape) (v : Strict w) (u : width w ≤ b)
    (l : if w=[] then n+1 ≤ b else n+1 < bot w) :
    Pair (bar (n+1) b (w++[n+1])) (bar (n+1) (b+1) w) := by
  have g : w=[] ∨ n+1 < bot w := by split at l <;> simp_all
  obtain ⟨vs,j,wh⟩ := snoc w v (n+1) (by omega) g
  have ub : width (w++[n+1]) ≤ b := by rw [wh];split at l <;> split <;> grind
  have brx : n+1 ≤ run (bar (n+1) b (w++[n+1])) := by rw [br];split <;> omega
  have bry : run (bar (n+1) (b+1) w) = n+1 := by rw [br,ite_eq_right (by omega)]
  have bx : bot (bar (n+1) b (w++[n+1])) = n+1 := by rw [bottom,ite_eq_right (by simp),j]
  have byy : n+1 < bot (bar (n+1) (b+1) w) := by rw [bottom];split at l <;> split <;> grind
  refine ⟨(bs ..).mpr ⟨vs,ub⟩,(bs ..).mpr ⟨v,by omega⟩,?_,?_,?_,?_⟩
  · simp only [flip,bx,ite_eq_left brx,bl,bw,drop,List.length_append,List.length_cons,
      List.length_nil]
    rw [ite_eq_left (by omega),show b+n+1-(n+1)+1=b+1 by omega]
    simp
  · have ht : n+1 < (bar (n+1) (b+1) w).length ∨ n+1+1 < bot (bar (n+1) (b+1) w) := by
      rw [bl,bottom]
      cases w with
      | nil => simp at l ⊢;omega
      | cons => left;simp
    simp only [flip,bry,ite_eq_right (Nat.not_le.mpr byy),ite_eq_left ht,bw,drop]
    rw [show b+1+n+1-(n+1)-1=b by omega]
  · have a := barSum (n+1) b (w++[n+1])
    have c := barSum (n+1) (b+1) w
    rw [List.sum_append,List.sum_cons,List.sum_nil] at a
    grind
  · simp [Nat.add_assoc]

def pent (i : Int) := bar i.natAbs (if i<0 then i.natAbs-1 else i.natAbs) []
theorem fixedNeg (n : Nat) : flip (bar (n+1) n []) = bar (n+1) n [] := by
  simp [flip,br,bottom,run,bl]
theorem fixedPos (n : Nat) : flip (bar (n+1) (n+1) []) = bar (n+1) (n+1) [] := by
  simp [flip,br,bottom,bl,width];omega
theorem classify (x : Shape) (v : Strict x) :
    (∃ y, Pair x y) ∨ (∃ y, Pair y x) ∨ (∃ i, x=pent i) := by
  by_cases e : x=[]
  · subst x;exact .inr (.inr ⟨0,rfl⟩)
  obtain ⟨p,l⟩ := runBounds e
  have s := (botBounds v e).1
  by_cases d : bot x ≤ run x
  · obtain ⟨n,hn⟩ : ∃ n, bot x=n+1 := ⟨bot x-1,by omega⟩
    obtain ⟨b,z,rfl⟩ := decomp v (n:=n) (by omega)
    rw [bottom] at hn
    have ⟨vz,w⟩ := (bs ..).mp v
    by_cases z0 : z=[]
    · subst z; simp at hn; subst b
      exact .inr (.inr ⟨-((n:Int)+1),by simp [pent,Int.natAbs_neg,show ((n:Int)+1).natAbs=n+1 by omega]⟩)
    rw [ite_eq_right z0] at hn
    obtain ⟨u,r,vu,q⟩ := unsnoc z vz z0
    rw [hn] at r q
    rw [r] at w ⊢
    left
    refine ⟨_,pair n b u vu ?_ ?_⟩
    · cases u with
      | nil => simp [width]
      | cons => exact w
    · split
      · rename_i u0;subst u;simp [width] at w;exact w
      · grind
  · obtain ⟨n,hn⟩ : ∃ n, run x=n+1 := ⟨run x-1,by omega⟩
    obtain ⟨b,z,rfl⟩ := decomp v (n:=n) (by omega)
    obtain ⟨vz,w⟩ := (bs ..).mp v
    rw [hn,bottom] at d
    by_cases z0 : z=[]
    · subst z; simp at d
      by_cases eq : b=n+1
      · subst b
        exact .inr (.inr ⟨(n:Int)+1,by simp [pent,show ((n:Int)+1).natAbs=n+1 by omega,show ¬((n:Int)+1<0) by omega]⟩)
      have be : b=b-1+1 := by omega
      rw [be]
      exact .inr (.inl ⟨_,pair n (b-1) [] trivial (by simp [width]) (by simp;omega)⟩)
    have gap : width z < b := by
      rw [br] at hn
      have := (runBounds z0).1
      split at hn <;> omega
    rw [ite_eq_right z0] at d
    rw [show b=b-1+1 by omega]
    exact .inr (.inl ⟨_,pair n (b-1) z vz (by omega) (by rw [ite_eq_right z0];omega)⟩)

def index (x : Shape) : Int := if bot x = x.length then -(x.length:Int) else x.length
def pentWeight (i : Int) := (3*i*i+i)/2

theorem pentSpec (i : Int) : Strict (pent i) ∧ flip (pent i) = pent i ∧
    index (pent i) = i ∧ ((pent i).sum:Int) = pentWeight i ∧
    ((pent i).length:Int)%2=i%2 := by
  by_cases z : i=0
  · subst i;exact ⟨trivial,rfl,rfl,rfl,rfl⟩
  obtain ⟨n,e⟩ : ∃ n, i.natAbs=n+1 := ⟨i.natAbs-1,by omega⟩
  rw [pent,e]
  split
  · rw [Nat.add_sub_cancel]
    refine ⟨(bs ..).mpr ⟨trivial,by simp [width]⟩,fixedNeg _,?_,?_,?_⟩
    · simp [index,bottom,bl];omega
    · have h := barSum (n+1) n []
      have a : i = -((n:Int)+1) := by omega
      have b : (3*i*i+i) = ((n:Int)+1)*(2*n+(n+1)+1) := by rw [a];grind
      have c : ((2*(bar (n+1) n []).sum:Nat):Int) = ((n:Int)+1)*(2*n+(n+1)+1) := by rw [h];simp
      unfold pentWeight;omega
    · rw [bl,List.length_nil];omega
  · refine ⟨(bs ..).mpr ⟨trivial,by simp [width]⟩,fixedPos _,?_,?_,?_⟩
    · simp [index,bottom,bl];omega
    · have h := barSum (n+1) (n+1) []
      have a : i = (n:Int)+1 := by omega
      have b : (3*i*i+i) = ((n:Int)+1)*(2*(n+1)+(n+1)+1) := by rw [a];grind
      have c : ((2*(bar (n+1) (n+1) []).sum:Nat):Int) = ((n:Int)+1)*(2*(n+1)+(n+1)+1) := by rw [h];simp
      unfold pentWeight;omega
    · rw [bl,List.length_nil];omega

theorem involution {x : Shape} (v : Strict x) :
    Strict (flip x) ∧ flip (flip x)=x ∧ (flip x).sum=x.sum ∧
    (if flip x=x then pent (index x)=x else (flip x).length%2 ≠ x.length%2) := by
  rcases classify x v with ⟨y,_,s,eq,g,q,l⟩|⟨y,s,_,g,eq,q,l⟩|⟨i,rfl⟩
  · rw [eq,ite_eq_right (show y≠x by intro h;rw [h] at l;omega)]
    exact ⟨s,g,q.symm,by omega⟩
  · rw [eq,ite_eq_right (show y≠x by intro h;rw [h] at l;omega)]
    exact ⟨s,g,q,by omega⟩
  · obtain ⟨s,g,j,_⟩ := pentSpec i
    simp [g,j,s]
#print axioms involution
#print axioms pentSpec
end OPAC.Franklin
