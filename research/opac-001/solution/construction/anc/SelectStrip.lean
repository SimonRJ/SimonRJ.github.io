import StripBlock
namespace Strip
noncomputable section
open Classical
def side (h L : Int) := L/(2*(2*h+1))*(2*h+1)
def valid (h L j : Int) :=
  let p := 2*h+1
  let s := side h L
  0≤j ∧ j+p≤L ∧
    ((j+p≤s ∧ j%p=0) ∨ (L-j≤s ∧ (L-j-p)%p=0) ∨
     (s≤j ∧ 2*j+p=L))
def fits (h L x j : Int) := valid h L j ∧ j≤x ∧ x≤j+2*h
def active (h L x : Int) := ∃ j, fits h L x j
theorem unique {h L x j k : Int} (hp : h=2 ∨ h=3)
    (a : fits h L x j) (b : fits h L x k) : j=k := by
  rcases hp with rfl|rfl <;> simp only [fits,valid,side] at a b <;> omega
theorem reflect {h L x j : Int} (q : fits h L x j) :
    fits h L (L-1-x) (L-1-j-2*h) := by
  unfold fits valid at *
  dsimp only at *
  rw [show L-(L-1-j-2*h)-(2*h+1)=j by omega,
    show L-1-j-2*h=L-j-(2*h+1) by omega]
  omega
theorem window {h L x : Int} (hp : h=2 ∨ h=3) (hx : 0≤x ∧ x<L)
    (inactive : ¬active h L x) : -(2*(2*h+1))<2*x-L+1 ∧ 2*x-L+1<2*(2*h+1) := by
  have left (y : Int) (hy : 0≤y) (small : y<side h L) : fits h L y (y/(2*h+1)*(2*h+1)) := by
    rcases hp with rfl|rfl <;> simp only [fits,valid,side] at * <;> omega
  have a : x≥side h L := by
    apply Classical.byContradiction;intro u
    exact inactive ⟨_,left x hx.1 (by omega)⟩
  have b : L-1-x≥side h L := by
    apply Classical.byContradiction;intro u
    have f := reflect (left (L-1-x) (by omega) (by omega))
    rw [show L-1-(L-1-x)=x by omega] at f
    exact inactive ⟨_,f⟩
  rcases hp with rfl|rfl <;> unfold side at * <;> omega
def next (h L x : Int) :=
  if e : active h L x then e.choose + turn h (x-e.choose) else x
theorem nextAt {h L x j : Int} (hp : h=2 ∨ h=3) (q : fits h L x j) :
    next h L x=j+turn h (x-j) := by
  have a : active h L x := ⟨j,q⟩
  rw [next,dite_eq_left a,unique hp a.choose_spec q]
abbrev D := List (Int × Int)
def J : D → D
| [] => []
| (l,x)::t => (l,l-1-x)::J t
def shape : D → Prop
| [] => True
| (l,x)::t => (0≤x ∧ x<l) ∧ shape t
def score : D → Int
| [] => 0
| (l,x)::t => (2*x-l+1)+score t
def area : D → Int → Int
| [],_ => 0
| (l,_)::t,i => (l-1)*i+area t (i+1)
def live (h : Int) : D → Prop
| [] => False
| (l,x)::t => active h l x ∨ live h t
def move (h : Int) : D → D
| [] => []
| (l,x)::t => if active h l x then (l,next h l x)::t else (l,x)::move h t
def iter (h : Int) (d : D) : Nat → D
| 0 => d
| k+1 => move h (iter h d k)
theorem inside {h l j x : Int} (hp : h=2 ∨ h=3) (q : fits h l x j) (k : Nat) :
    fits h l (j+walk h (x-j) k) j := by
  obtain ⟨v,a,b⟩ := q
  have e := (path (h:=h) (x:=x-j) (by omega) (by omega) k).1
  exact ⟨v,by omega⟩
theorem atBlock {h l j x : Int} (hp : h=2 ∨ h=3) (q : fits h l x j) (t : D) (k : Nat) :
    iter h ((l,x)::t) k=(l,j+walk h (x-j) k)::t := by
  induction k with
  | zero => simp [iter,walk];omega
  | succ k ih =>
    have a := inside hp q k
    rw [iter,ih,move,ite_eq_left (show active _ _ _ from ⟨j,a⟩),nextAt hp a,walk]
    simp;congr 1;omega
theorem skip {h l x : Int} (a : ¬active h l x) (t : D) (k : Nat) :
    iter h ((l,x)::t) k=(l,x)::iter h t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,ih,move,ite_eq_right a,iter]
theorem exactReturn {h : Int} (hp : h=2 ∨ h=3) (d : D) (u : live h d) (k : Nat) :
    iter h d k=d ↔ (k:Int)%(2*h+1)=0 := by
  induction d with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    by_cases a : active h l x
    · obtain ⟨j,q⟩ := a
      rw [atBlock hp q,←period (h:=h) (x:=x-j) (by omega) (by unfold fits at q;omega)]
      simp only [List.cons.injEq,Prod.mk.injEq];simp;constructor <;> intro e <;> omega
    · rw [skip a,←ih ((show active h l x ∨ live h t from u).resolve_left a)];simp
theorem inactiveMirror {h l x : Int} (a : ¬active h l x) : ¬active h l (l-1-x) := by
  rintro ⟨j,q⟩
  have v := reflect q
  rw [show l-1-(l-1-x)=x by omega] at v
  exact a ⟨_,v⟩
theorem JJ (d : D) : J (J d)=d := by
  induction d with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    rw [J,J,ih,show l-1-(l-1-x)=x by omega]
theorem areaSame (h : Int) (d : D) (i : Int) : area (move h d) i=area d i := by
  induction d generalizing i with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    rw [move];split <;> simp [area,ih]
theorem whole {h : Int} (hp : h=2 ∨ h=3) (d : D) (u : live h d) (s : shape d) :
    live h (J d) ∧ live h (move h d) ∧ shape (move h d) ∧
    (score (move h d)-score d)%(2*h+1)=1 ∧ move h (J (move h d))=J d := by
  induction d with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    rw [shape] at s
    rw [live] at u
    by_cases a : active h l x
    · rw [move,ite_eq_left a]
      obtain ⟨j,q⟩ := a
      rw [nextAt hp q]
      have v := inside hp q 1
      change fits h l (j+turn h (x-j)) j at v
      have r := reflect v
      refine ⟨.inl ⟨_,reflect q⟩,.inl ⟨_,v⟩,⟨?_,s.2⟩,?_,?_⟩
      · unfold fits valid at v;dsimp only at v;omega
      · rw [score,score,show 2*(j+turn h (x-j))-l+1+score t-(2*x-l+1+score t)=
            2*(turn h (x-j)-(x-j)) by omega]
        exact (laws (h:=h) (x:=x-j) (by omega) (by unfold fits at q;omega)).2.1
      · rw [J,move,ite_eq_left (show active _ _ _ from ⟨_,r⟩),nextAt hp r,J]
        have e := (laws (h:=h) (x:=x-j) (by omega) (by unfold fits at q;omega)).2.2
        rw [show l-1-(j+turn h (x-j))-(l-1-j-2*h)=mirror h (turn h (x-j)) by unfold mirror;omega,e]
        rw [show l-1-j-2*h+mirror h (x-j)=l-1-x by unfold mirror;omega]
    · obtain ⟨b,c,e,f,g⟩ := ih (u.resolve_left a) s.2
      rw [move,ite_eq_right a,J,J,move,ite_eq_right (inactiveMirror a),g,score,score]
      exact ⟨.inr b,.inr c,⟨s.1,e⟩,by rwa [Int.add_sub_add_left],rfl⟩
#print axioms whole
#print axioms exactReturn
#print axioms areaSame
#print axioms window
