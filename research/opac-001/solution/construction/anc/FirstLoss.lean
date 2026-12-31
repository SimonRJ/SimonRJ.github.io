import Coverage
namespace Strip
open Classical OPAC
noncomputable section
def takeOff (Q : Nat) (z : Digit) : Digit :=
  if 2*z.2-z.1+1>0 then (z.1-Q,z.2-Q) else (z.1-Q,z.2)
def putBack (Q : Nat) (z : Digit) : Digit :=
  if 2*z.2-z.1+1>0 then (z.1+Q,z.2+Q) else (z.1+Q,z.2)
theorem off {Q : Nat} {z : Digit} (u : goodD z) (a : ¬thin (Q+1) z) :
    goodD (takeOff Q z) ∧ putBack Q (takeOff Q z)=z ∧ qty z=qty (takeOff Q z)+Q := by
  obtain ⟨l,x⟩ := z
  unfold takeOff putBack thin goodD qty at *
  simp only at *
  split <;> simp only <;> split <;> simp only [Prod.mk.injEq] <;> try omega
  all_goals simp only [and_true];omega
def edit (f : Digit → Digit) : Nat → D → D
| 0,z::t => f z::t
| _+1,[] => []
| 0,[] => []
| i+1,z::t => z::edit f i t
theorem loan {Q k : Nat} {d : D} (s : shape d) (a : ¬narrow (Q+1) k d) :
    ∃ i, i<k ∧ shape (edit (takeOff Q) i d) ∧
    edit (putBack Q) i (edit (takeOff Q) i d)=d ∧
    (edit (takeOff Q) i d).length=d.length ∧
    ∀ j, wt j d=wt j (edit (takeOff Q) i d)+(j+i)*Q := by
  induction k generalizing d with
  | zero => exact (a trivial).elim
  | succ k ih =>
    cases d with
    | nil => exact (a trivial).elim
    | cons z t =>
      obtain ⟨l,x⟩ := z;rw [shape] at s;rw [narrow] at a
      by_cases g : thin (Q+1) (l,x)
      · obtain ⟨i,b,v,e,u,w⟩ := ih s.2 (fun m => a ⟨g,m⟩)
        refine ⟨i+1,by omega,⟨s.1,v⟩,by rw [edit,edit,e],by rw [edit,List.length_cons,u,List.length_cons],?_⟩
        intro j;rw [edit,wt,wt,w,show j+1+i=j+(i+1) by omega,Nat.add_assoc]
      · obtain ⟨v,e,w⟩ := off (z:=(l,x)) s.1 g
        refine ⟨0,by omega,?_,by rw [edit,edit,e],rfl,?_⟩
        · rw [edit];generalize takeOff Q (l,x)=y at v ⊢;cases y;exact ⟨v,s.2⟩
        · intro j;rw [edit,wt,wt,w,Nat.mul_add,Nat.add_zero j];omega
def loanAt (Q : Nat) (t : D) :=
  if e : shape t ∧ ¬narrow (Q+1) 3 t then (loan e.1 e.2).choose else 0
def token (z : Digit) := (14+2*z.2-z.1+1).toNat
def narrowHead : D → Prop
| [] => False
| z::_ => thin 14 z
def mark (z : Digit) (i r : Nat) := i+3*(token z+28*r)
def lend (B : Nat) (d : D) (r : Nat) :=
  let z := atD d
  let i := loanAt (84*B) d.tail
  (z.1+↑((2+i)*(84*B)),(mark z i r:Int))::edit (takeOff (84*B)) i d.tail
theorem tokenLt {z : Digit} (a : thin 14 z) : token z<28 := by unfold thin token at *;omega
theorem markEq {z w : Digit} {i j r t : Nat} (a : thin 14 z) (b : thin 14 w)
    (x : i<3) (y : j<3) (e : mark z i r=mark w j t) (l : z.1=w.1) :
    i=j ∧ z=w ∧ r=t := by
  obtain ⟨f,q⟩ := digitEq x y e
  obtain ⟨g,k⟩ := digitEq (tokenLt a) (tokenLt b) q
  refine ⟨f,Prod.ext l ?_,k⟩
  have h := congrArg Int.ofNat g
  unfold thin token at *
  have h1 := Int.toNat_of_nonneg (show 0≤14+2*z.2-z.1+1 by omega)
  have h2 := Int.toNat_of_nonneg (show 0≤14+2*w.2-w.1+1 by omega)
  omega
theorem loanSpec {Q : Nat} {t : D} (s : shape t) (a : ¬narrow (Q+1) 3 t) :
    let i := loanAt Q t
    i<3 ∧ shape (edit (takeOff Q) i t) ∧ edit (putBack Q) i (edit (takeOff Q) i t)=t ∧
    (edit (takeOff Q) i t).length=t.length ∧
    ∀ j, wt j t=wt j (edit (takeOff Q) i t)+(j+i)*Q := by
  simp only [loanAt,dite_eq_left (show shape t ∧ ¬narrow (Q+1) 3 t from ⟨s,a⟩)]
  exact (loan s a).choose_spec
def borrow (B : Nat) (d : D) := narrowHead d ∧ ¬narrow (84*B+1) 3 d.tail
theorem lenders (n B : Nat) : freq n (borrow B) * B ≤ (parts n).length := by
  apply many (lend B)
  · intro d r s c a b
    obtain ⟨u,v⟩ := a
    cases d with
    | nil => contradiction
    | cons z t =>
      obtain ⟨l,x⟩ := z
      rw [shape] at s
      obtain ⟨i,y,_,e,w⟩ := loanSpec s.2 (show ¬narrow (84*B+1) 3 t from v)
      have f := tokenLt (z:=(l,x)) u
      have g : 84*B≤(2+loanAt (84*B) t)*(84*B) := Nat.le_mul_of_pos_left _ (by omega)
      simp only [lend,List.tail_cons,atD,List.headD_cons,shape,cost,List.length_cons,wt,qty,Nat.one_mul,mark] at c ⊢
      rw [e];have := w 2;simp only [show (1:Nat)+1=2 by rfl] at c ⊢
      exact ⟨⟨⟨by omega,by omega⟩,y⟩,by omega⟩
  · intro d e r t s u _ _ a b _ _ eq
    obtain ⟨v,w⟩ := a;obtain ⟨y,z⟩ := b
    cases d with
    | nil => contradiction
    | cons x d =>
      cases e with
      | nil => contradiction
      | cons l e =>
        obtain ⟨i,_,g,_⟩ := loanSpec (peelS s) w
        obtain ⟨j,_,h,_⟩ := loanSpec (peelS u) z
        simp only [lend,List.tail_cons,atD,List.headD_cons,List.cons.injEq,Prod.mk.injEq,Int.ofNat_inj] at eq
        simp only [List.tail_cons] at i j g h
        have r1 := (digitEq i j eq.1.2).1
        rw [r1] at eq g
        obtain ⟨_,rfl,rfl⟩ := markEq (z:=x) (w:=l) v y j j eq.1.2 (by omega)
        rw [eq.2,h] at g
        rw [g];exact ⟨rfl,rfl⟩
theorem freqUnion {n : Nat} {a b c : D → Prop} (sub : ∀ d, shape d → a d → b d ∨ c d) :
    freq n a ≤ freq n b + freq n c := by
  unfold freq
  have e := List.Nodup.length_le_of_subset ((popNd n).filter (fun d => decide (a d))) (l₂:=(pop n).filter (fun d => decide (b d)) ++ (pop n).filter (fun d => decide (c d)))
  rw [←List.length_append];apply e
  · intro d h
    rw [List.mem_filter,decide_eq_true_eq] at h
    simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    exact (sub d ((popSpec n d).mp h.1).1 h.2).imp (fun x => ⟨h.1,x⟩) (fun x => ⟨h.1,x⟩)
def bad (h : Int) : D → Prop
| [] => True
| (l,x)::_ => ¬active h l x
def threshold (B : Nat) := 4*(scale (84*B+1) B*1)*(scale (84*B+1) B*1)
theorem firstRare {h : Int} (hp : h=2 ∨ h=3) (n B : Nat) (p : 0<B) (big : threshold B≤n) :
    freq n (bad h) * B ≤ 2*(parts n).length := by
  have s : freq n (bad h) ≤ freq n (borrow B) + freq n (narrow (84*B+1) 4) := by
    apply freqUnion;intro d u a
    cases d with
    | nil => exact .inr trivial
    | cons z t =>
      obtain ⟨l,x⟩ := z;rw [shape] at u
      have := window hp u.1 a
      by_cases c : narrow (84*B+1) 3 t
      · exact .inr ⟨by unfold thin;simp only;omega,c⟩
      · exact .inl ⟨by rw [narrowHead];unfold thin;simp only;omega,c⟩
  have k := density (m:=84*B+1) (k:=1) (n:=n) (f:=narrow (84*B+1) 4) p (by decide) big (fun _ _ a => a)
  rw [Nat.pow_one] at k
  have j := Nat.mul_le_mul_right B s;rw [Nat.add_mul] at j;have := lenders n B;omega
#print axioms firstRare
