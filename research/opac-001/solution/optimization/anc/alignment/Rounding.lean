/-! Two-tree rounding. A binary tree with labelled leaves is matched to another one of the same
size by refining a column of counts, as in the rounded evaluator. The two directions of the
procedure are inverse to each other, so it numbers the leaves of the first tree. -/
namespace OPAC.Rounding
variable {α β : Type}

inductive Bin (α : Type) where
  | nil
  | leaf (a : α)
  | fork (l r : Bin α)

namespace Bin
def size : Bin α → Nat
  | nil => 0
  | leaf _ => 1
  | fork l r => l.size+r.size
def leaves : Bin α → List α
  | nil => []
  | leaf a => [a]
  | fork l r => l.leaves++r.leaves
def child (b : Bool) : Bin α → Bin α
  | fork l r => cond b r l
  | _ => nil
/-- The node at a path written from the node up to the root. -/
def node (t : Bin α) : List Bool → Bin α
  | [] => t
  | b::p => child b (t.node p)
theorem sizeLeaves (t : Bin α) : t.size=t.leaves.length := by
  induction t <;> simp_all [size,leaves]
theorem childSize (b : Bool) (t : Bin α) : (child b t).size≤t.size := by
  cases t <;> cases b <;> simp [child,size]
end Bin
open Bin

/-- `r*c/m`, rounded down when `e` holds and up otherwise; zero for `m=0`. -/
def cell (e : Bool) (r c m : Nat) : Nat := (r*c+cond e 0 (m-1))/m

theorem cellLe (e : Bool) {r c m : Nat} (h : c≤m) : cell e r c m≤r := by
  unfold cell
  rcases Nat.eq_zero_or_pos m with rfl|z
  · simp
  · have a := Nat.mul_le_mul_left r h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul z,Nat.succ_mul]
    cases e <;> dsimp only [cond] <;> omega

theorem cellSum (e : Bool) {r c d m : Nat} (s : c+d=m) (h : r≤m) :
    cell e r c m+cell (!e) r d m=r := by
  have main : ∀ c d, c+d=m → (r*c)/m+(r*d+(m-1))/m=r := by
    intro c d s
    rcases Nat.eq_zero_or_pos m with z|z
    · subst z;simp;omega
    · have t : r*c+r*d=m*r := by rw [←Nat.mul_add,s,Nat.mul_comm]
      have a := Nat.div_add_mod (r*c) m
      have b := Nat.mod_lt (r*c) z
      have u : (r*d+(m-1))/m=r-(r*c)/m := by
        have q : (r*c)/m≤r := by
          have x : r*c≤m*r := by omega
          exact Nat.div_le_of_le_mul x
        have y : m*(r-(r*c)/m)=m*r-m*((r*c)/m) := Nat.mul_sub ..
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm,y];omega
        · rw [Nat.succ_mul,Nat.mul_comm (r-r*c/m) m,y];omega
      have q : (r*c)/m≤r := Nat.div_le_of_le_mul (by omega)
      omega
  unfold cell
  cases e
  · have := main d c (by omega);simp only [cond,Bool.not_false,Nat.add_zero];omega
  · have := main c d s;simpa using this

/-- The joint counts of the nodes of two trees with node sizes `f` and `g`. -/
def joint (f g : List Bool → Nat) : List Bool → List Bool → Nat
  | [],q => g q
  | b::p,[] => f (b::p)
  | b::p,j::q => cell (b==j) (joint f g (b::p) q) (joint f g p (j::q)) (joint f g p q)
termination_by p q => p.length+q.length

section
variable {f g : List Bool → Nat}
theorem jointSymm (e : f []=g []) (p q : List Bool) : joint f g p q=joint g f q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [joint,e]
  | cons b p ih =>
    induction q with
    | nil => simp [joint]
    | cons j q jh =>
      rw [joint,joint,jh,ih,ih]
      unfold cell
      rw [Nat.mul_comm,show (b==j)=(j==b) by cases b <;> cases j <;> rfl]
theorem jointMono (m : ∀ j q, g (j::q)≤g q) (p : List Bool) (j : Bool) (q : List Bool) :
    joint f g p (j::q)≤joint f g p q := by
  induction p with
  | nil => simp only [joint];exact m j q
  | cons b p ih => rw [joint];exact cellLe _ ih
theorem jointSplit (m : ∀ b p, f (b::p)≤f p) (z : f []=g []) {q : List Bool}
    (s : g (false::q)+g (true::q)=g q) (p : List Bool) :
    joint f g p (false::q)+joint f g p (true::q)=joint f g p q := by
  induction p with
  | nil => simpa only [joint] using s
  | cons b p ih =>
    rw [joint,joint]
    have k : joint f g (b::p) q≤joint f g p q := by
      rw [jointSymm z,jointSymm z p];exact jointMono m _ _ _
    have c := cellSum (b==false) ih k
    cases b <;> exact c
theorem jointTop (m : ∀ b p, f (b::p)≤f p) (z : f []=g []) (p r q : List Bool) :
    joint f g (r++p) q≤joint f g p q := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons b r ih =>
    refine Nat.le_trans ?_ ih
    rw [List.cons_append,jointSymm z,jointSymm z (r++p)]
    exact jointMono m _ _ _
end

/-- Refine a column of counts to one half of the current interval. -/
def refine : List Nat → List Bool → Bool → Nat → List Nat
  | m::c::cs,b::bs,j,y => y::refine (c::cs) bs j (cell (b==j) c y m)
  | _,_,_,y => [y]
def column (f : List Bool → Nat) (p : List Bool) : List Bool → List Nat
  | [] => [f p]
  | b::bs => f p::column f (b::p) bs

theorem columnHead (f : List Bool → Nat) (p s : List Bool) :
    ∃ cs, column f p s=f p::cs := by cases s <;> exact ⟨_,rfl⟩
theorem columnLast (f : List Bool → Nat) (p s : List Bool) :
    (column f p s).getLastD 0=f (s.reverse++p) := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨cs,e⟩ := columnHead f (b::p) s
    have := ih (b::p)
    rw [column,e]
    rw [e] at this
    simp only [List.getLastD_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at this ⊢
    exact this
theorem refined (f g : List Bool → Nat) (p s q : List Bool) (j : Bool) :
    refine (column (fun x => joint f g x q) p s) s j (joint f g p (j::q))=
      column (fun x => joint f g x (j::q)) p s := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨cs,e⟩ := columnHead (fun x => joint f g x q) (b::p) s
    have := ih (b::p)
    rw [e] at this
    rw [column,e,refine,column]
    congr 1
    rw [←this,joint]

/-- The turns from the root to a leaf. -/
def find [DecidableEq α] : Bin α → α → List Bool
  | fork l r,a => if a∈l.leaves then false::find l a else true::find r a
  | _,_ => []
/-- Descend the second tree while refining the column. -/
def seek (s : List Bool) : Bin β → List Nat → Option β
  | nil,_ => none
  | leaf b,_ => some b
  | fork l r,c =>
    let t := refine c s false l.size
    if t.getLastD 0≠0 then seek s l t else seek s r (refine c s true r.size)
/-- The leaf of `S` matched to the leaf `a` of `T`. -/
def pair [DecidableEq α] (T : Bin α) (S : Bin β) (a : α) : Option β :=
  let s := find T a
  seek s S (column (fun p => (T.node p).size) [] s)

section
variable [DecidableEq α] [DecidableEq β] {T : Bin α} {S : Bin β}
omit [DecidableEq α] in
theorem nodeMono (T : Bin α) (b : Bool) (p : List Bool) :
    (T.node (b::p)).size≤(T.node p).size := childSize b _
theorem findLeaf {t : Bin α} {a : α} (m : a∈t.leaves) (p : List Bool) (h : T.node p=t) :
    T.node ((find t a).reverse++p)=leaf a := by
  induction t generalizing p with
  | nil => cases m
  | leaf b => simp only [leaves,List.mem_singleton] at m;subst m;simpa [find] using h
  | fork l r il ir =>
    unfold find;split
    · rename_i k
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact il k _ (by rw [node,h];rfl)
    · rename_i k
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ir ((List.mem_append.mp m).resolve_left k) _ (by rw [node,h];rfl)

abbrev count (T : Bin α) (S : Bin β) := joint (fun p => (T.node p).size) (fun q => (S.node q).size)

theorem seekAhead (z : T.size=S.size) (s : List Bool) (t : Bin β) (d : t.leaves.Nodup)
    (q : List Bool) (h : S.node q=t) (o : count T S s.reverse q=1) :
    ∃ b∈t.leaves, seek s t (column (fun x => count T S x q) [] s)=some b ∧
      count T S s.reverse ((find t b).reverse++q)=1 := by
  induction t generalizing q with
  | nil =>
    have := jointTop (f:=fun p => (T.node p).size) (g:=fun q => (S.node q).size) (nodeMono T) z [] s.reverse q
    rw [List.append_nil] at this
    simp only [count] at o
    rw [o,joint,h] at this;cases this
  | leaf b => exact ⟨b,by simp [leaves],rfl,by simpa [find] using o⟩
  | fork l r il ir =>
    simp only [leaves,List.nodup_append] at d
    have hl : S.node (false::q)=l := by rw [node,h];rfl
    have hr : S.node (true::q)=r := by rw [node,h];rfl
    have sum := jointSplit (f:=fun p => (T.node p).size) (g:=fun q => (S.node q).size) (nodeMono T) z (q:=q)
      (by simp only [hl,hr,h,size]) s.reverse
    have tl := refined (fun p => (T.node p).size) (fun q => (S.node q).size) [] s q false
    have tr := refined (fun p => (T.node p).size) (fun q => (S.node q).size) [] s q true
    simp only [joint] at tl tr
    rw [hl] at tl;rw [hr] at tr
    have la := columnLast (fun x => count T S x (false::q)) [] s
    rw [List.append_nil] at la
    simp only [count] at o la il ir ⊢
    simp only [seek,tl,tr,la]
    split
    · rename_i k
      obtain ⟨b,m,e,u⟩ := il d.1 _ hl (by omega)
      refine ⟨b,List.mem_append_left _ m,e,?_⟩
      rw [find,if_pos m]
      simpa using u
    · rename_i k
      obtain ⟨b,m,e,u⟩ := ir d.2.1 _ hr (by omega)
      refine ⟨b,List.mem_append_right _ m,e,?_⟩
      rw [find,if_neg (fun w => d.2.2 _ w _ m rfl)]
      simpa using u

theorem seekBack (z : T.size=S.size) (s : List Bool) (t : Bin β) {b : β} (m : b∈t.leaves)
    (q : List Bool) (h : S.node q=t) (o : count T S s.reverse q=1)
    (u : count T S s.reverse ((find t b).reverse++q)=1) :
    seek s t (column (fun x => count T S x q) [] s)=some b := by
  induction t generalizing q with
  | nil => cases m
  | leaf c => simp only [leaves,List.mem_singleton] at m;subst m;rfl
  | fork l r il ir =>
    have hl : S.node (false::q)=l := by rw [node,h];rfl
    have hr : S.node (true::q)=r := by rw [node,h];rfl
    have sum := jointSplit (f:=fun p => (T.node p).size) (g:=fun q => (S.node q).size) (nodeMono T) z (q:=q)
      (by simp only [hl,hr,h,size]) s.reverse
    have tl := refined (fun p => (T.node p).size) (fun q => (S.node q).size) [] s q false
    have tr := refined (fun p => (T.node p).size) (fun q => (S.node q).size) [] s q true
    simp only [joint] at tl tr
    rw [hl] at tl;rw [hr] at tr
    have la := columnLast (fun x => count T S x (false::q)) [] s
    rw [List.append_nil] at la
    have low : ∀ (x w : List Bool), count T S s.reverse (w++x)≤count T S s.reverse x := by
      intro x w
      have := jointTop (f:=fun q => (S.node q).size) (g:=fun q => (T.node q).size)
        (nodeMono S) z.symm x w s.reverse
      simp only [count]
      rwa [jointSymm z,jointSymm z s.reverse x]
    simp only [count] at o la il ir u low ⊢
    simp only [seek,tl,tr,la]
    rw [find] at u
    split at u
    · rename_i k
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at u
      have := low (false::q) (find l b).reverse
      rw [if_pos (by omega)]
      exact il k _ hl (by omega) u
    · rename_i k
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at u
      have := low (true::q) (find r b).reverse
      rw [if_neg (by omega)]
      exact ir ((List.mem_append.mp m).resolve_left k) _ hr (by omega) u

/-- Matching and then matching back returns the leaf. -/
theorem paired (z : T.size=S.size) (d : S.leaves.Nodup) {a : α} (m : a∈T.leaves) :
    ∃ b∈S.leaves, pair T S a=some b ∧ pair S T b=some a := by
  have start : ∀ {γ δ : Type} [DecidableEq γ] (T : Bin γ) (S : Bin δ), T.size=S.size →
      (fun p => (T.node p).size)=(fun x => joint (fun p => (T.node p).size) (fun q => (S.node q).size) x []) := by
    intro γ δ _ T S z
    funext x;cases x
    · simpa [joint,node] using z
    · simp [joint]
  have one : count T S (find T a).reverse []=1 := by
    have := findLeaf (T:=T) m [] rfl
    rw [List.append_nil] at this
    have e := congrFun (start T S z) (find T a).reverse
    simp only [count]
    rw [←e,this];rfl
  obtain ⟨b,n,e,u⟩ := seekAhead z (find T a) S d [] rfl one
  refine ⟨b,n,?_,?_⟩
  · unfold pair;dsimp only
    rw [start T S z];exact e
  · unfold pair;dsimp only
    rw [start S T z.symm]
    rw [List.append_nil] at u
    have w : count S T (find S b).reverse []=1 := by
      have := findLeaf (T:=S) n [] rfl
      rw [List.append_nil] at this
      have e := congrFun (start S T z.symm) (find S b).reverse
      simp only [count]
      rw [←e,this];rfl
    apply seekBack z.symm (find S b) T m [] rfl w
    rw [List.append_nil]
    simp only [count] at u ⊢
    rw [jointSymm z.symm];exact u
end

/-- Bisect a list of trees; a single tree stands for itself. -/
def bisect : List (Bin α) → Bin α
  | [] => nil
  | [t] => t
  | a::b::l => fork (bisect ((a::b::l).take ((a::b::l).length/2)))
      (bisect ((a::b::l).drop ((a::b::l).length/2)))
termination_by l => l.length
decreasing_by all_goals simp;omega
theorem bisectLeaves (l : List (Bin α)) : (bisect l).leaves=l.flatMap leaves := by
  fun_induction bisect l with
  | case1 => rfl
  | case2 => simp
  | case3 a b l x y =>
    rw [leaves,x,y,←List.flatMap_append,List.take_append_drop]
/-- Bisect the integers in `[a,b)`. -/
def interval (a b : Nat) : Bin Nat :=
  if b≤a then nil else if b=a+1 then leaf a else
    fork (interval a ((b+a)/2)) (interval ((b+a)/2) b)
termination_by b-a
theorem intervalLeaves (a b : Nat) : (interval a b).leaves=List.range' a (b-a) := by
  fun_induction interval a b with
  | case1 a b h => simp [leaves,Nat.sub_eq_zero_of_le h]
  | case2 => simp [leaves]
  | case3 a b h k x y =>
    rw [leaves,x,y]
    have e := List.range'_append (s:=a) (m:=(b+a)/2-a) (n:=b-(b+a)/2) (step:=1)
    rw [Nat.one_mul] at e
    rw [show a+((b+a)/2-a)=(b+a)/2 by omega] at e
    rw [e];congr 1;omega
#print axioms paired
end OPAC.Rounding
