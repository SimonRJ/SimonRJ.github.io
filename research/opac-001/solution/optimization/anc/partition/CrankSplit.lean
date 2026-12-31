import Reflect
/-!
Two reversible cuts used for Berkovich--Garvan pseudo-conjugation.
The first separates the ones. The second cuts after the parts greater
than u, removing u cells from each of those parts.
-/
namespace OPAC.Crank

def Bare (d : Nat) (a : Shape) := Valid d a ∧ ∀ i ∈ a, 2 ≤ i
def ones (x : Shape) := x.count 1
def strip (x : Shape) := x.filter (fun i => 1 < i)
def add (a : Shape) (u : Nat) := a ++ List.replicate u 1

theorem stripSpec {d : Nat} {x : Shape} (h : Valid d x) :
    Bare d (strip x) ∧ add (strip x) (ones x) = x := by
  induction x generalizing d with
  | nil => simp [Bare,Valid,strip,add,ones]
  | cons i x ih =>
    obtain ⟨p,q,h⟩ := h
    obtain ⟨⟨v,w⟩,e⟩ := ih h
    by_cases c : i=1
    · subst i
      have t : strip x=[] := by
        cases z : strip x with
        | nil => rfl
        | cons j l =>
          rw [z] at v w
          have := w j (by simp)
          have := v.2.1
          omega
      have s : strip (1::x)=strip x := by simp [strip]
      rw [s,t]
      rw [t] at e
      exact ⟨by simp [Bare,Valid],by
        change [] ++ List.replicate ((1::x).count 1) 1=_
        simpa [add,ones,List.replicate_succ] using congrArg (List.cons 1) e⟩
    · have g : 1<i := by omega
      have s : strip (i::x)=i::strip x := by simp [strip,g]
      have t : ones (i::x)=ones x := by simp [ones,c]
      rw [s,t]
      exact ⟨⟨⟨p,q,v⟩,List.forall_mem_cons.mpr ⟨by omega,w⟩⟩,congrArg (List.cons i) e⟩

theorem addSpec {d : Nat} {a : Shape} (h : Bare d a) (pd : 0<d) (u : Nat) :
    Valid d (add a u) ∧ strip (add a u)=a ∧ ones (add a u)=u ∧
    (add a u).sum=a.sum+u := by
  induction a generalizing d with
  | nil =>
    induction u generalizing d with
    | zero => simp [add,Valid,ones,strip]
    | succ u ih =>
      obtain ⟨v,e,f,s⟩ := ih (d:=1) (by simp [Bare,Valid]) (by decide)
      rw [show add [] (u+1) = 1::add [] u by simp [add,List.replicate_succ]]
      refine ⟨⟨by decide,pd,v⟩,?_,?_,?_⟩
      · simpa [strip] using e
      · simp [ones] at f ⊢;omega
      · simp only [List.sum_cons];omega
  | cons i a ih =>
    obtain ⟨⟨p,q,v⟩,w⟩ := h
    rw [List.forall_mem_cons] at w
    obtain ⟨r,e,f,s⟩ := ih ⟨v,w.2⟩ p
    rw [show add (i::a) u = i::add a u by rfl]
    refine ⟨⟨p,q,r⟩,?_,?_,?_⟩
    · simpa [strip,show 1<i by omega] using e
    · simpa [ones,List.count_cons,show i≠1 by omega] using f
    · simp only [List.sum_cons];omega

def upper (u : Nat) (a : Shape) := (a.filter (fun i => u<i)).map (·-u)
def lower (u : Nat) (a : Shape) := a.filter (fun i => i≤u)
def join (u : Nat) (z a : Shape) := z.map (u+·) ++ a

theorem splitSpec {d : Nat} {x : Shape} (h : Bare d x) (u : Nat) :
    Valid (d-u) (upper u x) ∧ Bare u (lower u x) ∧ join u (upper u x) (lower u x)=x := by
  induction x generalizing d with
  | nil => simp [Bare,Valid,join,upper,lower]
  | cons i x ih =>
    obtain ⟨⟨p,q,v⟩,w⟩ := h
    rw [List.forall_mem_cons] at w
    obtain ⟨r,b,e⟩ := ih ⟨v,w.2⟩
    by_cases t : u<i
    · have a : upper u (i::x)= (i-u)::upper u x := by simp [upper,t]
      have l : lower u (i::x)=lower u x := by simp [lower,show ¬i≤u by omega]
      rw [a,l]
      exact ⟨⟨by omega,by omega,r⟩,b,by
        simp only [join,List.map_cons,List.cons_append,show u+(i-u)=i by omega]
        exact congrArg (List.cons i) e⟩
    · have a : upper u x=[] := by
        cases g : upper u x with
        | nil => rfl
        | cons j l => rw [g] at r; simp [Valid] at r;omega
      rw [a] at e
      change lower u x = x at e
      have g : upper u (i::x)=upper u x := by simp [upper,t]
      have l : lower u (i::x)=i::lower u x := by simp [lower,show i≤u by omega]
      rw [g,l,a,e]
      exact ⟨trivial,⟨⟨p,by omega,v⟩,List.forall_mem_cons.mpr w⟩,rfl⟩

theorem joinSpec {d u : Nat} {z a : Shape} (h : Valid d z) (b : Bare u a) (p : 0<u) :
    Bare (u+d) (join u z a) ∧ upper u (join u z a)=z ∧ lower u (join u z a)=a ∧
      (join u z a).sum = u*z.length+z.sum+a.sum := by
  induction z generalizing d with
  | nil =>
    obtain ⟨r,_,e⟩ := splitSpec b u
    have a0 : upper u a=[] := by
      cases g : upper u a with
      | nil => rfl
      | cons j l => rw [g] at r;simp [Valid] at r;omega
    rw [a0] at e
    exact ⟨⟨mono b.1 (by omega),b.2⟩,a0,e,by simp [join]⟩
  | cons i z ih =>
    obtain ⟨r,t,v⟩ := h
    obtain ⟨⟨g,w⟩,a1,a2,s⟩ := ih v
    rw [show join u (i::z) a=(u+i)::join u z a by rfl]
    refine ⟨⟨⟨by omega,by omega,g⟩,List.forall_mem_cons.mpr ⟨by omega,w⟩⟩,?_,?_,?_⟩
    · simpa [upper,show u<u+i by omega] using a1
    · simpa [lower,show ¬u+i≤u by omega] using a2
    · simp only [List.length_cons,List.sum_cons,Nat.mul_succ];omega

theorem largeCount (u : Nat) (p : 0<u) (x : Shape) :
    (upper u (strip x)).length=(x.filter (fun i => u<i)).length := by
  unfold upper strip
  rw [List.length_map,List.filter_filter]
  have e : (fun i : Nat => decide (u<i) && decide (1<i))=(fun i => decide (u<i)) := by
    funext i
    simp;omega
  rw [e]

end OPAC.Crank
