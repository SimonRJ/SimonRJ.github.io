import GridState
namespace OPAC.Grid

-- In reading order, a true bit adds a row of the current width and a
-- false bit reduces that width, with final padding at width zero.
private def rowWord : Nat → Nat → Shape → List Bool
  | 0, _, _ => []
  | f+1, b, xs =>
      if 0<b ∧ width xs=b then true :: rowWord f b xs.tail
      else false :: rowWord f (b-1) xs

private def rowsFrom : Nat → List Bool → Shape
  | _, [] => []
  | b, true::w => b::rowsFrom b w
  | b, false::w => rowsFrom (b-1) w

private theorem rowLength (f b : Nat) (xs : Shape) : (rowWord f b xs).length=f := by
  induction f generalizing b xs with
  | zero => rfl
  | succ f ih => rw [rowWord];split <;> simp only [List.length_cons,ih]

private theorem rowRead {f b : Nat} {xs : Shape} (v : Valid b xs)
    (l : xs.sum+b≤f) : rowsFrom b (rowWord f b xs)=xs := by
  induction f generalizing b xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => have := v.1;simp only [List.sum_cons] at l;omega
  | succ f ih =>
    rw [rowWord]
    split
    · rename_i e
      cases xs with
      | nil => simp [width] at e;omega
      | cons x xs =>
        have eq : x=b := e.2
        subst x
        simp only [List.sum_cons] at l
        rw [rowsFrom, List.tail_cons, ih v.2.2 (by omega)]
    · rename_i e
      rw [rowsFrom]
      apply ih
      · cases xs with
        | nil => trivial
        | cons x xs =>
          have E : ¬(0<b ∧ x=b) := e
          exact ⟨v.1,by have := v.2.1;have := v.1;omega,v.2.2⟩
      · cases xs with
        | nil => simp;omega
        | cons x xs => have := v.1;have := v.2.1;omega

def encode (n : Nat) (x : Shape) := (rowWord (2*n+1) n x).reverse
def decode (n : Nat) (w : List Bool) := rowsFrom n w.reverse

private def rest (p : Nat) (s : State) (xs : Shape) :=
  ((if s.first then (width xs:Int) else 0)-xs.length)%p=(s.r:Int)

variable {p n : Nat} {r : Int} {s : State} {xs : Shape}

private theorem takeRow (hp : p=5 ∨ p=7) (a : 0<s.b ∧ s.b≤s.n)
    (b : s.r<p) : rest p (advance p s true) xs ↔ rest p s (s.b::xs) := by
  simp only [advance,ite_eq_left a,rest,width,List.headD_cons,List.length_cons,
    Bool.false_eq_true,ite_true,ite_false]
  cases s.first <;> rcases hp with rfl|rfl <;> simp <;> omega

private theorem walkOne (p : Nat) (s : State) (bit : Bool) (w : List Bool) :
    walk p s (w++[bit])=walk p (advance p s bit) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append,walk,ih]

private theorem walkDead (p : Nat) (w : List Bool) : walk p dead w=dead := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [walk,ih];cases a <;> rfl

private theorem emptyWord (f b : Nat) : rowWord f b []=List.replicate f false := by
  induction f generalizing b with
  | zero => rfl
  | succ f ih =>
    rw [rowWord,ite_eq_right (by simp [width];omega),ih,List.replicate_succ]

private theorem walkPad (p f : Nat) (a : s.n=0) :
    walk p s (List.replicate f false)=s := by
  induction f with
  | zero => rfl
  | succ f ih => rw [List.replicate_succ,walk,ih];simp [advance,a]

private theorem walkEmpty {w : List Bool} (a : s.n=0)
    (v : accept (walk p s w.reverse)=true) :
    w=List.replicate w.length false ∧ s.r=0 := by
  induction w with
  | nil => exact ⟨rfl,(of_decide_eq_true v).2⟩
  | cons bit w ih =>
    rw [List.reverse_cons,walkOne] at v
    cases bit with
    | false =>
      rw [show advance p s false=s by simp [advance,a]] at v
      exact ⟨by rw [List.length_cons,List.replicate_succ];exact congrArg (false::·) (ih v).1,(ih v).2⟩
    | true =>
      rw [show advance p s true=dead by simp [advance,a];omega,walkDead] at v
      contradiction

private theorem enter {f : Nat} (hp : p=5 ∨ p=7) (v : Valid s.b xs) (e : xs.sum=s.n)
    (l : xs.sum+s.b≤f) (u : rest p s xs) :
    accept (walk p s (rowWord f s.b xs).reverse)=true := by
  induction f generalizing s xs with
  | zero =>
    cases xs with
    | nil => simp [rest,width] at u;simp [accept,walk,rowWord,← e];omega
    | cons x xs => have := v.1;simp only [List.sum_cons] at l;omega
  | succ f ih =>
    cases xs with
    | nil =>
      have a : s.n=0 := e.symm
      simp [rest,width] at u
      rw [emptyWord,List.reverse_replicate,walkPad p _ a]
      simp [accept,a];omega
    | cons x xs =>
      obtain ⟨hx,hb,hv⟩ := v
      simp only [List.sum_cons] at e l
      rw [rowWord]
      by_cases y : x=s.b
      · subst x
        have a : 0<s.b ∧ s.b≤s.n := ⟨hx,by omega⟩
        have R : s.r<p := by
          unfold rest at u;rcases hp with rfl|rfl <;> omega
        rw [ite_eq_left (by exact ⟨hx,rfl⟩),List.reverse_cons,walkOne,List.tail_cons]
        have H := (takeRow (xs:=xs) hp a R).mpr u
        have D : (advance p s true).b=s.b := by simp [advance,a]
        rw [←D]
        apply ih (xs:=xs) _ _ _ H
        · rwa [D]
        · simp [advance,a];omega
        · rw [D];omega
      · have D : advance p s false=⟨s.n,s.b-1,s.r,s.first⟩ := by
          simp [advance,show s.n≠0 by omega,show s.b≠0 by omega]
        rw [ite_eq_right (fun a=>y a.2),List.reverse_cons,walkOne,D]
        exact ih (s:=⟨s.n,s.b-1,s.r,s.first⟩) (xs:=x::xs)
          ⟨hx,by dsimp;omega,hv⟩ (by rw [List.sum_cons];exact e)
          (by rw [List.sum_cons];dsimp;omega) u

private theorem rowsPad (f b : Nat) : rowsFrom b (List.replicate f false)=[] := by
  induction f generalizing b with
  | zero => rfl
  | succ f ih => rw [List.replicate_succ,rowsFrom,ih]

private theorem leave {w : List Bool} (hp : p=5 ∨ p=7) (b : s.r<p)
    (v : accept (walk p s w.reverse)=true) :
    let x := rowsFrom s.b w
    Valid s.b x ∧ x.sum=s.n ∧ rest p s x ∧ rowWord w.length s.b x=w := by
  induction w generalizing s with
  | nil =>
    have h : s.n=0 ∧ s.r=0 := of_decide_eq_true v
    simp [rowsFrom,Valid,h,rest,width,rowWord]
  | cons bit w ih =>
    by_cases a : s.n=0
    · obtain ⟨W,E⟩ := walkEmpty a v
      have L : rowsFrom s.b (bit::w)=[] := by rw [W,rowsPad]
      dsimp only;rw [L,emptyWord]
      exact ⟨trivial,a.symm,by simp [rest,width,E],W.symm⟩
    rw [List.reverse_cons,walkOne] at v
    dsimp only
    cases bit with
    | false =>
      by_cases c : s.b=0
      · rw [show advance p s false=dead by simp [advance,c,a],walkDead] at v
        contradiction
      have D : advance p s false=⟨s.n,s.b-1,s.r,s.first⟩ := by simp [advance,c,a]
      rw [D] at v
      obtain ⟨q,t,R,E⟩ := ih (s:=⟨s.n,s.b-1,s.r,s.first⟩) b v
      dsimp only at q t E
      have U := (OPAC.cap q).2
      rw [rowsFrom,List.length_cons,rowWord,ite_eq_right (by omega),E]
      exact ⟨mono q (by omega),t,R,rfl⟩
    | true =>
      by_cases c : 0<s.b ∧ s.b≤s.n
      · have D : (advance p s true).b=s.b := by simp [advance,c]
        have N : (advance p s true).n=s.n-s.b := by simp [advance,c]
        have H : (advance p s true).r<p := by
          simp [advance,c]
          rcases hp with rfl|rfl <;> omega
        obtain ⟨q,t,R,E⟩ := ih H v
        rw [D] at q R E
        rw [N,D] at t
        rw [rowsFrom,List.length_cons,rowWord,ite_eq_left (by exact ⟨c.1,rfl⟩),List.tail_cons,E]
        exact ⟨⟨c.1,Nat.le_refl _,q⟩,by rw [List.sum_cons];omega,(takeRow hp c b).mp R,rfl⟩
      · rw [show advance p s true=dead by simp [advance,c],walkDead] at v
        contradiction

private theorem score (hp : p=5 ∨ p=7) :
    rest p (root p n r) xs ↔ rank xs%p=r%p := by
  change rank xs%p=(((r%p).toNat):Int) ↔ _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

theorem enc {p n : Nat} {r : Int} {x : Shape} (hp : p=5 ∨ p=7) (v : IsPart x)
    (s : x.sum=n) (u : rank x%p=r%p) :
    (encode n x).length=2*n+1 ∧ cap p n r (encode n x)=1 ∧ decode n (encode n x)=x := by
  have l : (encode n x).length=2*n+1 := by rw [encode,List.length_reverse,rowLength]
  have q := mono v (Nat.le_trans (show width x ≤ x.sum by cases x <;> simp [width]) (Nat.le_of_eq s))
  refine ⟨l,?_,?_⟩
  · have a := enter (f:=2*n+1) (s:=root p n r) hp q s (by dsimp [root];omega) ((score hp).mpr u)
    change accept (walk p (root p n r) (encode n x))=true at a
    rw [cap,l,Nat.sub_self,mass,ite_eq_left a]
  · rw [decode,encode,List.reverse_reverse];exact rowRead q (by omega)

theorem dec {p n : Nat} {r : Int} {w : List Bool} (hp : p=5 ∨ p=7)
    (l : w.length=2*n+1) (a : cap p n r w=1) :
    IsPart (decode n w) ∧ (decode n w).sum=n ∧ rank (decode n w)%p=r%p ∧
    encode n (decode n w)=w := by
  rw [cap,l,Nat.sub_self,mass] at a
  have T : accept (walk p (root p n r) w.reverse.reverse)=true := by
    rw [List.reverse_reverse];split at a <;> first | assumption | contradiction
  have B : (root p n r).r<p := by unfold root;dsimp;rcases hp with rfl|rfl <;> omega
  obtain ⟨v,s,u,e⟩ := leave hp B T
  refine ⟨(OPAC.cap v).1,s,(score hp).mp u,?_⟩
  rw [List.length_reverse,l] at e
  change rowWord (2*n+1) n (decode n w)=w.reverse at e
  rw [encode,e,List.reverse_reverse]

#print axioms enc
#print axioms dec
end OPAC.Grid
