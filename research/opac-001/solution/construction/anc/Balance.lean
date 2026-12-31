import Distance
namespace Strip
open Classical OPAC OPAC.Port
noncomputable section
def total (l : List D) (f : D → Nat) := (l.map f).sum
theorem addT (l : List D) (f g : D → Nat) :
    total l (fun x => f x+g x)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold total at *;simp only [List.map_cons,List.sum_cons,ih];omega
theorem mulT (l : List D) (f : D → Nat) (k : Nat) :
    total l (fun x => k*f x)=k*total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => unfold total at *;simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
theorem constT (l : List D) (k : Nat) : total l (fun _ => k)=k*l.length := by
  induction l with
  | nil => simp [total]
  | cons x l ih => unfold total at *;simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ];omega
theorem monoT {l : List D} {f g : D → Nat} (a : ∀ x ∈ l, f x≤g x) : total l f≤total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    unfold total at *;rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (a x (by simp)) (ih fun d e => a d (by simp [e]))
theorem eqT {l : List D} {f g : D → Nat} (a : ∀ x ∈ l, f x=g x) : total l f=total l g :=
  congrArg List.sum (List.map_congr_left a)
def yes (P : Prop) : Nat := if P then 1 else 0
theorem countT (n : Nat) (f : D → Prop) : total (pop n) (fun d => yes (f d))=freq n f := by
  unfold freq total
  generalize pop n=l
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : f x <;> simp [yes,h,←ih,Nat.add_comm]
def mainBlock (h : Int) (n : Nat) := (pop n).filter (fun d => decide (¬bad h d))
theorem mainMem {h : Int} {n : Nat} {d : D} :
    d ∈ mainBlock h n ↔ (shape d ∧ cost d=n) ∧ ¬bad h d := by
  rw [mainBlock,List.mem_filter,decide_eq_true_eq,popSpec]
theorem direct {h : Int} {d : D} (a : ¬bad h d) : live h d ∧ first h d=1 := by
  cases d with
  | nil => exact (a trivial).elim
  | cons z t =>
    obtain ⟨l,x⟩ := z; rw [bad,not_not] at a
    exact ⟨.inl a,by rw [first,ite_eq_left a]⟩
theorem blockClosed {h : Int} (hp : h=2 ∨ h=3) {d : D} {n : Nat}
    (a : d ∈ mainBlock h n) : move h d ∈ mainBlock h n := by
  obtain ⟨⟨v,c⟩,b⟩ := mainMem.mp a
  have u := (whole hp d (direct b).1 v).2.2.1
  refine mainMem.mpr ⟨⟨u,by rw [←(measure u).2,(extent d v u).1,(measure v).2,c]⟩,?_⟩
  cases d with
  | nil => exact (b trivial).elim
  | cons z t =>
    obtain ⟨l,x⟩ := z;rw [bad,not_not] at b
    rw [move,ite_eq_left b,bad,not_not]
    obtain ⟨j,f⟩ := b;rw [nextAt hp f];exact ⟨j,inside hp f 1⟩
theorem rotate {h : Int} (hp : h=2 ∨ h=3) (n : Nat) (g : D → Nat) :
    total (mainBlock h n) (fun d => g (move h d))=total (mainBlock h n) g := by
  let l := mainBlock h n
  have nd : l.Nodup := (popNd n).filter _
  have dt : (l.map (move h)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y a b ne e
    have t (d : D) (v : d ∈ l) := (whole hp d (direct (mainMem.mp v).2).1 (mainMem.mp v).1.1).2.2.2.2
    have u := t x a
    rw [e,t y b] at u
    exact ne (by rw [←JJ x,←u,JJ])
  have sub : l.map (move h) ⊆ l := by
    intro x a;obtain ⟨y,b,rfl⟩ := List.mem_map.mp a;exact blockClosed hp b
  have p := (List.perm_ext_iff_of_nodup dt nd).mpr (by
    intro d;refine ⟨fun a => sub a,?_⟩;intro a;apply Classical.byContradiction;intro v
    have e := (List.nodup_cons.mpr ⟨v,dt⟩).length_le_of_subset (l₂:=l) (by
      intro x h;rcases List.mem_cons.mp h with rfl|b;exact a;exact sub b)
    simp at e;omega)
  simpa only [total,List.map_map,Function.comp_def] using (p.map g).sum_nat
def target (h : Nat) (f : Nat → Nat) := h*f (h+1)+(h+1)*f h
def halfN (s : Bool) := (Hybrid.T.half s).toNat
theorem twoSizes (s : Bool) : halfN s=2 ∨ halfN s=3 := by cases s <;> decide
theorem jump {s : Bool} {n : Nat} (ok : good s n) {d : D} (a : d ∈ mainBlock (Hybrid.T.half s) n) :
    let h := halfN s
    let x := width (read d)
    let y := width (read (move (Hybrid.T.half s) d))
    (y=x+(h+1) ∧ dist ok d=h+1) ∨ (x=y+h ∧ dist ok d=h) := by
  obtain ⟨⟨v,_⟩,b⟩ := mainMem.mp a
  obtain ⟨u,t⟩ := direct b
  obtain ⟨w,l,_⟩ := movement (Hybrid.T.hp s) v u
  have q := moveDist ok v u
  rw [t,Int.natCast_one,Int.one_mul] at q
  have := Hybrid.T.hp s
  dsimp only [halfN];omega
theorem balance {s : Bool} {n : Nat} (ok : good s n) (f : Nat → Nat) :
    let L := mainBlock (Hybrid.T.half s) n
    (2*halfN s+1)*total L (fun d => f (dist ok d))=target (halfN s) f*L.length := by
  let L := mainBlock (Hybrid.T.half s) n
  let h := halfN s
  let W := fun d => width (read d)
  let V := fun d => W (move (Hybrid.T.half s) d)
  have e : total L (fun d => (2*h+1)*f (dist ok d)+f (h+1)*W d+f h*V d) =
      total L (fun d => target h f+f (h+1)*V d+f h*W d) := by
    apply eqT;intro d a
    have b : (V d=W d+(h+1) ∧ dist ok d=h+1) ∨ (W d=V d+h ∧ dist ok d=h) := jump ok a
    unfold target
    rcases b with ⟨b,c⟩|⟨b,c⟩ <;> rw [b,c] <;> grind
  have r : total L V=total L W := rotate (Hybrid.T.hp s) n W
  rw [addT,addT,addT,addT,mulT,mulT,mulT,mulT,mulT,constT,r] at e
  exact Nat.add_right_cancel (Nat.add_right_cancel e)
#print axioms balance
