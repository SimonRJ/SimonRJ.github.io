import CrankBinomial
/-! Identifying the q-binomial sum with the literal crank on partitions
of each size at least two. -/
namespace OPAC.Crank.Op
open Fibre Port
noncomputable section

theorem addLaws {x : Shape} (h : IsPart x) (t : Nat) :
    IsPart (add x t) ∧ ones (add x t)=ones x+t ∧ (add x t).sum=x.sum+t := by
  have l (a b : Nat) : List.replicate (a+b) 1=List.replicate a 1 ++ List.replicate b 1 := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  obtain ⟨v,g⟩ := stripSpec (mono h (Nat.le_succ _))
  obtain ⟨f,_,q,b⟩ := addSpec v (by omega) (ones x+t)
  have a : add (strip x) (ones x+t)=add x t := by
    unfold add at g ⊢;rw [l,←List.append_assoc,g]
  have u := (addSpec v (by omega) (ones x)).2.2.2
  rw [g] at u
  rw [a] at f q b
  exact ⟨(cap f).1,q,by omega⟩

theorem suffix {x : Shape} (h : IsPart x) (t : Nat) (g : t≤ones x) :
    ∃ y, IsPart y ∧ add y t=x := by
  obtain ⟨v,w⟩ := stripSpec (mono h (Nat.le_succ _))
  let y := add (strip x) (ones x-t)
  have a : IsPart y := (cap (addSpec v (by omega) (ones x-t)).1).1
  have e : add y t=x := by
    have f (a b : Nat) : List.replicate (a+b) 1=List.replicate a 1 ++ List.replicate b 1 := by
      induction a with
      | zero => simp
      | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
    unfold y add
    rw [List.append_assoc,←f,Nat.sub_add_cancel g];exact w
  exact ⟨y,a,e⟩

theorem addPerm (n t : Nat) (h : t≤n) :
    ((parts (n-t)).map (fun x => add x t)).Perm
      ((parts n).filter (fun x => t≤ones x)) := by
  apply (List.perm_ext_iff_of_nodup (ndmap (f:=fun x => add x t) (Tail.ndParts _) (fun _ _ e => List.append_cancel_right e))
    ((Tail.ndParts n).filter _)).mpr
  intro x
  rw [List.mem_map,List.mem_filter,partsEq,decide_eq_true_eq]
  constructor
  · rintro ⟨y,b,rfl⟩
    obtain ⟨v,s⟩ := (partsEq _ _).mp b
    obtain ⟨r,a,c⟩ := addLaws v t
    exact ⟨⟨r,by omega⟩,by omega⟩
  · rintro ⟨⟨v,s⟩,b⟩
    obtain ⟨y,d,rfl⟩ := suffix v t b
    have a := (addLaws d t).2.2
    exact ⟨y,(partsEq _ _).mpr ⟨d,by omega⟩,rfl⟩

theorem transposePerm (n : Nat) : ((parts n).map conjugate).Perm (parts n) := by
  have d : ((parts n).map conjugate).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Tail.ndParts n)
    intro a b ha hb ne g
    apply ne
    have t := congrArg conjugate g
    rw [(conjugation _ ((partsEq _ _).mp ha).1).2.2.2,
        (conjugation _ ((partsEq _ _).mp hb).1).2.2.2] at t
    exact t
  apply (List.perm_ext_iff_of_nodup d (Tail.ndParts _)).mpr
  intro x
  rw [List.mem_map]
  have f {x : Shape} (u : x∈parts n) : conjugate x∈parts n := by
    obtain ⟨v,e⟩ := (partsEq _ _).mp u
    obtain ⟨g,_,s,_⟩ := conjugation _ v
    exact (partsEq _ _).mpr ⟨g,s.trans e⟩
  exact ⟨by rintro ⟨y,t,rfl⟩;exact f t,
    fun t => ⟨_,f t,(conjugation _ ((partsEq _ _).mp t).1).2.2.2⟩⟩

def valAt (u : Nat) (x : Shape) := if u=0 then OPAC.width x else score u x
def term (p : Int) (u : Nat) (i : Int) (x : Shape) := base p (i+u-valAt u x)

theorem valAdd (u t : Nat) (x : Shape) (l : u=0 → t>0 → x≠[]) :
    valAt u (add x t)=valAt u x := by
  unfold valAt
  split
  next h =>
    cases t with
    | zero => simp [add]
    | succ t => cases x with
      | nil => exact False.elim (l h (by omega) rfl)
      | cons => rfl
  next h => simp [score,add,show ¬u<1 by omega]

theorem Wsum (p : Int) (u k n : Nat) (l : n≤k) (i : Int) :
    W p u k n (i+u)=total (parts n) (term p u i) := by
  rw [Wfuel p (f:=n+k+1) (by omega)]
  have p1 : (enumP (n+k+1) n k).Perm (parts n) := by
    apply (List.perm_ext_iff_of_nodup (OPAC.unique _ _ _ (by omega)) (Tail.ndParts _)).mpr
    intro x
    rw [spec _ _ _ _ (by omega),partsEq]
    exact ⟨fun ⟨v,e⟩ => ⟨(cap v).1,e⟩,fun ⟨v,e⟩ => ⟨mono v (by have := Tail.widthSum x;omega),e⟩⟩
  have c := permSum (p1.map (count p u (i+u)))
  unfold total
  rw [c]
  by_cases b : u=0
  · subst u
    rw [←permSum ((transposePerm n).map (count p 0 (i+↑(0:Nat)))),List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    obtain ⟨v,_,e,_⟩ := conjAux _ _ ((partsEq _ _).mp hx).1 rfl
    have r {d : Nat} {x : Shape} (g : Valid d x) : score 0 x=x.length := by
      induction x generalizing d with
      | nil => rfl
      | cons i x ih => have t := scoreCons 0 i x;rw [ih g.2.2,mark,ite_eq_left g.1] at t
                       rw [List.length_cons];omega
    simp only [Function.comp_apply,count,term,valAt,↓reduceIte,r v,e]
  · apply congrArg List.sum;apply List.map_congr_left;intro x _;simp [term,valAt,b,count]

theorem totalFilter (l : List Shape) (u : Nat) (f : Shape → Int) :
    total (l.filter (fun x => u≤ones x)) f=total l (fun x => if u≤ones x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases e : u≤ones x <;> simp [e,ih]

theorem shiftSum (p : Int) (u k n t : Nat) (hn : 2≤n) (l : n≤k) (d : t≤u+1) (i : Int) :
    W p u k (n-t:Int) (i+u)=total (parts n) (fun x => if t≤ones x then term p u i x else 0) := by
  by_cases b : t≤n
  · rw [←Int.natCast_sub b,Wsum p u k _ (by omega),←totalFilter]
    have a := permSum ((addPerm n t b).map (term p u i))
    unfold total
    rw [←a,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have s := ((partsEq _ _).mp hx).2
    simp only [Function.comp_apply,term,valAdd u t x (by intro c g e;rw [e,List.sum_nil] at s;omega)]
  · rw [lowW _ _ _ (n-t:Int) (by omega)]
    symm
    rw [byTerms (parts n) (g:=fun _ => 0) (by
      intro x hx
      obtain ⟨v,e⟩ := (partsEq _ _).mp hx
      have a := Tail.lengthSum v
      have z : ones x≤x.length := List.count_le_length
      rw [ite_eq_right (by omega)]),totalConst,Int.mul_zero]

theorem literalDepth (p : Int) (k n : Nat) (h : 2≤n) (l : n≤k) (i : Int) :
    C p k n i=num (Tail.partEnum n) (fun x => crank x.val%p=i%p) := by
  have t (u : Nat) :
      W p u k ((n:Int)-1*u) (i+u)-W p u k ((n:Int)-1-1*u) (i-0+u)=
      total (parts n) fun x => if ones x=u then term p u i x else 0 := by
    rw [Int.one_mul,Int.sub_zero,show (n:Int)-1-u=n-↑(u+1:Nat) by omega,
      shiftSum p u k n u h (by omega) (by omega),shiftSum p u k n (u+1) h (by omega) (by omega),
      ←totalSub]
    apply byTerms
    intro x _
    split <;> split <;> split <;> omega
  rw [C,atom,B,B,←totalSub]
  simp only [t]
  rw [totalSwap]
  unfold num Tail.partEnum total
  dsimp only
  rw [List.attachWith_map_val (f:=fun x => ind (crank x%p=i%p))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨v,e⟩ := (partsEq _ _).mp hx
  have a := Tail.lengthSum v
  have z : ones x≤x.length := List.count_le_length
  have w := onePoint (l:=List.range (k+1)) List.nodup_range (x:=ones x)
    (List.mem_range.mpr (by omega)) (fun u => if ones x=u then term p u i x else 0)
    (fun u _ ne => ite_eq_right (Ne.symm ne))
  unfold total at w
  rw [w,ite_eq_left rfl]
  unfold term base
  apply congrArg ind
  rw [show (crank x%p=i%p)=(i%p=crank x%p) from propext eq_comm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  unfold valAt crank score
  split <;> congr 2 <;> omega

theorem literalAt (p : Int) (n : Nat) (h : 2≤n) (i : Int) :
    C p n n i=num (Tail.partEnum n) (fun x => crank x.val%p=i%p) :=
  literalDepth p n n h (Nat.le_refl _) i

theorem literal (s : Bool) (n : Nat) (h : 2≤n) (i : Int) :
    C (modN s) n n i=dist (n:=n) s (fun x => crank x.val) i :=
  literalAt (modN s) n h i

#print axioms literalAt
#print axioms literal
end
end OPAC.Crank.Op
