import CoreXiong
namespace OPAC.Core.Frozen.Euler
open List Charges

def allowed (m : Mask) (q : Runners) := ∀ i, i<10 → m i=true → atRunner q i=[]
theorem clear_iff (m : Mask) {z : Pair} (g : Proper z) : clear m z=z ↔ allowed m z.1 := by
  have e (i : Nat) (h : i<10) : atRunner emptyQ i=[] := by
    rw [atRunner,emptyQ,List.getElem?_replicate,ite_eq_left h];rfl
  constructor
  · intro c i u p
    have a := congrArg (fun y : Pair => atRunner y.1 i) c
    simp only [clear,update,atSplice _ _ _ u,ite_eq_left p,e i u] at a
    exact a.symm
  · intro a
    refine Prod.ext ?_ rfl
    change splice m z.1 emptyQ=z.1
    apply Eq.trans _ (enumerate g.1.1)
    apply List.map_congr_left
    intro i f
    have u := List.mem_range.mp f
    split
    · exact (e i u).trans (a _ u (by assumption)).symm
    · rfl

def catalog (m : Mask) (t : Int) : List Pair :=
  if 0<t then blank m (5*t-1).toNat else []

theorem catalog_mem {m : Mask} {t : Int} {z : Pair} :
    z∈catalog m t ↔ Proper z ∧ (mass z:Int)+1=5*t ∧ allowed m z.1 := by
  rw [catalog];split
  · rw [blank_iff _ (by omega : (5*t-1).toNat%5=4)]
    constructor
    · rintro ⟨⟨v,h⟩,e⟩;exact ⟨v,by omega,(clear_iff m v).mp e⟩
    · rintro ⟨v,h,e⟩;exact ⟨⟨v,by omega⟩,(clear_iff m v).mpr e⟩
  · simp;omega

theorem catalog_nd (m : Mask) (t : Int) : (catalog m t).Nodup := by
  rw [catalog];split
  · exact List.Pairwise.filter _ (objects_unique _)
  · exact List.nodup_nil

def sieve (m : Mask) (r k : Nat) (u : Key) (t : Int) :=
  (catalog m t).filter (fun z => tagOf z==u && (atRunner z.1 r).all (fun x => decide (k<x)))

theorem sieve_mem {m : Mask} {r k : Nat} {u : Key} {t : Int} {z : Pair} :
    z∈sieve m r k u t ↔
      (Proper z ∧ (mass z:Int)+1=5*t ∧ allowed m z.1) ∧
      tagOf z=u ∧ ∀ x∈atRunner z.1 r,k<x := by
  simp only [sieve,List.mem_filter,catalog_mem,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq]

theorem sieve_nd (m : Mask) (r k : Nat) (u : Key) (t : Int) :
    (sieve m r k u t).Nodup := List.Pairwise.filter _ (catalog_nd ..)

theorem get {q : Runners} {i : Nat} (g : q.length=10) (p : i<10) (s : Shape) :
    atRunner (q.set i s) i=s := by
  rw [atRunner,List.getElem?_set_self (by omega)];rfl

theorem get_ne (q : Runners) {i j : Nat} (p : i≠j) (s : Shape) :
    atRunner (q.set i s) j=atRunner q j := by rw [atRunner,List.getElem?_set_ne p];rfl

theorem get_set (q : Runners) (i : Nat) : q.set i (atRunner q i)=q := by
  induction q generalizing i with
  | nil => rfl
  | cons x q ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (x::·) (ih i)

theorem set_weight (q : Runners) (i : Nat) (h : i<q.length) (s : Shape) :
    weight (q.set i s)+(atRunner q i).sum=weight q+s.sum := by
  induction q generalizing i with
  | nil => simp at h
  | cons x q ih =>
    cases i with
    | zero => simp [weight,atRunner];omega
    | succ i =>
      have a := ih i (by simpa using h)
      simp [weight,atRunner] at a ⊢;omega

theorem set_valid {q : Runners} {i : Nat} (v : ValidQ q) {s : Shape} (u : IsPart s) :
    ValidQ (q.set i s) := by
  refine ⟨by simp [v.1],?_⟩
  have f : Good q := v.2
  clear v
  induction q generalizing i with
  | nil => simp;exact f
  | cons x q ih =>
    have a (i : Nat) := ih (i:=i) (fun y m => f y (List.mem_cons_of_mem _ m))
    intro y l
    cases i with
    | zero =>
      rcases List.mem_cons.mp l with rfl|m
      · exact u
      · exact f _ (List.mem_cons_of_mem _ m)
    | succ i =>
      rcases List.mem_cons.mp l with rfl|m
      · exact f _ (by simp)
      · exact a i _ m

theorem set_allowed {m : Mask} {q : Runners} {i : Nat} (v : allowed m q) (p : m i=false)
    (s : Shape) : allowed m (q.set i s) := by
  intro j a b
  have f : i≠j := by intro e;subst j;simp [p] at b
  rw [get_ne _ f];exact v j a b

#print axioms sieve_mem
end OPAC.Core.Frozen.Euler
