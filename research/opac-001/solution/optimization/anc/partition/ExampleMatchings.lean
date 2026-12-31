import Nine
namespace OPAC.Port.Audit
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def orders : Nat → List Nat → List (List Nat)
| 0, _ => [[]]
| n+1, l => l.flatMap (fun x => (orders n (l.erase x)).map (x::·))

theorem exhaustive (n : Nat) (l : List Nat) (e : l.length=n) (v : List Nat) :
    v ∈ orders n l ↔ v.Perm l := by
  induction n generalizing l v with
  | zero =>
    have := List.eq_nil_of_length_eq_zero e;subst l
    simp only [orders,List.mem_singleton]
    exact ⟨fun h => h ▸ List.Perm.refl [],List.Perm.eq_nil⟩
  | succ n ih =>
    rw [orders,List.mem_flatMap]
    constructor
    · rintro ⟨x,h,t⟩
      obtain ⟨w,m,rfl⟩ := List.mem_map.mp t
      have q := (ih _ (by rw [List.length_erase_of_mem h];omega) w).mp m
      exact (q.cons x).trans (List.perm_cons_erase h).symm
    · intro p
      cases v with
      | nil => have := p.length_eq;simp [e] at this
      | cons x w =>
        have h : x ∈ l := p.subset (List.mem_cons_self)
        have q := (p.trans (List.perm_cons_erase h)).cons_inv
        exact ⟨x,h,List.mem_map.mpr ⟨w,(ih _ (by rw [List.length_erase_of_mem h];omega) w).mpr q,rfl⟩⟩

def matrix : List (List Nat) :=
  [[2,2,1,0,0,0],[1,2,0,0,1,1],[0,0,2,3,0,0],
   [0,0,0,0,4,1],[1,1,2,1,0,0],[1,0,0,1,0,3]]
def permitted (l : List Nat) := (matrix.zip l).all (fun p => (p.1[p.2]?.getD 0)>0)
def allOrders := orders 6 (List.range 6)
theorem entries : allOrders.length=720 ∧ 
    (allOrders.filter permitted).length=16 ∧
    matrix.map List.sum=[5,5,5,5,5,5] ∧
    (List.range 6).map (fun i => (matrix.map (fun l => l[i]?.getD 0)).sum)=[5,5,5,5,5,5] := by
  decide +kernel
theorem allPerms (l : List Nat) : l ∈ allOrders.filter permitted ↔
    l.Perm (List.range 6) ∧ permitted l=true := by
  rw [List.mem_filter,allOrders,exhaustive 6 _ List.length_range]
#print axioms entries
theorem uniqueOrders (n : Nat) (l : List Nat) (d : l.Nodup) : (orders n l).Nodup := by
  induction n generalizing l with
  | zero => simp [orders]
  | succ n ih =>
    let F := fun x => (orders n (l.erase x)).map (x::·)
    have hd (x : Nat) : (F x).Nodup := by
      unfold List.Nodup
      unfold F
      rw [List.pairwise_map]
      exact (ih _ (d.erase x)).imp fun a e => a (List.cons.inj e).2
    have ok (u : List Nat) (p : u.Nodup) : (u.flatMap F).Nodup := by
      induction u with
      | nil => simp
      | cons x xs tail =>
        obtain ⟨a,b⟩ := List.nodup_cons.mp p
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨hd x,tail b,?_⟩
        rintro _ h _ v rfl
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
        obtain ⟨y,w,j⟩ := List.mem_flatMap.mp v
        obtain ⟨_,_,e⟩ := List.mem_map.mp j
        exact a ((List.cons.inj e).1 ▸ w)
    exact ok l d
theorem distinctOrders : allOrders.Nodup := uniqueOrders 6 _ List.nodup_range
#print axioms distinctOrders
#print axioms allPerms
end OPAC.Port.Audit
