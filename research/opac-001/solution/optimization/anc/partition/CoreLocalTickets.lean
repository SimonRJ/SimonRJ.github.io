import CoreLocalStep
namespace OPAC.Core.Charges.Comp.LP
open Classical
noncomputable section
set_option maxHeartbeats 2500000

def tag (r : Nat) (l : List Obj) := l.map (fun x => (r,x))
theorem member {i r : Nat} {x : Obj} {l : List Obj} :
    (i,x)∈tag r l ↔ r=i ∧ x∈l := by simp [tag];grind

theorem tagnd (i : Nat) {l : List Obj} (d : l.Nodup) : (tag i l).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun _ _ n h => n (congrArg (fun x : Ticket => x.2) h)) d

def L (p e : Bool) (j t : Int) :=
  if e then tag 1 (pool false true j (t-6)) ++ tag 2 (pool false true j (t-6))
  else tag 1 (pool p false j (t+3))
def R (p e : Bool) (j t : Int) := tag 0 (pool p true j t) ++ L p e j t

theorem lm {p e : Bool} {j t : Int} {i : Nat} {z : Obj} : (i,z)∈L p e j t ↔
    if e then (i=1 ∨ i=2) ∧ ValidObj false true j (t-6) z
    else i=1 ∧ ValidObj p false j (t+3) z := by
  cases e <;> simp only [L,Bool.false_eq_true,ite_false,ite_true,List.mem_append,member,pool_mem] <;> grind

theorem rnd (p e : Bool) (j t : Int) : (R p e j t).Nodup := by
  refine List.nodup_append.mpr ⟨tagnd _ (pool_nd ..),?_,?_⟩
  · cases e
    · exact tagnd _ (pool_nd ..)
    · refine List.nodup_append.mpr ⟨tagnd _ (pool_nd ..),tagnd _ (pool_nd ..),?_⟩
      rintro ⟨i,x⟩ h y u rfl
      rw [member] at h u
      omega
  · rintro ⟨i,x⟩ h y u rfl
    rw [member] at h
    rw [lm] at u
    split at u <;> omega

theorem incl {p e : Bool} {j t : Int} {y : Ticket} (u : unused p e j t y) :
    y∈R p e j t := by
  rcases y with ⟨i,x⟩
  rw [R,List.mem_append,member,pool_mem,lm]
  simp only [unused] at u
  split at u
  · exact .inl ⟨by omega,u.1⟩
  right
  split at u
  · rw [ite_eq_left (by assumption)]
    exact ⟨by omega,u.2.1⟩
  · rw [ite_eq_right (by assumption)]
    exact ⟨u.1,u.2.1⟩

def mainMove (f : Repair) (p e : Bool) (z : Obj) : Ticket :=
  if deficit z then f.defect p e z else (0,Odd.step false z.1 z.2)

theorem def_spec (f : Repair) {p e : Bool} (he : e=true → p=false) {j t : Int} {z : Obj}
    (u : ValidObj (!p) true j (t-1) z) (d : deficit z) :
    unused p e j t (f.defect p e z) := by
  have g := f.spec p e he z d
  rwa [u.2.1,u.2.2,Int.sub_add_cancel] at g

def mainList (f : Repair) (p e : Bool) (j t : Int) :=
  (pool (!p) true j (t-1)).map (mainMove f p e)
theorem main_spec (f : Repair) {p e : Bool} (he : e=true → p=false) (j t : Int) :
    (mainList f p e j t).Nodup ∧ ∀ y∈mainList f p e j t,
      y∈R p e j t ∧ (y.1≠0 → unused p e j t y) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (pool_nd ..)
    intro x y hx hy ne w
    rw [pool_mem] at hx hy
    simp only [mainMove] at w
    split at w <;> rename_i dx <;> split at w <;> rename_i dy
    · exact ne (f.inj p e he x y dx dy w)
    · have a := def_spec f he hx dx
      rw [w,unused,ite_eq_left rfl] at a
      exact a.2 y hy.1 dy rfl
    · have a := def_spec f he hy dy
      rw [←w,unused,ite_eq_left rfl] at a
      exact a.2 x hx.1 dx rfl
    · have h := Odd.step_inj hx.1 hy.1 (Prod.mk.inj w).2
      exact ne (Prod.ext h.1 h.2)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [pool_mem] at hx
    rw [mainMove]
    split
    · rename_i d
      have u := def_spec f he hx d
      exact ⟨incl u,fun _ => u⟩
    · rename_i d
      refine ⟨List.mem_append.mpr (.inl (member.mpr ⟨rfl,pool_mem.mpr ?_⟩)),fun v => (v rfl).elim⟩
      exact move_valid hx (fun _ => d)


def withOne (x : Obj) : Obj := (x.1,put 1 x.2)
def repeated (j t : Int) := (pool false true j (t-6-2)).map withOne
def paired (p : Bool) (j t : Int) :=
  (pool (!p) false j (t+3-1)).map (fun x => Odd.step true x.1 x.2)
def side (p e : Bool) (j t : Int) :=
  if e then tag 1 (repeated j t) ++ tag 2 (repeated j t)
  else tag 1 (paired p j t)

theorem side_nd (p e : Bool) (j t : Int) : (side p e j t).Nodup := by
  rw [side]
  split
  · have h : (repeated j t).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (pool_nd ..)
      intro x y _ _ n e
      have v := Prod.mk.inj e
      exact n (Prod.ext v.1 (put_inj v.2))
    refine List.nodup_append.mpr ⟨tagnd _ h,tagnd _ h,?_⟩
    rintro ⟨i,x⟩ a y b rfl
    rw [member] at a b
    omega
  apply tagnd
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (pool_nd ..)
  intro x y a b n e
  have v := Odd.step_inj (pool_mem.mp a).1 (pool_mem.mp b).1 e
  exact n (Prod.ext v.1 v.2)

theorem side_spec (p e : Bool) (j t : Int) (y : Ticket) (h : y∈side p e j t) :
    y∈R p e j t ∧ y.1≠0 ∧ ¬unused p e j t y := by
  rcases y with ⟨i,x⟩
  rw [R,List.mem_append]
  rw [side] at h
  split at h
  · rename_i k
    subst e
    rw [List.mem_append,member,member,←or_and_right] at h
    obtain ⟨a,b⟩ := h
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp b
    have g := pool_mem.mp u
    refine ⟨.inr (lm.mpr ?_),by dsimp;omega,?_⟩
    · rw [ite_eq_left rfl]
      refine ⟨by omega,put_part (by decide) g.1,g.2.1,?_⟩
      have t0 := g.2.2
      simp only [wt,withOne,put_sum] at t0 ⊢;omega
    · rw [unused,ite_eq_right (by dsimp;omega),ite_eq_left rfl]
      exact fun v => v.2.2 ((put_mem z.2 1 1).mpr (.inl rfl))
  · rename_i k
    rw [member] at h
    obtain ⟨rfl,b⟩ := h
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp b
    have g := pool_mem.mp u
    refine ⟨.inr (lm.mpr ?_),by simp,?_⟩
    · rw [ite_eq_right k]
      exact ⟨rfl,move_valid g (by simp)⟩
    · rw [unused,ite_eq_right (by simp),ite_eq_right k]
      intro w
      exact no_step z g.1 _ w.2.2 rfl

theorem capacity (f : Repair) (p e : Bool) (he : e=true → p=false) (j t : Int) :
    ((mainList f p e j t).length:Int) + (side p e j t).length ≤ (R p e j t).length := by
  obtain ⟨m,k⟩ := main_spec f he j t
  have q : (mainList f p e j t ++ side p e j t).Nodup := by
    refine List.nodup_append.mpr ⟨m,side_nd ..,?_⟩
    rintro x a y b rfl
    have v := (side_spec p e j t x b).2
    exact v.2 ((k x a).2 v.1)
  have g := length_mono q (rnd p e j t) (by
    intro y h
    rcases List.mem_append.mp h with a|a
    · exact (k y a).1
    · exact (side_spec p e j t y a).1)
  rw [List.length_append] at g
  omega

theorem localThree (f : Repair) : (∀ j t,0≤B j t+A j (t-3)) ∧
    (∀ j t,0≤C j t+Ap j (t-3)) ∧ (∀ j t,0≤Ap j t+2*E j (t-6)) := by
  refine ⟨?_,?_,?_⟩ <;> intro j t
  · have h := capacity f true false (by simp) j (t-3)
    simp [mainList,side,R,L,paired,tag,pool_len] at h
    unfold A B;omega
  · have h := capacity f false false (by simp) j (t-3)
    simp [mainList,side,R,L,paired,tag,pool_len] at h
    unfold Ap C;omega
  · have h := capacity f false true (by simp) j t
    simp [mainList,side,R,L,repeated,tag,pool_len] at h
    unfold Ap E;omega

#print axioms localThree
end
end OPAC.Core.Charges.Comp.LP
