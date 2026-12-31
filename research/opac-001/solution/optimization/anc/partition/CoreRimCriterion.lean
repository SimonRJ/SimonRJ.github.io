import CoreRim
namespace OPAC.Core.Rim
open List

theorem dominated {x y : Shape} {n a : Nat} (h : Strip n x y)
    (p : ∀ b∈beads x, b<a) : ∀ b∈beads y,b<a := by
  obtain ⟨_,_,c,l,f,g⟩ := slide h
  intro b u
  rcases List.mem_cons.mp (g.mem_iff.mp u) with rfl|w
  · have := p (b+n) (f.mem_iff.mpr (List.mem_cons_self ..));omega
  · exact p b (f.mem_iff.mpr (List.mem_cons_of_mem _ w))

theorem lower {x : Shape} {b : Nat} (d : Desc (beads x)) (m : b+10∈beads x)
    (u : b∉beads x) : ∃ y, Strip 10 x y ∧ Desc (beads y) := by
  induction x with
  | nil => simp [beads] at m
  | cons a x ih =>
    rw [beads,List.mem_cons] at m
    have q : b∉beads x := fun f => u (List.mem_cons_of_mem _ f)
    rcases m with e|r
    · obtain ⟨y,g,v,_⟩ := lower_head d (b:=b) (by omega) q
      rw [show a+x.length-b=10 by omega] at g
      exact ⟨y,.start g,v⟩
    · rw [beads] at d
      obtain ⟨k,w⟩ := List.pairwise_cons.mp d
      obtain ⟨y,g,v⟩ := ih w r q
      refine ⟨a::y,.skip g,?_⟩
      rw [beads,←(slide g).2.1]
      exact List.pairwise_cons.mpr ⟨dominated g k,v⟩

theorem beads_inj {x y : Shape} (h : beads x=beads y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp [beads] at *
  | cons a x ih =>
    cases y with
    | nil => simp [beads] at h
    | cons b y =>
      simp only [beads,List.cons.injEq] at h
      have e := ih h.2
      subst y
      rw [show a=b by omega]

theorem strip_exists {x : Shape} (v : IsPart x) (w : ¬Closed (beads x)) :
    ∃ y, IsPart y ∧ Removal 10 x y := by
  have a : pad x.length x=x := by simp [pad,zeros]
  have d := βdesc v (Nat.le_refl _)
  change Desc (beads (pad x.length x)) at d
  rw [a] at d
  unfold Closed at w
  simp only [Classical.not_forall] at w
  obtain ⟨b,m,k,h⟩ := w
  obtain ⟨r,f,g⟩ := lower d (b:=b-10) (by rw [Nat.sub_add_cancel k];exact m) h
  obtain ⟨u,l,p⟩ := decodeAll g
  rw [lenBeads,←(slide f).2.1] at l p
  have q : pad x.length (decode (beads r))=r := beads_inj p
  exact ⟨_,u,x.length,Nat.le_refl _,l,by rw [a,q];exact f⟩

theorem core_criterion {x : Shape} (v : IsPart x) :
    isCore x=true ↔ ¬∃ y, IsPart y ∧ Removal 10 x y := by
  have a : isCore x=true ↔ Closed (beads x) := by
    have t := coreSpec x.sum x
    rw [cores,List.mem_filter] at t
    simpa only [Port.partsEq,v,and_self,true_and,Closed] using t
  rw [a]
  constructor
  · rintro h ⟨y,w,r,u,k,g⟩
    obtain ⟨_,_,b,l,p,q⟩ := slide g
    have f := (closed_iff r x).mpr h (b+10) (p.mem_iff.mpr (List.mem_cons_self ..)) (by omega)
    rw [Nat.add_sub_cancel] at f
    have s : b∈l := (List.mem_cons.mp (p.mem_iff.mp f)).resolve_left (by omega)
    exact (List.nodup_cons.mp (q.nodup (descUnique (βdesc w k)))).1 s
  · exact fun h => Classical.byContradiction (fun t => h (strip_exists v t))

theorem strip_invariant {x y : Shape} (h : Removal 10 x y) :
    x.sum=y.sum+10 ∧ bg x=bg y ∧ (∀ i, content i x=content i y+2) ∧ crank x=crank y := by
  obtain ⟨r,u,k,g⟩ := h
  obtain ⟨_,_,b,l,p,q⟩ := slide g
  have t (f : Nat → Int) : total f (βset r x)-total f (βset r y)=f (b+10)-f b := by
    change total f (beads (pad r x))-total f (beads (pad r y))=_
    rw [total_perm f p,total_perm f q,total_cons,total_cons];omega
  have e (i : Nat) : content i x=content i y+2 := by
    have z := t (shade ((i+r+4)%5))
    rw [shade_β u,shade_β k] at z
    unfold shade at z;omega
  refine ⟨?_,?_,e,?_⟩
  · have z := t raw
    rw [βcharge u,βcharge k] at z
    unfold raw at z;omega
  · have z := t parity
    rw [parity_β u,parity_β k] at z
    unfold parity at z;split at z <;> omega
  · dsimp [crank]
    rw [e 0,e 1,e 2,e 3,e 4]
    omega

#print axioms core_criterion
#print axioms strip_invariant
end OPAC.Core.Rim
