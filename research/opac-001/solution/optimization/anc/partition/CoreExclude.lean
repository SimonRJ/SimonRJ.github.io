import CoreSieve
namespace OPAC.Core.Frozen.Euler
open List Charges

def modify (r : Nat) (f : Shape → Shape) (z : Pair) : Pair :=
  (z.1.set r (f (atRunner z.1 r)),z.2)

theorem inverse {z : Pair} (v : Proper z) {r : Nat} (e : r<10) {f g : Shape → Shape}
    (a : f (g (atRunner z.1 r))=atRunner z.1 r) : modify r f (modify r g z)=z := by
  simp only [modify,get v.1.1 e,a,List.set_set,get_set]

theorem shift {r k : Nat} {m : Mask} {u : Key} {t : Int} {z : Pair} {f : Shape → Shape}
    (e : r<10) (a : m r=false) (v : z∈sieve m r k u t)
    (q : IsPart (f (atRunner z.1 r))) (b : ∀ x∈f (atRunner z.1 r),k<x) :
    modify r f z ∈ sieve m r k u (t+2*((f (atRunner z.1 r)).sum:Int)-2*(atRunner z.1 r).sum) := by
  obtain ⟨⟨p,l,w⟩,y,_⟩ := sieve_mem.mp v
  have g := set_weight z.1 r (by have := p.1.1;omega) (f (atRunner z.1 r))
  unfold mass at l
  refine sieve_mem.mpr ⟨⟨⟨set_valid p.1 q,p.2.1,p.2.2.1,?_⟩,?_,set_allowed w a _⟩,y,?_⟩
  · simp only [mass,modify];omega
  · simp only [mass,modify];omega
  · simp only [modify,get p.1.1 e];exact b

def having (r k : Nat) (z : Pair) := decide (k∈atRunner z.1 r)

theorem addPart {m : Mask} {r : Nat} (e : r<10) (a : m r=false) (k : Nat) (u : Key) (t : Int) :
    ((sieve m r k u (t-2*(k+1))).map (modify r (put (k+1)))).Perm
      ((sieve m r k u t).filter (having r (k+1))) := by
  have d : ((sieve m r k u (t-2*(k+1))).map (modify r (put (k+1)))).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (sieve_nd ..)
    intro x y hx hy ne f
    have g := congrArg (modify r (fun s => List.erase s (k+1))) f
    rw [inverse (sieve_mem.mp hx).1.1 e (erase_put ..),inverse (sieve_mem.mp hy).1.1 e (erase_put ..)] at g
    exact ne g
  apply (List.perm_ext_iff_of_nodup d (List.Pairwise.filter _ (sieve_nd ..))).mpr
  intro z
  rw [List.mem_map,List.mem_filter,having,decide_eq_true_eq]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨⟨v,_,_⟩,_,b⟩ := sieve_mem.mp h
    have p := v.1.2 _ (runner_mem v.1.1 _ e)
    have q := shift (f:=put (k+1)) e a h (put_part (by omega) p)
      (fun y m => ((put_mem ..).mp m).elim (by intro h;omega) (b y))
    rw [put_sum,show t-2*((k:Int)+1)+2*↑((atRunner x.1 r).sum+(k+1))-2*(atRunner x.1 r).sum=t
      by omega] at q
    exact ⟨q,by simp [modify,get v.1.1 e,put_mem]⟩
  · rintro ⟨h,m⟩
    obtain ⟨⟨v,_,_⟩,_,b⟩ := sieve_mem.mp h
    have p := v.1.2 _ (runner_mem v.1.1 _ e)
    let f := fun s : Shape => List.erase s (k+1)
    have q := shift (f:=f) e a h (cap (erase_valid p _)).1
      (fun y g => b y (List.mem_of_mem_erase g))
    have l := put_sum (f (atRunner z.1 r)) (k+1)
    have y : put (k+1) (f (atRunner z.1 r))=atRunner z.1 r := put_erase p m
    rw [y] at l
    rw [show t+2*↑(f (atRunner z.1 r)).sum-2*↑(atRunner z.1 r).sum=t-2*(↑k+1) by omega] at q
    exact ⟨modify r f z,q,inverse v e y⟩

theorem exclude {m : Mask} {r : Nat} (e : r<10) (a : m r=false) (k : Nat) (u : Key) (t : Int) :
    ((sieve m r (k+1) u t).length:Int)=
      (sieve m r k u t).length-((sieve m r k u (t-2*(k+1))).length:Int) := by
  have f := (addPart e a k u t).length_eq
  rw [List.length_map] at f
  have b := (List.filter_append_perm (having r (k+1)) (sieve m r k u t)).length_eq
  have p : ((sieve m r k u t).filter (fun z => !(having r (k+1) z))).Perm
      (sieve m r (k+1) u t) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (sieve_nd ..)) (sieve_nd ..)).mpr
    intro x
    simp only [List.mem_filter,sieve_mem,having,Bool.not_eq_true',decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨v,w,h⟩,g⟩
      exact ⟨v,w,fun y m => by have := h y m;have : y≠k+1 := fun a => g (a ▸ m);omega⟩
    · rintro ⟨v,w,h⟩
      exact ⟨⟨v,w,fun y m => by have := h y m;omega⟩,fun m => Nat.lt_irrefl _ (h _ m)⟩
  rw [List.length_append,←f,p.length_eq] at b
  omega

#print axioms exclude
end OPAC.Core.Frozen.Euler
