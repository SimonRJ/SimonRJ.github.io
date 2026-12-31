import CoreExclude
namespace OPAC.Core.Frozen.Euler
open List

abbrev Series := Key → Int → Int

/-- Multiply each fixed BG-rank and crank coefficient by the product
of the factors 1-q^(2i) for 1≤i≤k. -/
def finite : Nat → Series → Series
| 0,F => F
| k+1,F => fun u t => finite k F u t-finite k F u (t-2*(k+1))

/-- For a series vanishing at negative degrees, all factors beyond
the current degree act trivially at that degree. -/
def D (F : Series) : Series := fun u t => finite t.toNat F u t

def power : Nat → Series → Series
| 0,F => F
| k+1,F => D (power k F)

def joint (m : Mask) : Series := fun u t => ((catalog m t).map tagOf).count u

def Psi : Series := fun u t =>
  if 0<t then ((parts (5*t-1).toNat).map stamp).count u else 0

theorem member_pos {l : Shape} {b : Nat} (v : Valid b l) (x : Nat) (a : x∈l) : 0<x := by
  induction l generalizing b with
  | nil => simp at a
  | cons y l ih =>
    rcases List.mem_cons.mp a with rfl|m
    · exact v.1
    · exact ih v.2.2 m

theorem start {m : Mask} {r : Nat} (e : r<10) (u : Key) (t : Int) :
    ((sieve m r 0 u t).length:Int)=joint m u t := by
  rw [joint,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have p : (sieve m r 0 u t).Perm ((catalog m t).filter ((fun k => k==u) ∘ tagOf)) := by
    apply (List.perm_ext_iff_of_nodup (sieve_nd ..) (List.Pairwise.filter _ (catalog_nd ..))).mpr
    intro x
    rw [sieve_mem,List.mem_filter,catalog_mem,Function.comp_apply,beq_iff_eq]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · rintro ⟨v,b⟩
      exact ⟨v,b,member_pos (v.1.1.2 _ (runner_mem v.1.1.1 _ e))⟩
  exact congrArg Int.ofNat p.length_eq

theorem partialProduct {m : Mask} {r : Nat} (e : r<10) (a : m r=false)
    (k : Nat) (u : Key) (t : Int) :
    finite k (joint m) u t=((sieve m r k u t).length:Int) := by
  induction k generalizing t with
  | zero => exact (start e u t).symm
  | succ k ih => rw [finite]; dsimp only;rw [ih,ih,exclude e a]

def includeAt (m : Mask) (r : Nat) : Mask := fun i => i==r || m i

theorem stabilised {m : Mask} {r : Nat} (e : r<10) (u : Key) (t : Int)
    (k : Nat) (l : t≤k) :
    ((sieve m r k u t).length:Int)=joint (includeAt m r) u t := by
  rw [joint,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have p : (sieve m r k u t).Perm
      ((catalog (includeAt m r) t).filter ((fun j => j==u) ∘ tagOf)) := by
    apply (List.perm_ext_iff_of_nodup (sieve_nd ..) (List.Pairwise.filter _ (catalog_nd ..))).mpr
    intro z
    rw [sieve_mem,List.mem_filter,catalog_mem,Function.comp_apply,beq_iff_eq]
    constructor
    · rintro ⟨⟨v,b,g⟩,c,d⟩
      refine ⟨⟨v,b,?_⟩,c⟩
      intro i w a
      simp only [includeAt,Bool.or_eq_true,beq_iff_eq] at a
      rcases a with rfl|s
      · have z0 := runnerWeight _ (runner_mem v.1.1 _ e)
        unfold mass at b
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x y
        have := d x y
        obtain ⟨l,r,q⟩ := List.append_of_mem y
        rw [q,List.sum_append,List.sum_cons] at z0
        omega
      · exact g i w s
    · rintro ⟨⟨v,b,g⟩,c⟩
      exact ⟨⟨v,b,fun i w s => g i w (by simp [includeAt,s])⟩,c,by rw [g r e (by simp [includeAt])];simp⟩
  exact congrArg Int.ofNat p.length_eq

theorem factor {m : Mask} {r : Nat} (e : r<10) (a : m r=false) :
    D (joint m)=joint (includeAt m r) := by
  funext u t
  rw [D,partialProduct e a,stabilised e u t _ (by omega)]

#print axioms factor
end OPAC.Core.Frozen.Euler
