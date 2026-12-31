import CoreAllocation
import CrankSeries
namespace OPAC.Core.Charges
open List

def terms (n : Nat) (j : Int) (a : Five) :=
  (series n).filter (fun t => decide (t.1.1=a ∧ (statistics t.1).1=j))

theorem theta_eq (n : Nat) (j : Int) (a : Five) :
    theta n j a=((terms n j a).length:Int) := by
  unfold theta terms
  generalize series n=l
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [Fibre.step,List.filter_cons,ih,hit]
    by_cases h : t.1.1=a ∧ (statistics t.1).1=j <;> simp [h] <;> omega

theorem terms_iff {n : Nat} (h : n%5=4) (j : Int) (a : Five) (t : Term) :
    t∈terms n j a ↔ legal n t ∧ t.1.1=a ∧ bgTheta t.1.1 t.1.2=j := by
  simp [terms,series_mem h,statistics];intro _;exact decide_eq_true_iff

theorem length_mono {X : Type} [DecidableEq X] {l r : List X} (u : l.Nodup) (v : r.Nodup)
    (s : ∀ x∈l,x∈r) : l.length≤r.length := by
  have e : l.Perm (r.filter (·∈l)) := by
    apply (List.perm_ext_iff_of_nodup u (List.Pairwise.filter _ v)).mpr
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨s x h,h⟩,And.right⟩
  rw [e.length_eq]
  exact List.length_filter_le _ _

def shiftTerm (b : Five) (k : Nat) (t : Term) : Term :=
  ((b,t.1.2),Crank.add t.2 k)

/-- Componentwise monotonicity under an even energy shift with the same
BG character. Append the required number of unit parts in the free runner. -/
theorem theta_mono {n : Nat} (h : n%5=4) (j : Int) {a b : Five} (g : b.sum=1)
    (k : Nat) (e : a.Q=b.Q+2*k)
    (f : ∀ s : Five, bgTheta b s=bgTheta a s) : theta n j a≤theta n j b := by
  rw [theta_eq,theta_eq]
  have d (v : Five) : (terms n j v).Nodup :=
    List.Pairwise.filter _ (term_nd (by decide : 0<10) h)
  have u : ((terms n j a).map (shiftTerm b k)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (d a)
    intro x y r s z w
    have px := ((terms_iff h _ _ _).mp r).2.1
    have py := ((terms_iff h _ _ _).mp s).2.1
    apply z
    exact Prod.ext (Prod.ext (px.trans py.symm) (have e := congrArg (fun t : Term => t.1.2) w; e))
      (List.append_cancel_right (have e := congrArg Prod.snd w; e))
  have v : ∀ t∈(terms n j a).map (shiftTerm b k), t∈terms n j b := by
    intro t m
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨_,p,s⟩,w,y⟩ := (terms_iff h _ _ _).mp r
    rw [w,e] at s
    rw [w] at y
    obtain ⟨a0,_,v0⟩ := Crank.Op.addLaws p k
    exact (terms_iff h _ _ _).mpr ⟨⟨g,a0,by simp only [shiftTerm];omega⟩,rfl,(f _).trans y⟩
  have w := length_mono u (d b) v
  rw [List.length_map] at w
  omega

theorem evenBG (x t : Five) (p : x.e%2=0) : bgTheta x t=bgTheta x.T t := by
  have a : sign (x.a+x.e)=sign (x.a+ -x.e) := by unfold sign;split <;> split <;> omega
  have b : sign (-x.a+x.b+x.e)=sign (-x.a+(x.b+x.e)+ -x.e) := by
    unfold sign;split <;> split <;> omega
  have c : sign (-x.b+x.c)=sign (-(x.b+x.e)+(x.c+x.e)) := by
    unfold sign;split <;> split <;> omega
  have d : sign (-x.c+x.d-x.e)=sign (-(x.c+x.e)+x.d- -x.e) := by
    unfold sign;split <;> split <;> omega
  have e : sign (-x.d-x.e)=sign (-x.d- -x.e) := by unfold sign;split <;> split <;> omega
  simp only [bgTheta,beta,linear,Five.T,Five.charge,a,b,c,d,e]

theorem evenPositive {n : Nat} (h : n%5=4) (j : Int) (x : Five)
    (g : x.sum=1) (u : 0≤x.e) (p : x.e%2=0) : 0≤kernel n j x := by
  rw [kernel,Int.sub_nonneg]
  exact theta_mono h j g (x.e/2).toNat (by have := (x.pair g).2.2.1;omega)
    (fun s => evenBG x s p)

def RegularOdd := ∀ n : Nat, n%5=4 → ∀ (j : Int) (x : Five), x.sum=1 →
    0<x.e → x.e%2=1 → ¬Bad x → 0≤kernel n j x

theorem odd_suffices (p : RegularOdd) : Regular := by
  intro n h j x g v a
  by_cases e : x.e%2=0
  · exact evenPositive h j x g (by omega) e
  · exact p n h j x g v (by omega) a

#print axioms evenPositive
end OPAC.Core.Charges
