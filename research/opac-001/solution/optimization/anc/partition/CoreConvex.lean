import CoreEDifference
namespace OPAC.Core.Charges
open List

theorem Fmem {n : Nat} (h : n%5=4) (j : Int) (a : Five) (t : Term) :
    t∈Flist n j a ↔ ((legal n t ∧ t.1.1=a ∧ bgTheta t.1.1 t.1.2=j) ∧ 1∉t.2) ∧ 5∉t.2 := by
  simp only [Flist,omitPart,List.mem_filter,Emem h,decide_eq_true_eq]

theorem Fmono {n : Nat} (h : n%5=4) (j : Int) (a : Five) :
    (Flist n j a).length≤(Flist (n+50) j a).length := by
  let f := fun t => injectPart 3 (injectPart 2 t)
  have e (x y : Term) (w : f x=f y) : x=y :=
    injectPart_inj 2 _ _ (injectPart_inj 3 _ _ w)
  have d {k : Nat} (b : k%5=4) : (Flist k j a).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (terms_nd b j a))
  have z : (n+50)%5=4 := by omega
  have r : ∀ t∈(Flist n j a).map f,t∈Flist (n+50) j a := by
    intro t m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨⟨⟨g,v,w⟩,i,k⟩,b⟩,q⟩ := (Fmem h _ _ _).mp u
    refine (Fmem z _ _ _).mpr ⟨⟨⟨⟨g,put_part (by decide) (put_part (by decide) v),?_⟩,i,k⟩,?_⟩,?_⟩
    · simp only [f,injectPart,put_sum];omega
    · simp [f,injectPart,put_mem,b]
    · simp [f,injectPart,put_mem,q]
  simpa using length_mono (Fibre.ndmap (d h) e) (d z) r

theorem localDifference {n : Nat} (h : n%5=4) (j : Int) (a : Five) (g : a.sum=1) (u : a.e=2) :
    kernel (n+50) j a-kernel n j a=((Flist (n+50) j a).length:Int) := by
  rw [Eeq (by omega : (n+50)%5=4) j a g u,Eeq h j a g u,Fcount h]

theorem difference_mono {n : Nat} (h : n%5=4) (j : Int) (a : Five) (g : a.sum=1) (u : a.e=2)
    (k : Nat) :
    kernel (n+50) j a-kernel n j a ≤
      kernel (n+50*k+50) j a-kernel (n+50*k) j a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    apply Int.le_trans ih
    rw [localDifference (by omega : (n+50*k)%5=4) j a g u,
      localDifference (by omega : (n+50*k+50)%5=4) j a g u]
    exact Int.ofNat_le.mpr (Fmono (by omega) _ _)

theorem Efirst {n : Nat} (h : n%5=4) (j : Int) (a : Five) (g : a.sum=1) (u : a.e=2)
    (k : Nat) : kernel n j a≤kernel (n+50*k) j a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have := localDifference (by omega : (n+50*k)%5=4) j a g u
    omega

theorem Esecond {n : Nat} (h : n%5=4) (j : Int) (a : Five) (g : a.sum=1) (u : a.e=2)
    (k t : Nat) : kernel (n+50*k) j a-kernel n j a ≤
      kernel (n+50*t+50*k) j a-kernel (n+50*t) j a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    have e := difference_mono (by omega : (n+50*k)%5=4) j a g u t
    rw [show n+50*k+50*t=n+50*t+50*k by omega] at e
    omega

#print axioms Efirst
#print axioms Esecond
end OPAC.Core.Charges
