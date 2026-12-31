import GridState
import GridUniform
namespace OPAC.Grid
namespace Pure

/- The comparison with lists is confined to proofs in this module. No list of
   partitions or matching of fibers is part of the algorithm in GridState. -/

private theorem zeroDead (p f : Nat) : mass p f dead=0 := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [mass,show advance p dead false=dead by rfl,show advance p dead true=dead by rfl,ih]

private theorem zeroRows (p f b r : Nat) (z : Bool) :
    mass p f ⟨0,b,r,z⟩=if r=0 then 1 else 0 := by
  induction f with
  | zero => simp [mass,accept]
  | succ f ih =>
    rw [mass,show advance p ⟨0,b,r,z⟩ false=⟨0,b,r,z⟩ by rfl,
      show advance p ⟨0,b,r,z⟩ true=dead by simp [advance];omega,zeroDead,ih,Nat.add_zero]

private def test (p r : Nat) (z : Bool) (x : Shape) :=
  decide (((if z then ((x.headD 0 : Nat):Int) else 0) - x.length)%p=(r:Int))

private theorem consume {p r : Nat} (h : p=5 ∨ p=7) (a : r<p) (b : Nat) (z : Bool) :
    (test p r z ∘ ((b+1)::·)) =
      test p ((((r:Int)+1-(if z then ((b+1:Nat):Int) else 0))%p).toNat) false := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,test,List.headD_cons,List.length_cons,decide_eq_true_eq,
    Bool.false_eq_true,ite_false,Int.natCast_add,Int.natCast_one]
  rcases h with rfl|rfl <;> cases z <;> simp <;> omega

private theorem count {p : Nat} (h : p=5 ∨ p=7) (f n b r : Nat) (z : Bool)
    (a : n+b<f) (u : r<p) :
    mass p f ⟨n,b,r,z⟩=((enumP f n b).filter (test p r z)).length := by
  induction f generalizing n b r z with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero =>
      rw [zeroRows,enumP]
      cases z <;> simp [test,List.filter] <;> split <;> split <;> simp_all <;> omega
    | succ n =>
      cases b with
      | zero =>
        rw [enumP,mass,show advance p ⟨n+1,0,r,z⟩ false=dead by rfl,
          show advance p ⟨n+1,0,r,z⟩ true=dead by rfl,zeroDead];rfl
      | succ b =>
        rw [mass,enumP,List.filter_append,List.length_append,
          show advance p ⟨n+1,b+1,r,z⟩ false=⟨n+1,b,r,z⟩ by simp [advance],
          ih (n+1) b r z (by omega) u]
        by_cases w : b≤n
        · let t := (((r:Int)+1-(if z then ((b+1:Nat):Int) else 0))%p).toNat
          have T : t<p := by unfold t;rcases h with rfl|rfl <;> omega
          have e : advance p ⟨n+1,b+1,r,z⟩ true=⟨n-b,b+1,t,false⟩ := by simp [advance,t,w]
          rw [ite_eq_left w,e,List.filter_map,List.length_map,consume h u,
            ih (n-b) (b+1) t false (by omega) T,Nat.add_comm]
        · rw [ite_eq_right w,show advance p ⟨n+1,b+1,r,z⟩ true=dead by simp [advance,w],zeroDead]
          simp

private theorem presentation (n : Nat) (x : Shape) :
    x ∈ parts n ↔ IsPart x ∧ x.sum=n := by
  have e : width x≤x.sum := by
    cases x with
    | nil => exact Nat.le_refl _
    | cons a l => exact Nat.le_add_right a l.sum
  unfold parts
  rw [spec _ _ _ _ (by omega)]
  exact ⟨fun g=>⟨(OPAC.cap g.1).1,g.2⟩,fun g=>⟨mono g.1 (by omega),g.2⟩⟩

theorem equalZero {p n : Nat} (h : (p=5 ∧ n%5=4) ∨ (p=7 ∧ n%7=5)) (r : Int) :
    mass p (2*n+1) (root p n r)=((parts n).filter (fun x=>decide (rank x%p=0))).length := by
  have hp : p=5 ∨ p=7 := by omega
  have b : (r%p).toNat<p := by rcases hp with rfl|rfl <;> omega
  rw [root,count hp _ _ _ _ _ (by omega) b]
  exact Dissect.uniformHere p n h (parts n) (unique _ _ _ (by omega)) (presentation n) ⟨_,b⟩
end Pure

theorem pureBalance {p n : Nat} (h : (p=5 ∧ n%5=4) ∨ (p=7 ∧ n%7=5)) (r t : Int) :
    mass p (2*n+1) (root p n r)=mass p (2*n+1) (root p n t) :=
  (Pure.equalZero h r).trans (Pure.equalZero h t).symm

#print axioms pureBalance
end OPAC.Grid
