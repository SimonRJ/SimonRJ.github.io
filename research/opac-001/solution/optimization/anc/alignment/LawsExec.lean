import Dynamics
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre
namespace Setting
variable {n h : Nat} {r : Bool} (s : Setting r n h)
include s
theorem travel (x : Part n) (b : Block) (m : b∈board r n h) (a : Nat) (v : a<b.count)
    (w : Int) (g : includes h b w) (e : position h (board r n h) b w a=address r n x.val) (i : Nat) :
    address r n (Fibre.run (s.act true) x i).val =
      position h (board r n h) b (atWeight h b (w+i)) a := by
  induction i with
  | zero => simp [Fibre.run,unchanged h s.pos b w g,e]
  | succ i ih =>
    rw [Fibre.run,s.actAddr,ih,rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 b m _ (hits _ _ _) a v]
    have t : (atWeight h b (w+i)+deltaStep true)%period h=(w+↑(i+1))%period h := by
      rw [Int.add_emod,congruent,←Int.add_emod];simp [deltaStep,Int.add_assoc]
    rw [reduceWeight h _ _ _ t]

theorem undo (x : Part n) (f : Bool) : s.act (!f) (s.act f x)=x := by
  obtain ⟨b,m,a,v,w,g,e⟩ := s.covered x
  apply s.extAddr
  rw [s.actAddr,s.actAddr,←e,rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 b m w g a v,
      rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 b m _ (hits _ _ _) a v]
  have t : (atWeight h b (w+deltaStep f)+deltaStep (!f))%period h=w%period h := by
    rw [Int.add_emod,congruent,←Int.add_emod,show w+deltaStep f+deltaStep (!f)=w by cases f <;> simp [deltaStep] <;> omega]
  rw [reduceWeight h _ _ _ t,unchanged h s.pos _ _ g]

noncomputable def perm : Bij (Part n) (Part n) :=
  ⟨s.act true,s.act false,fun x => s.undo x true,fun x => s.undo x false⟩

theorem reverse (x : Part n) :
    s.act true ((world r s.big).rev x)=(world r s.big).rev (s.act false x) := by
  obtain ⟨b,m,a,v,w,g,e⟩ := s.covered x
  obtain ⟨p,q⟩ := s.bal.1 b m
  apply s.extAddr
  rw [s.actAddr,flipAddress,flipAddress,s.actAddr,←e,←reflPos,
    rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 _ q _ (reflected _ _ _ g) _ (mateOk _ _ p v).1,
    rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 _ m _ g _ v,
    show -w+deltaStep true= -(w+deltaStep false) by simp [deltaStep];omega,
    flipWeight h s.pos,reflPos]

theorem laws : Variation.Perm.Laws (world r s.big) h s.perm := by
  constructor
  · intro x
    have t := advance r true h _ _ x.property.1 (by rw [x.property.2];exact s.big) (s.actual true x).1
    have aux (z : Part n) : (world r s.big).wt z=statistic r z.val :=
      (pathWt r s.big z).symm.trans (rawWeight _ n z.val z.property.1 s.big)
    rw [aux,aux,show Variation.Perm.modulus h=period h by unfold Variation.Perm.modulus Variation.Perm.period period;omega]
    change (statistic r (s.act true x).val-statistic r x.val)%period h=_
    rw [Int.sub_emod,t,←Int.sub_emod,show statistic r x.val+deltaStep true-statistic r x.val=1 by simp [deltaStep];omega]
  · intro x
    obtain ⟨b,m,a,v,w,g,e⟩ := s.covered x
    apply s.extAddr
    change address r n (Fibre.run (s.act true) x (Variation.Perm.period h)).val=_
    rw [s.travel x b m a v w g e]
    have t : (w+↑(Variation.Perm.period h))%period h=w%period h := by
      rw [show (Variation.Perm.period h:Int)=period h by unfold Variation.Perm.period period;omega,Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
    rw [reduceWeight h _ _ _ t,unchanged h s.pos _ _ g,e]
  · exact s.reverse
theorem exactPeriod (x : Part n) (i : Nat) :
    Fibre.run (s.act true) x i=x ↔ i%(2*h+1)=0 := Variation.Perm.firstPeriod s.laws x i
end Setting
#print axioms Setting.laws
#print axioms Setting.exactPeriod
end OPAC.Engine
