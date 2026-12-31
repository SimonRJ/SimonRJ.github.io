import Certify
import Advance
import Inventory
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm PartitionDP

theorem unboundedKey (r : Bool) (n w : Nat) (u : n<w) : fibre r n w .free=[] := by
  unfold PartitionDP.fibre
  apply List.flatMap_eq_nil_iff.mpr
  rintro ⟨i,j⟩ _
  have q : root r n w .free (i,j)=none := by cases r <;> simp [root] <;> omega
  rw [q]

theorem positiveKey (r : Bool) (n w : Nat) (u : 0<w) :
    mass (preload r n).1 w=((fibre r n w .free).length:Int) := by
  rw [(histogram r n).1]
  cases w with
  | zero => omega
  | succ j =>
    unfold mass;rw [ite_eq_right (by omega),Int.natAbs_natCast]
    by_cases b : j<n
    · simp [get,keys,List.getElem?_range b]
    · rw [unboundedKey r n (j+1) (by omega)]
      simp [get,keys,List.getElem?_eq_none (show (List.range n).length≤j by simp;omega)]

theorem inventory {r : Bool} {n h : Nat} (c : Certified (preload r n).1 n h) :
    Inventory r n h (deck (preload r n).1 n h).1 := by
  refine ⟨c.ok,c.symm,?_,?_,?_⟩
  · rw [c.fixed,(histogram r n).1];rfl
  · have z := c.amounts 0
    rw [show mass (preload r n).1 (↑(0:Nat))=
      (((fibre r n 0 .fixed).length+2*(fibre r n 0 .first).length:Nat):Int) by
        rw [(histogram r n).1];rfl] at z
    exact Int.ofNat_inj.mp z
  · intro w u;exact Int.ofNat_inj.mp ((c.amounts w).trans (positiveKey r n w u))

theorem finiteMass {a : List Nat} {n : Nat} (l : a.length=n+2) : limit (mass a) n := by
  intro i u
  simp [mass,show i≠0 by omega,get,List.getElem?_eq_none (show a.length≤i.natAbs+1 by omega)]

theorem checked {a : List Nat} {n h : Nat} {B : Int → Int} (hp : 0<h) (l : a.length=n+2)
    (f : limit B n) (e : mass a=expand h 1 B) (v : Test B (get a 0)) :
    Certified a n h := by
  have sy : ∀ j, mass a (-j)=mass a j := by intro j;simp [mass]
  have pos : ∀ j, 0≤mass a j := by intro j;unfold mass;split <;> omega
  have cp : (get a 0:Int)≤mass a 0 := by simp [mass];omega
  have par : (mass a 0).toNat%2=get a 0%2 := by simp [mass];omega
  have u := centersFixed (finiteMass l) sy (get a 0) cp par
  exact certify _ hp f e (centersHist (finiteMass l) sy _ pos) u (by rw [u];exact v)

theorem runtime (r forward : Bool) (h : Nat) (hp : 0<h) (x : Shape) (v : IsPart x)
    (big : 2≤x.sum) (B : Int → Int) (f : limit B x.sum)
    (e : mass (preload r x.sum).1=expand h 1 B)
    (t : Test B (get (preload r x.sum).1 0)) :
    ∃ y : Shape, (execute r forward h x).1=some y ∧ IsPart y ∧ y.sum=x.sum ∧
      (execute r forward h x).2≤OPAC.Engine.total x.sum ∧
      statistic r y%period h=(statistic r x+deltaStep forward)%period h := by
  have l : (preload r x.sum).1.length=x.sum+2 := by rw [(histogram _ _).1];simp [keys]
  obtain ⟨y,g,m,q,c⟩ := realized r forward h hp x v big (inventory (checked hp l f e t))
  exact ⟨y,g,m,q,c,advance r forward h x y v big g⟩
#print axioms runtime
end OPAC.Engine
