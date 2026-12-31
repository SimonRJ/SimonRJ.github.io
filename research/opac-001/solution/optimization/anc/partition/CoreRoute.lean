import CoreBorrow
namespace OPAC.Core.Charges
open List

def sink (d : Nat) (w : Int) (s : Shape) : Int × Shape :=
  if d=1 then borrow w s else (w,Crank.add s d)

theorem sink_spec {d : Nat} (w : Int) {s : Shape} (v : IsPart s) (n : d∉s) :
    let y := sink d w s
    IsPart y.2 ∧ d∉y.2 ∧ y.1%2=w%2 ∧
    residualW y.1+2*y.2.sum=residualW w+2*s.sum+2*d ∧
    (s≠[] → y.1=w) := by
  by_cases e : d=1
  · subst d;rw [sink,ite_eq_left rfl];simpa using borrow_spec w s v n
  · rw [sink,ite_eq_right e]
    obtain ⟨a,_,b⟩ := Crank.Op.addLaws v d
    exact ⟨a,by simp [Crank.add,n,e],rfl,by dsimp only;omega,fun _ => rfl⟩

theorem sink_inj {d : Nat} {w z : Int} {s t : Shape} (v : IsPart s) (n : d∉s)
    (u : IsPart t) (m : d∉t) (e : sink d w s=sink d z t) : w=z ∧ s=t := by
  by_cases a : d=1
  · subst d;rw [sink,sink,ite_eq_left rfl,ite_eq_left rfl] at e
    exact borrow_inj v n u m e
  · rw [sink,sink,ite_eq_right a,ite_eq_right a,Prod.mk.injEq] at e
    exact ⟨e.1,List.append_cancel_right e.2⟩

def route (a w : Int) (s : Shape) : Int × Int × Shape :=
  if a=0 then (-1,w,s)
  else if 0<a then (a-1,w,put a.toNat s)
  else if (-a).toNat∈s then (a-1,w,s.erase (-a).toNat)
  else (-a-1,sink (-a).toNat w s)

theorem route_spec (a w : Int) {s : Shape} (v : IsPart s) :
    let y := route a w s
    IsPart y.2.2 ∧ y.1%2=(a+1)%2 ∧ y.2.1%2=w%2 ∧
    y.1*y.1+residualW y.2.1+2*y.2.2.sum=a*a+residualW w+2*s.sum+1 ∧
    (s≠[] → y.2.1=w) := by
  rw [route]
  split
  · rename_i h;subst a;exact ⟨v,rfl,rfl,by dsimp only;omega,fun _ => rfl⟩
  split
  · refine ⟨put_part (by omega) v,by dsimp only;omega,rfl,?_,fun _ => rfl⟩
    simp only [put_sum]
    grind
  split
  · rename_i g
    refine ⟨(cap (erase_valid v _)).1,by dsimp only;omega,rfl,?_,fun _ => rfl⟩
    have m := put_sum (s.erase (-a).toNat) (-a).toNat
    rw [put_erase v g] at m
    have t : 2*((s.erase (-a).toNat).sum:Int)=2*(s.sum:Int)+2*a := by omega
    dsimp only
    rw [t];grind
  · rename_i g
    obtain ⟨q,_,e,t,r⟩ := sink_spec w v g
    refine ⟨q,by dsimp only;omega,e,?_,r⟩
    dsimp only
    have u : (-a-1)*(-a-1)=a*a+2*a+1 := by grind
    omega

theorem sink_not {d : Nat} {s : Shape} (w : Int) (v : IsPart s) (n : d∉s) :
    d∉(sink d w s).2 := (sink_spec w v n).2.1
theorem erase_inj {d : Nat} {s t : Shape} (v : IsPart s) (u : IsPart t) (n : d∈s) (m : d∈t)
    (e : s.erase d=t.erase d) : s=t :=
  (put_erase v n).symm.trans ((congrArg (put d) e).trans (put_erase u m))
theorem put_inj {d : Nat} {s t : Shape} (e : put d s=put d t) : s=t := by
  have w := congrArg (fun x => x.erase d) e
  simpa only [erase_put] using w

theorem route_inj {a b w z : Int} {s t : Shape} (v : IsPart s) (u : IsPart t)
    (e : route a w s=route b z t) : a=b ∧ w=z ∧ s=t := by
  rw [route,route] at e
  split at e <;> try split at e
  all_goals try split at e
  all_goals try split at e
  all_goals try split at e
  all_goals try split at e
  all_goals simp only [Prod.ext_iff] at e
  all_goals try omega
  all_goals try exact ⟨by omega,e.2⟩
  all_goals try
    have f : a=b := by omega
    subst b
    first
    | exact ⟨rfl,e.2.1,e.2.2⟩
    | exact ⟨rfl,e.2.1,put_inj e.2.2⟩
    | exact ⟨rfl,e.2.1,erase_inj v u (by assumption) (by assumption) e.2.2⟩
    | exact ⟨rfl,sink_inj v (by assumption) u (by assumption) (Prod.ext e.2.1 e.2.2)⟩
  all_goals try
    have f : a= -b := by omega
    have p : a.toNat∈put a.toNat s := (put_mem ..).mpr (.inl rfl)
    rw [e.2.2,f] at p
    exact False.elim (sink_not z u (by assumption) p)
  all_goals try
    have f : b= -a := by omega
    have p : b.toNat∈put b.toNat t := (put_mem ..).mpr (.inl rfl)
    rw [←e.2.2,f] at p
    exact False.elim (sink_not w v (by assumption) p)

#print axioms route_spec
#print axioms route_inj
end OPAC.Core.Charges
