import CoreOddPair
namespace OPAC.Core.Charges
namespace Odd

def step (m : Bool) (z : Five) (s : Shape) : Five × Shape :=
  let t := route (D z) (W m z) s
  (rebuild m z t.1 t.2.1,t.2.2)

theorem coords (m : Bool) (z : Five) {s : Shape} (v : IsPart s) :
    let y := (step m z s).1
    let t := route (D z) (W m z) s
    M y=1-M z ∧ D y=t.1 ∧ W m y=t.2.1 ∧ K m y=K m z ∧ rest m y=rest m z :=
  rebuild_spec m z _ _ (route_spec (D z) (W m z) v).2.1 (route_spec (D z) (W m z) v).2.2.1

theorem step_spec {x : Five} (g : x.sum=1) (p : x.e%2=1) (z : Five) {s : Shape}
    (v : IsPart s) (a : s≠[] ∨ (x.e=1 ∧ ¬Bad x)) :
    let y := step (mode x) z s
    IsPart y.2 ∧ bgTheta x y.1=bgTheta x.T z ∧
      y.1.energy+2*y.2.sum=z.energy+2*s.sum+1 := by
  obtain ⟨q,_,_,e,h⟩ := route_spec (D z) (W (mode x) z) v
  obtain ⟨u,d,w,k,r⟩ := coords (mode x) z v
  refine ⟨q,bg (mode x) g p u k r ?_,?_⟩
  · rcases a with n|⟨f,b⟩
    · exact Or.inl (w.trans (h n))
    · exact Or.inr (opposite g f b)
  · rw [energy (mode x),energy (mode x) z,u,d,w,k,r]
    have t : residualW (1-M z)=residualW (M z) := by unfold residualW;grind
    rw [t]
    simp only [step] at *
    omega

theorem step_inj {m : Bool} {y z : Five} {s t : Shape} (v : IsPart s) (u : IsPart t)
    (e : step m y s=step m z t) : y=z ∧ s=t := by
  obtain ⟨q,d,w,k,r⟩ := coords m y v
  obtain ⟨b,j,l,h,f⟩ := coords m z u
  rw [e,b] at q
  rw [e,j] at d
  rw [e,l] at w
  rw [e,h] at k
  rw [e,f] at r
  obtain ⟨a,c,p⟩ := route_inj (a:=D y) (w:=W m y) (b:=D z) (z:=W m z) v u
    (Prod.ext d.symm (Prod.ext w.symm (have l := congrArg Prod.snd e; l)))
  exact ⟨unique (by omega) a c k.symm r.symm,p⟩

def move (x : Five) (t : Nat) (a : Term) : Term :=
  let y := step (mode x) a.1.2 (Crank.add a.2 t)
  ((x,y.1),y.2)

theorem bound {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (v : 0<x.e) (p : x.e%2=1) (c : Nat) (a : x.e=1 → c=0 → ¬Bad x) :
    theta n j x.T ≤ theta (n+10*c) j x := by
  let t := (x.e/2).toNat+c
  have q : 2*(t:Int)+1=x.e+2*c := by unfold t;omega
  have d : ((terms n j x.T).map (move x t)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (terms_nd h j x.T)
    intro y z my mz ne e
    obtain ⟨⟨_,u,_⟩,f,_⟩ := (terms_iff h _ _ _).mp my
    obtain ⟨⟨_,w,_⟩,k,_⟩ := (terms_iff h _ _ _).mp mz
    have b := congrArg (fun r : Term => (r.1.2,r.2)) e
    obtain ⟨i,l⟩ := step_inj (m:=mode x) (y:=y.1.2) (z:=z.1.2)
      (Crank.Op.addLaws u t).1 (Crank.Op.addLaws w t).1 b
    exact ne (Prod.ext (Prod.ext (f.trans k.symm) i) (List.append_cancel_right l))
  have y : (n+10*c)%5=4 := by omega
  have r : ∀ s∈(terms n j x.T).map (move x t),s∈terms (n+10*c) j x := by
    intro s m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨_,u,z⟩,k,f⟩ := (terms_iff h _ _ _).mp mb
    rw [k,(x.pair g).2.2.1] at z
    rw [k] at f
    obtain ⟨w,_,l⟩ := Crank.Op.addLaws u t
    have b0 : Crank.add b.2 t≠[] ∨ (x.e=1 ∧ ¬Bad x) := by
      by_cases e : Crank.add b.2 t=[]
      · rw [e,List.sum_nil] at l
        exact Or.inr ⟨by omega,a (by omega) (by omega)⟩
      · exact Or.inl e
    obtain ⟨i,o,e⟩ := step_spec g p b.1.2 w b0
    exact (terms_iff y _ _ _).mpr ⟨⟨g,i,by simp only [move];omega⟩,rfl,o.trans f⟩
  have s := length_mono d (terms_nd y j x) r
  rw [List.length_map] at s
  rw [theta_eq,theta_eq]
  omega
end Odd

theorem regularOdd : RegularOdd := by
  intro n h j x g v p a
  rw [kernel,Int.sub_nonneg]
  simpa using Odd.bound h j x g v p 0 (fun _ _ => a)

theorem relaxed {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (u : x.e=1) :
    theta n j x.T ≤ theta (n+10) j x :=
  Odd.bound h j x g (by omega) (by omega) 1 (by omega)

theorem regular : Regular := odd_suffices regularOdd

#print axioms regular
#print axioms relaxed
end OPAC.Core.Charges
