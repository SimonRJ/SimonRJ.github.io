import CoreInsert
namespace OPAC.Core.Charges
open List

def omitPart (l : List Term) (p : Nat) := l.filter (fun t => decide (p∉t.2))
def containsPart (l : List Term) (p : Nat) := l.filter (fun t => decide (p∈t.2))

theorem subtract {l r : List Term} {p : Nat}
    (e : (r.map (injectPart p)).Perm (containsPart l p)) :
    (l.length:Int)-r.length=(omitPart l p).length := by
  have z := (List.filter_append_perm (fun t : Term => decide (p∈t.2)) l).length_eq
  rw [List.length_append] at z
  have b := e.length_eq
  rw [List.length_map] at b
  simp only [omitPart,containsPart,decide_not] at b ⊢
  omega

theorem terms_nd {n : Nat} (h : n%5=4) (j : Int) (a : Five) : (terms n j a).Nodup :=
  List.Pairwise.filter _ (term_nd (by decide : 0<10) h)

def Elist (n : Nat) (j : Int) (a : Five) := omitPart (terms n j a) 1
def Flist (n : Nat) (j : Int) (a : Five) := omitPart (Elist n j a) 5

theorem Eeq {n : Nat} (h : n%5=4) (j : Int) (a : Five) (g : a.sum=1) (u : a.e=2) :
    kernel n j a=((Elist n j a).length:Int) := by
  let f := fun t : Term => ((a,t.1.2),put 1 t.2)
  have d : ((terms n j a.T).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (terms_nd h j a.T)
    intro x y s v ne e
    have z := congrArg (fun t : Term => t.2.erase 1) e
    have w := congrArg (fun t : Term => t.1.2) e
    simp only [f,erase_put] at z w
    exact ne (Prod.ext (Prod.ext (((terms_iff h _ _ _).mp s).2.1.trans
      ((terms_iff h _ _ _).mp v).2.1.symm) w) z)
  have b := (a.pair g).2.2.1
  have e (t : Five) := evenBG a t (by omega)
  have v : ((terms n j a.T).map f).Perm (containsPart (terms n j a) 1) := by
    apply (List.perm_ext_iff_of_nodup d (List.Pairwise.filter _ (terms_nd h j a))).mpr
    rintro ⟨⟨x,y⟩,s⟩
    rw [List.mem_filter,terms_iff h,List.mem_map]
    constructor
    · rintro ⟨⟨⟨p,q⟩,t⟩,m,z⟩
      simp only [f,Prod.mk.injEq] at z
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := z
      obtain ⟨⟨_,vt,w⟩,k,eq⟩ := (terms_iff h _ _ _).mp m
      dsimp only at k w eq
      subst p
      exact ⟨⟨⟨g,put_part (by decide) vt,by dsimp only;rw [put_sum];omega⟩,rfl,
        (e q).trans eq⟩,decide_eq_true ((put_mem ..).mpr (.inl rfl))⟩
    · rintro ⟨⟨⟨_,p,w⟩,k,z⟩,q⟩
      dsimp only at k w z p q
      subst x
      have v := put_erase p (of_decide_eq_true q)
      have w0 := put_sum (s.erase 1) 1
      rw [v] at w0
      refine ⟨((a.T,y),s.erase 1),(terms_iff h _ _ _).mpr ?_,by simp [f,v]⟩
      exact ⟨⟨(a.pair g).1,(cap (erase_valid p _)).1,by dsimp only;omega⟩,
        rfl,(e y).symm.trans z⟩
  have y := (List.filter_append_perm (fun t : Term => decide (1∈t.2)) (terms n j a)).length_eq
  rw [List.length_append] at y
  have w := v.length_eq
  rw [List.length_map] at w
  rw [kernel,theta_eq,theta_eq]
  simp only [containsPart,Elist,omitPart,decide_not] at w ⊢
  omega

theorem Emem {n : Nat} (h : n%5=4) (j : Int) (a : Five) (t : Term) :
    t∈Elist n j a ↔ (legal n t ∧ t.1.1=a ∧ bgTheta t.1.1 t.1.2=j) ∧ 1∉t.2 := by
  simp only [Elist,omitPart,List.mem_filter,terms_iff h,decide_eq_true_eq]

theorem Fcount {n : Nat} (h : n%5=4) (j : Int) (a : Five) :
    ((Elist (n+50) j a).length:Int)-(Elist n j a).length=(Flist (n+50) j a).length := by
  have z : (n+50)%5=4 := by omega
  apply subtract
  apply (List.perm_ext_iff_of_nodup (Fibre.ndmap (List.Pairwise.filter _ (terms_nd h j a))
    (injectPart_inj 5)) (List.Pairwise.filter _ (List.Pairwise.filter _ (terms_nd z j a)))).mpr
  intro t
  change t∈(Elist n j a).map (injectPart 5) ↔ t∈(Elist (n+50) j a).filter (fun x => decide (5∈x.2))
  rw [List.mem_filter,Emem z,List.mem_map]
  constructor
  · rintro ⟨s,u,rfl⟩
    obtain ⟨⟨⟨g,v,w⟩,e,k⟩,b⟩ := (Emem h _ _ _).mp u
    exact ⟨⟨⟨⟨g,put_part (by decide) v,by simp only [injectPart,put_sum];omega⟩,e,k⟩,
      by simp [injectPart,put_mem,b]⟩,by simp [injectPart,put_mem]⟩
  · rintro ⟨⟨⟨⟨g,v,w⟩,e,k⟩,b⟩,m⟩
    have p := put_erase v (of_decide_eq_true m)
    have y := put_sum (t.2.erase 5) 5
    rw [p] at y
    exact ⟨(t.1,t.2.erase 5),(Emem h _ _ _).mpr ⟨⟨⟨g,(cap (erase_valid v 5)).1,
      by dsimp only;omega⟩,e,k⟩,fun u => b (List.mem_of_mem_erase u)⟩,Prod.ext rfl p⟩

#print axioms Eeq
#print axioms Fcount
end OPAC.Core.Charges
