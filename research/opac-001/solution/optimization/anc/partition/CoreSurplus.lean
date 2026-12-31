import CoreExtra
import CoreLocalSplit
namespace OPAC.Core.Charges.Comp.LP
open Odd

theorem inverseRoute {z : Five} {s : Shape} (h : ¬Odd.missing (D z) (W true z) s) :
    ∃ y : Obj, IsPart y.2 ∧ Odd.step true y.1 y.2=(z,s) := by
  unfold Odd.missing at h
  simp only [Classical.not_forall] at h
  obtain ⟨a,w,t,v,e⟩ := h
  have e := Classical.byContradiction e
  obtain ⟨_,p,q,_,_⟩ := route_spec a w v
  rw [e] at p q
  change D z%2=(a+1)%2 at p
  change W true z%2=w%2 at q
  let y := rebuild true z a w
  obtain ⟨m,d,f,k,r⟩ := rebuild_spec true z a w (by omega) q.symm
  change D y=a at d
  change W true y=w at f
  have g : route (D y) (W true y) t=(D z,W true z,s) := by rw [d,f];exact e
  obtain ⟨i,b,c,l,u⟩ := Odd.coords true y v
  rw [g] at b c
  refine ⟨(y,t),v,Prod.ext ?_ ?_⟩
  · change M y=1-M z at m
    exact Odd.unique (by dsimp only;omega) b c (l.trans k) (u.trans r)
  · have a := congrArg (fun z => z.2.2) g;exact a

def changeSum (z : Five) (w : Int) : Five :=
  ⟨(w+K true z)/2,z.b,(w-K true z)/2,z.d,z.e⟩

theorem change_coords (z : Five) (w : Int) (p : w%2=W true z%2) :
    let y := changeSum z w
    M y=M z ∧ D y=D z ∧ W true y=w ∧ K true y=K true z ∧ rest true y=rest true z := by
  simp [changeSum,M,D,W,K,pick,rest] at *
  omega

def spare (y : Obj) := Odd.missing (D y.1) (W true y.1) y.2
def advance (y : Obj) : Obj :=
  let a := extra (D y.1) (W true y.1) y.2
  (changeSum y.1 a.1,a.2)

theorem advance_spec {p : Bool} {j t : Int} {y : Obj} (v : ValidObj p false j t y)
    (h : spare y) : ValidObj p false j (t+10) (advance y) ∧ spare (advance y) := by
  obtain ⟨s,b,e⟩ := v
  obtain ⟨g,l,a,k⟩ := extra_spec s h
  obtain ⟨u,d,w,q,r⟩ := change_coords y.1 _ a
  refine ⟨⟨g,?_,?_⟩,?_⟩
  · unfold bg at *
    simp only [pol,Bool.false_eq_true,↓reduceIte,advance,changeSum,K,pick] at b ⊢
    simp only [K,pick,↓reduceIte,changeSum] at q
    omega
  · unfold wt at e ⊢
    simp only [advance]
    rw [Odd.energy true,u,d,w,q,r]
    rw [Odd.energy true] at e
    omega
  · simp only [spare,advance,d,w];exact l

theorem advance_inj {x y : Obj} (v : IsPart x.2) (u : IsPart y.2) (h : spare x)
    (g : spare y) (e : advance x=advance y) : x=y := by
  obtain ⟨a,d,b,k,r⟩ := change_coords x.1 _ (extra_spec v h).2.2.1
  obtain ⟨f,i,j,l,s⟩ := change_coords y.1 _ (extra_spec u g).2.2.1
  have t := congrArg Prod.fst e
  simp only [advance] at t
  rw [t,f] at a
  rw [t,i] at d
  rw [t,j] at b
  rw [t,l] at k
  rw [t,s] at r
  have m := congrArg Prod.snd e
  simp only [advance] at m
  unfold spare at h g
  rw [←d] at h b m
  obtain ⟨q,c⟩ := extra_inj v u h g (Prod.ext b.symm m)
  exact Prod.ext (Odd.unique a.symm d.symm q k.symm r.symm) c

#print axioms inverseRoute
#print axioms advance_spec
#print axioms advance_inj
end OPAC.Core.Charges.Comp.LP
