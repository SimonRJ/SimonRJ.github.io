import Lateral
namespace OPAC.Port
instance : Inhabited Tiles.Tag := ⟨.q⟩
def localH (s : Bool) (N v : Int) (y : G × HP) :=
  geo N y.1 ∧ y.2∈hs s y.1.1 ∧ testH s y.1.2.1 y.1.2.2 v (some y.2)=true
def localC (s : Bool) (y : G × HP) := sign y.1 + (minus s y.2.1+bit y.2.2.1)

theorem canGeo {s q : Bool} {z : HP} (l : z∈hs s q) : s=true ∨ q=true := by
  cases s <;> cases q <;> simp
  exact absurd l (by have e : hs false false=[] := (by decide +kernel);rw [e];simp)

theorem smallJoint (s : Bool) (N v : Int) : Small (joint s N v) := by
  have r : Small (fun x => x∈pool s true ∨ x∈pool s false) :=
    ⟨pool s true ++ pool s false,fun _ h => List.mem_append.mpr h⟩
  apply ((geoSmall N).prod r).sub
  rintro ⟨⟨q,a,b⟩,y⟩ ⟨g,_,l,_⟩
  exact ⟨g,by cases q;exact .inr l;exact .inl l⟩

local instance : DecidableEq Joint := instDecidableEqOfLawfulBEq
local instance : DecidableEq (Option HP) := instDecidableEqOfLawfulBEq
instance (s : Bool) (N v : Int) (x : Joint) : Decidable (joint s N v x) := by unfold joint;infer_instance
def localMatch (s : Bool) (n t : Int) (h : good s n) :
    Match (localH s (2*(n+inc s)) (t%p s)) (localC s) := by
  let N := 2*(n+inc s)
  let v := t%p s
  let P := fun x : Joint => joint s N v x ∧ x.2≠none
  have m : Match P (dye s v) := by
    apply removeMatched _ _ _ (fun _ z => z.1) (smallJoint _ _ _) (jointMatch s n t h)
    obtain ⟨f,k⟩ := crossMate N
    refine ⟨fun x => (f x.1,none),?_⟩
    rintro ⟨g,y⟩ ⟨u,w⟩
    have e : y=none := Classical.byContradiction (fun d => w ⟨u,d⟩)
    subst y
    obtain ⟨l,r,c⟩ := k g u.1
    have z := u.2.2.2
    change testH s g.2.1 g.2.2 v none=true at z
    simp [testH,allow] at z
    simp only [P,joint,dye,testH,tone,pool,List.mem_cons,decide_eq_true_eq,allow] 
    unfold crossColor at c
    grind
  refine transport _ _ _ _ (fun y => (y.1,some y.2)) (fun x => (x.1,x.2.getD default)) ?_ ?_ m
  · rintro ⟨g,⟨l,e,t,d⟩⟩ ⟨u,w,z⟩
    have a := canGeo w
    exact ⟨⟨⟨u,a,by simpa [pool] using w,z⟩,by simp⟩,rfl,rfl⟩
  · rintro ⟨g,(_|y)⟩ ⟨⟨u,_,w,z⟩,ne⟩
    · exact (ne rfl).elim
    · exact ⟨⟨u,by simpa [pool] using w,z⟩,rfl⟩

abbrev Lat := A × G × HP
def lat (s : Bool) (N t : Int) (y : Lat) := localH s N ((t-power s y.1)%p s) y.2
def latC (s : Bool) (y : Lat) := localC s y.2 + neg s y.1
def latMatch (s : Bool) (n t : Int) (h : good s n) :
    Match (lat s (2*(n+inc s)) t) (latC s) := by
  let f a := (localMatch s n (t-power s a) h).run
  refine ⟨fun y => (y.1,f y.1 y.2),?_⟩
  rintro ⟨a,y⟩ v
  have k : localH s (2*(n+inc s)) ((t-power s a)%p s) (f a y) ∧ f a (f a y)=y ∧
      localC s (f a y)%2 ≠ localC s y%2 := (localMatch s n (t-power s a) h).spec y v
  exact ⟨k.1,congrArg (Prod.mk a) k.2.1,by simp only [latC];omega⟩
end OPAC.Port
