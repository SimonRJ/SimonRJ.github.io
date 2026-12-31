import DissectLocal
namespace OPAC.Core.Charges.Comp.LP

def rep (p a : Bool) := if p then (if a then five else three) else (if a then three else one)
theorem rep_valid (p a : Bool) : (rep p a).sum=1 ∧ 0<(rep p a).Q := by
  cases p <;> cases a <;> decide

def orient (p a : Bool) (y : Five) : Five :=
  if p then (if a then y else ⟨y.a,y.b,y.c,y.e,y.d⟩)
  else (if a then ⟨y.b,y.a,y.c,y.d,y.e⟩ else y)
theorem oriented (p a : Bool) (y : Five) : orient p a (orient p a y)=y ∧
    (orient p a y).energy=y.energy ∧ bg p a (orient p a y)=bgTheta (rep p a) y := by
  rw [bgEq]
  have u : sig five=⟨1,1,1,1,1⟩ := by decide
  have v : sig three=⟨-1,1,1,-1,1⟩ := by decide
  have w : sig one=⟨-1,-1,1,-1,-1⟩ := by decide
  cases p <;> cases a <;>
    simp [rep,orient,u,v,w,bg,pol,mix,Five.energy,Five.sq,Five.sum] <;> grind

def readObj (p a : Bool) (s : Term) : Obj := (orient p a s.1.2,s.2)
def pool (p a : Bool) (j t : Int) : List Obj :=
  if t<0 then [] else (terms (actual (rep p a) t) j (rep p a)).map (readObj p a)

theorem pool_mem {p a : Bool} {j t : Int} {z : Obj} :
    z∈pool p a j t ↔ ValidObj p a j t z := by
  rw [pool]
  have u := ener z.1
  split
  · simp only [List.not_mem_nil,false_iff]; rintro ⟨_,_,u2⟩;unfold wt at u2;omega
  rename_i h
  obtain ⟨v,w⟩ := rep_valid p a
  obtain ⟨r,s⟩ := actualEq (rep p a) t (by omega)
  unfold deg at s
  rw [List.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨⟨_,l,m⟩,e,f⟩ := (terms_iff r _ _ _).mp hb
    rw [e] at m f
    obtain ⟨_,d,g⟩ := oriented p a b.1.2
    exact ⟨l,g.trans f,by simp only [wt,readObj,d];omega⟩
  · rintro ⟨k,l,m⟩
    obtain ⟨q,d,_⟩ := oriented p a z.1
    have g := (oriented p a (orient p a z.1)).2.2
    rw [q,l] at g
    unfold wt at m
    refine ⟨((rep p a,orient p a z.1),z.2),(terms_iff r _ _ _).mpr ?_,Prod.ext q rfl⟩
    exact ⟨⟨v,k,by dsimp only;omega⟩,rfl,g.symm⟩

theorem pool_nd (p a : Bool) (j t : Int) : (pool p a j t).Nodup := by
  rw [pool]
  split
  · exact List.nodup_nil
  have w := (rep_valid p a).2
  have r := (actualEq (rep p a) t (by omega)).1
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (terms_nd r j (rep p a))
  intro x y hx hy ne e
  have m := ((terms_iff r _ _ _).mp hx).2.1
  have n := ((terms_iff r _ _ _).mp hy).2.1
  have g := congrArg (fun v : Obj => orient p a v.1) e
  simp only [readObj,(oriented ..).1] at g
  exact ne (Prod.ext (Prod.ext (m.trans n.symm) g) (congrArg (fun v : Obj => v.2) e))

theorem pool_len (p a : Bool) (j t : Int) : ((pool p a j t).length:Int)=
    if p then (if a then tau5 j t else tau3 j t) else (if a then tau3 j t else tau1 j t) := by
  suffices ((pool p a j t).length:Int)=coeff (rep p a) j t by
    cases p <;> cases a <;> exact this
  rw [pool,coeff]
  split
  · rfl
  rw [List.length_map,theta_eq]

#print axioms pool_mem
#print axioms pool_len
#print axioms pool_nd
end OPAC.Core.Charges.Comp.LP
