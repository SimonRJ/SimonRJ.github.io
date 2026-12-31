import Roots
import Frame
namespace OPAC
open PartitionDP
theorem peelRoot (z : Node) (P : Node → Prop) : (∃ w, some z=some w ∧ P w) ↔ P z := by simp
namespace RankPath
theorem rootSpec (p : Word) (n i a b : Nat) (m : Mode) :
    (a,b)::p ∈ fibre true n i m ↔
    ¬(i=0 ↔ m=.free) ∧ a=b+i ∧ legal n n ((a,b)::p) ∧
      area ((a,b)::p)=n ∧ CrankPath.scan m p := by
  rw [fibreSpec,legal,area]
  simp only [root,ite_true]
  split
  · simp_all
  split
  · rename_i g;simp only [peelRoot,CrankPath.modeLaw p true _ _ _ _ m,countsRows]
    grind
  · simp;omega

theorem diagram (p : Word) (n i a b : Nat) (m : Mode)
    (h : (a,b)::p ∈ fibre true n i m) :
    let x := decode ((a,b)::p)
    IsPart x ∧ x.sum=n ∧ rank x=i ∧ encode n x=(a,b)::p := by
  obtain ⟨_,e,g,j,_⟩ := (rootSpec _ _ _ _ _ _).mp h
  obtain ⟨u,v,w⟩ := decodeSpec _ n n n g (Nat.le_refl _)
  obtain ⟨_,_,q⟩ := encodeSpec n n n _ u v v
  rw [w] at q
  have d := (decodeSpec p b a b g.2.2 (Nat.le_refl _)).2.1
  have t := (padSpec (decodeSpec p b a b g.2.2 (Nat.le_refl _)).1 d).2.1
  exact ⟨(cap u).1,q.symm.trans j,by simp [rank,decode,t];omega,w⟩
end RankPath

namespace CrankPath
open Crank
theorem rootSpec (p : Word) (n i u v : Nat) (m : Mode) (hv : 0<v) :
    (u,v)::p ∈ fibre false n i m ↔
    ¬(i=0 ↔ m=.free) ∧ v=u+i ∧ (0<u ∨ 2≤v) ∧
    p.length=v-1 ∧ limit u (v-1) p ∧ scan m p ∧
    (let t := u*v+u+v+mass (v-1) (p.map Prod.fst)+mass (v-1) (p.map Prod.snd)
     t≤n ∧ (0<u ∨ t=n)) := by
  rw [fibreSpec]
  simp only [root, Bool.false_eq_true,ite_false]
  split
  · simp_all
  split
  · simp only [peelRoot,modeLaw p false _ _ _ _ m]
    have s (r : Nat) : accept false ⟨.free,r,u,v,v⟩ p ↔ _ :=
      (show accept false ⟨.free,r,u,v,v⟩ p ↔
         accept false ⟨.free,r,u,v,v-1+1⟩ p by rw [Nat.sub_add_cancel hv]).trans
        (countsRows p r u v (v-1))
    rw [s];dsimp;grind
  · simp;omega

theorem leftBound (u k : Nat) (p : Word) (l : p.length=k) (h : limit u k p) :
    Bare u (unpack k (p.map Prod.fst)) := by
  induction p generalizing k with
  | nil => simp at l;subst k;exact ⟨trivial,by simp [unpack]⟩
  | cons x xs ih =>
    rcases x with ⟨i,j⟩
    rw [List.length_cons] at l;subst k
    rw [limit] at h
    rcases h.1 with a|a
    · exact widen (unpackSpec _ _ (by simp)).1 a
    · subst i;simpa [unpack] using ih xs.length rfl h.2

def frameOf (u v : Nat) (p : Word) := Frame.mk u v (p.map Prod.fst) (p.map Prod.snd)
theorem diagram (p : Word) (n i u v : Nat) (m : Mode) (h : (u,v)::p ∈ fibre false n i m) :
    let d := restore n (frameOf u v p)
    d.ok ∧ d.size=n ∧ d.load=i ∧ pack d=frameOf u v p := by
  have hv : 0<v := by
    obtain ⟨z,e,_⟩ := (fibreSpec _ _ _ _ _ _).mp h
    simp [root] at e;omega
  obtain ⟨_,e,q,l,g,_,t⟩ := (rootSpec _ _ _ _ _ _ hv).mp h
  have a := leftBound u _ p l g
  obtain ⟨b,y,r⟩ := unpackSpec (v-1) (p.map Prod.snd) (by simp [l])
  obtain ⟨_,z,s⟩ := unpackSpec (v-1) (p.map Prod.fst) (by simp [l])
  rw [Nat.sub_add_cancel hv] at b
  have w : u≤v := by omega
  dsimp only at t
  simp only [restore,frameOf,Nat.max_eq_right w, Nat.ne_of_gt hv,ite_false]
  split
  · rename_i k;subst u
    have c : unpack (v-1) (p.map Prod.fst)=[] := by
      cases f : unpack (v-1) (p.map Prod.fst) with
      | nil => rfl
      | cons j l => rw [f] at a;have := a.1.2.1;have := a.1.1;omega
    rw [c] at z s
    simp only [Data.ok,Data.size,Data.load,pack,fields,Nat.zero_max,z,y]
    simp at t s
    exact ⟨⟨by omega,b⟩,by omega,by omega,trivial⟩
  · simp only [Data.ok,Data.size,Data.load,pack,fields,Nat.max_eq_right w,z,y]
    exact ⟨⟨by omega,a,hv,b⟩,by omega,by omega,trivial⟩
theorem small {u : Nat} {x : Shape} (v : Valid u x) : ∀ j∈x, j≤u := by
  induction x generalizing u with
  | nil => simp
  | cons a l ih =>
    intro j h
    rcases List.mem_cons.mp h with rfl|k
    · exact v.2.1
    exact Nat.le_trans (ih v.2.2 j k) v.2.1

theorem checkLimit (u k : Nat) (p : Word) (l : p.length=k)
    (h : Bare u (unpack k (p.map Prod.fst))) : limit u k p := by
  induction p generalizing k with
  | nil => simp at l;subst k;trivial
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    rw [List.length_cons] at l;subst k
    simp only [List.map_cons,unpack] at h
    rw [limit]
    constructor
    · by_cases e : i=0
      · exact Or.inr e
      · left;apply small h.1;cases i <;> simp_all [List.replicate_succ]
    · apply ih _ rfl
      have aux {y t : Shape} (v : Bare u (y++t)) : Bare u t := by
        suffices ∀ a : Shape, ∀ b, Valid b (a++t) → b≤u → Valid u t from
          ⟨this _ _ v.1 (Nat.le_refl _),fun i hi => v.2 _ (by simp [hi])⟩
        intro a
        induction a with
        | nil => intro b t l;exact mono (by simpa using t) l
        | cons x a ih =>
          intro b h l;rw [List.cons_append] at h
          exact ih _ h.2.2 (Nat.le_trans h.2.1 l)
      exact aux h

theorem revisit (d : Data) (h : d.ok) (u v : Nat) (p : Word)
    (e : pack d=frameOf u v p) (m : Mode) (i : Nat)
    (k : ¬(i=0 ↔ m=.free)) (a : v=u+i) (s : scan m p) :
    (u,v)::p ∈ fibre false d.size i m := by
  have z := bounds _ h
  have f : (pack d).u=u := congrArg Frame.u e
  have g : (pack d).v=v := congrArg Frame.v e
  have hv : 0<v ∧ (0<u ∨ 2≤v) := by
    cases d with
    | edge x y b => cases b <;> simp [pack,fields] at f g <;> have := h.1 <;> omega
    | core x y b c r =>
      simp [pack,fields] at f g
      have := h.1;have := h.2.2.1;omega
  have facts : ∃ A B, fields d=(u,v,A,B) ∧ Bare u A ∧
      u*v+u+v+A.sum+B.sum≤d.size ∧ (0<u ∨ u*v+u+v+A.sum+B.sum=d.size) := by
    cases d with
    | edge x y b =>
      cases b
      · simp [pack,fields] at g;omega
      · simp [pack,fields] at f g;subst u;subst v
        exact ⟨[],y,rfl,⟨trivial,by simp⟩,by simp [Data.size],by simp [Data.size]⟩
    | core x y b c r =>
      simp [pack,fields] at f g;subst u;subst v
      exact ⟨y,c,rfl,h.2.1,by simp [Data.size],Or.inl h.1⟩
  obtain ⟨A,B,t,w,q,y⟩ := facts
  have hu : u≤v := by omega
  simp only [pack,t,Nat.max_eq_right hu,frameOf,Frame.mk.injEq,true_and] at e
  simp only [t,Nat.max_eq_right hu] at z
  have l := (inverse _ _ z.1).1
  have j := (inverse _ _ z.1).2
  have b := (inverse _ _ z.2.1).2
  rw [e.1,List.length_map] at l
  rw [e.1] at j
  rw [e.2] at b
  have r := (unpackSpec (v-1) (p.map Prod.fst) (by simp [l])).2.2
  have c := (unpackSpec (v-1) (p.map Prod.snd) (by simp [l])).2.2
  rw [j] at r;rw [b] at c
  apply (rootSpec _ _ _ _ _ _ hv.1).mpr
  refine ⟨k,a,hv.2,l,checkLimit _ _ _ l (by rw [j];exact w),s,?_⟩
  rw [←r,←c];exact ⟨q,y⟩
#print axioms diagram
#print axioms revisit
#print axioms RankPath.diagram
end CrankPath
end OPAC

namespace OPAC.RankPath
open PartitionDP
theorem revisit {x : Shape} (v : IsPart x) (n : Nat) (s : x.sum=n)
    (p : Word) (a b i : Nat) (m : Mode) (e : encode n x=(a,b)::p)
    (k : ¬(i=0 ↔ m=.free)) (l : a=b+i) (c : CrankPath.scan m p) :
    (a,b)::p ∈ fibre true n i m := by
  have t := lengthBound x v
  have u : width x≤x.sum := by cases x <;> simp [width]
  have z := encodeSpec n n n x (mono v (by omega)) (by omega) (by omega)
  rw [e] at z
  exact (rootSpec p n i a b m).mpr ⟨k,l,z.1,z.2.2.trans s,c⟩
#print axioms revisit
end OPAC.RankPath
