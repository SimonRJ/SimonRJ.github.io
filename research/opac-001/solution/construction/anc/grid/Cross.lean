import SmallProducts
namespace OPAC.Port
open Cell (rawP rawC)
open Lattice (T Q D)
open Network (bits everyBit)
abbrev G := Bool × Int × Int
def geo (n : Int) (g : G) := rawP g.1 n (.d g.2.1 g.2.2)
def sign (g : G) := rawC g.1 (.d g.2.1 g.2.2)
def flip (q : Bool) : Int := if q then 0 else 1
def crossColor (g : G) := sign g + flip g.1
abbrev R := Bool × Bridge.Raw
def common (n : Int) (x : R) := rawP x.1 n x.2
def ink (x : R) := rawC x.1 x.2 + flip x.1

theorem geoBound {n : Int} {q : Bool} {a b : Int} (v : geo n (q,a,b)) :
    (a.natAbs:Int)+b.natAbs ≤ n := by
  have := latticeBounds a b
  cases q <;> simp [geo,rawP] at v
  · rw [←v];exact this.1
  · rw [←v.2];exact this.2 v.1

theorem geoSmall (n : Int) : Small (geo n) := by
  let l := box n.natAbs
  refine ⟨bits.flatMap fun q => l.flatMap fun a => l.map fun b => (q,a,b),?_⟩
  rintro ⟨q,a,b⟩ v
  have := geoBound v
  exact List.mem_flatMap.mpr ⟨q,everyBit _,List.mem_flatMap.mpr ⟨a,boxSpec (by omega) (by omega),
    List.mem_map.mpr ⟨b,boxSpec (by omega) (by omega),rfl⟩⟩⟩

deriving instance DecidableEq for Bridge.Raw
instance (n : Int) (x : R) : Decidable (common n x) := by
  rcases x with ⟨q,y⟩;cases y <;> cases q <;> simp only [common,rawP,↓reduceIte,Bool.false_eq_true] <;> infer_instance
def crossMate (n : Int) : Match (geo n) crossColor := by
  let r := n.natAbs+1
  have s : Small (common n) := by
    obtain ⟨l,h⟩ := geoSmall n
    refine ⟨(l.map fun g => (g.1,Bridge.Raw.d g.2.1 g.2.2)) ++
      bits.flatMap (fun q => (box r).flatMap fun m => (box r).flatMap fun j =>
        (shapes r).map fun x => (q,.f m j x)),?_⟩
    rintro ⟨q,(_|_)⟩ v
    · rename_i m j x
      obtain ⟨p,d,u,w⟩ := v
      have := triangleBounds m
      exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,everyBit _,List.mem_flatMap.mpr
        ⟨m,boxSpec (by omega) (by omega),List.mem_flatMap.mpr ⟨j,boxSpec (by omega) (by omega),
          List.mem_map.mpr ⟨x,shapesSpec p (by omega),rfl⟩⟩⟩⟩))
    · rename_i a b
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(q,a,b),h _ v,rfl⟩))
  let P : R → Prop := fun x => common n x ∧ (match x.2 with | .d .. => True | _ => False)
  letI : DecidablePred P := by rintro ⟨q,x⟩;cases x <;> simp only [P] <;> infer_instance
  have u : Match (common n) ink := by
    let f q := (Cell.rawMatch q n).run
    refine ⟨fun x => (x.1,f x.1 x.2),?_⟩
    rintro ⟨q,x⟩ v
    obtain ⟨t,e,c⟩ := (Cell.rawMatch q n).spec x v
    change rawP q n (f q x) ∧ (q,f q (f q x))=(q,x) ∧ (rawC q (f q x)+flip q)%2≠(rawC q x+flip q)%2
    change rawC q (f q x)%2≠rawC q x%2 at c
    exact ⟨t,congrArg (Prod.mk q) e,by omega⟩
  have m := removeMatched _ P ink (fun _ v => v.1) s u
    ⟨fun x => (!x.1,x.2),by
      rintro ⟨q,x⟩;cases x <;> cases q <;> simp [P,common,ink,flip,rawP,rawC] <;> grind⟩
  exact transport _ _ _ _ (fun g => (g.1,.d g.2.1 g.2.2))
    (fun x => match x.2 with | .d a b => (x.1,a,b) | _ => default)
    (by rintro ⟨q,a,b⟩ v;exact ⟨⟨v,trivial⟩,rfl,rfl⟩)
    (by rintro ⟨q,x⟩;cases x <;> simp [P,geo,common]) m
end OPAC.Port
