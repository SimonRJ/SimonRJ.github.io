import CoreCutSharp
namespace OPAC.Core.Cut
variable {F A : Type} [DecidableEq F]

def binaryRow (x : F) (r : Cycle F) : Cycle Bool :=
  ⟨r.start,decide (r.first=x),r.rest.map (fun b => decide (b=x))⟩

theorem binaryPrice (p t : Int) (x : F) (s : Int) (l : List F) :
    total (price p t x) (walk s l) =
    total (price p t true) (walk s (l.map fun b => decide (b=x))) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [walk,List.map_cons,total_cons,ih,price,decide_eq_true_eq]

theorem specificLower {p : Nat} (t : Int) (x : F) (f : A → F × Int) (objects : List A)
    {pos neg : List (F × Int)} {d : Int} (h : 2≤p)
    (u : Divisible p (objects.map f) pos neg) (e : coefficient pos neg (x,t) = -d)
    (rs : List (Cycle F)) (g : Covers f objects p rs) :
    2*d ≤ total variableRow (rs.map (binaryRow x)) ∧
    4*d ≤ total changes (rs.map (binaryRow x)) := by
  obtain ⟨s,v⟩ := (cover_iff ..).mp g
  have sz : Sizes p (rs.map (binaryRow x)) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    simpa [Size,binaryRow] using s a ha
  have cmp (l : List (Cycle F)) :
      total (price p t true) ((l.map (binaryRow x)).flatMap sites) =
      total (price p t x) (l.flatMap sites) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,total_append,total_append,ih]
      exact congrArg (fun z => z + _) (binaryPrice p t x a.start (a.first::a.rest)).symm
  have w := bound t true _ h sz
  rw [cmp,total_perm _ v,price_identity _ _ h u,e] at w
  omega
#print axioms specificLower
end OPAC.Core.Cut
