import CoreInvariant
namespace OPAC.Core
open List

/-- Use an explicit bead count, so numbering of runners can be tracked. -/
def lowerAll (l : Shape) := arrange (fun i => base (track l i).length)
def shrink (h : Nat) (x : Shape) := decode (lowerAll (βset h x))
def split10 (h : Nat) (x : Shape) := (components (βset h x), shrink h x)
def atRunner (q : Runners) (i : Nat) : Shape := q[i]?.getD []
def place (r : Shape) (q : Runners) (i : Nat) :=
  βset (track r i).length (atRunner q i)
def combine10 (h : Nat) (z : Runners × Shape) :=
  decode (arrange (place (βset h z.2) z.1))

theorem lowerDesc (l : Shape) : Desc (lowerAll l) :=
  arrangeDesc (fun _ _ => baseDesc _)
theorem lowerCollapse (l : Shape) : Collapse l (lowerAll l) :=
  fun i u => arranged (fun _ _ => baseDesc _) i u

theorem reduction {h : Nat} {x : Shape} (v : IsPart x) (u : x.length≤h) :
    IsPart (shrink h x) ∧ (shrink h x).length≤h ∧
    Collapse (βset h x) (βset h (shrink h x)) := by
  have y := lowerCollapse (βset h x)
  have b := lowerDesc (βset h x)
  have e := (collapse_length (βdesc v u) b y).symm.trans (βlen u)
  obtain ⟨m,t,q⟩ := decodeAll b
  rw [e] at t q
  refine ⟨m,t,?_⟩
  unfold shrink
  rw [q];exact y

theorem intoObjects {h n : Nat} {x : Shape} (u : x.length≤h) (m : x ∈ parts n) :
    split10 h x ∈ objects n ∧
    bg x = bg (split10 h x).2 ∧ crank x = crank (split10 h x).2 := by
  obtain ⟨v,w⟩ := (Port.partsEq ..).mp m
  obtain ⟨a,b,p⟩ := reduction v u
  obtain ⟨s,_,t⟩ := invariant v a u b p
  refine ⟨(objects_iff ..).mpr ?_,s,t⟩
  obtain ⟨k,g⟩ := good_components (βdesc v u)
  exact ⟨k,g,(sizeCollapse v a u b p).symm.trans w,a,
    (closed_iff ..).mp (collapse_closed (βdesc a b) p)⟩

theorem componentAt (l : Shape) (i : Nat) (u : i<10) :
    atRunner (components l) i = decode (track l i) := by
  rw [atRunner,components,List.getElem?_map,List.getElem?_range u];rfl

theorem place_components {l r : Shape} (d : Desc l) (p : Collapse l r)
    (i : Nat) (u : i<10) :
    place r (components l) i = track l i := by
  rw [place,componentAt l i u,p i u,lenBase]
  exact (decodeAll (track_ordered d i u)).2.2

theorem revert_tracks {l r : Shape} (d : Desc l) (p : Collapse l r) :
    arrange (place r (components l)) = l := by
  have o : Ordered (place r (components l)) := by
    intro i u
    rw [place_components d p i u];exact track_ordered d i u
  apply tracks_eq (arrangeDesc o) d
  intro i u
  rw [arranged o i u,place_components d p i u]

theorem combine_split {h : Nat} {x : Shape} (v : IsPart x) (u : x.length≤h) :
    combine10 h (split10 h x)=x := by
  obtain ⟨_,_,p⟩ := reduction v u
  dsimp [combine10,split10]
  rw [revert_tracks (βdesc v u) p,decode_β v u]

#print axioms intoObjects
#print axioms combine_split
end OPAC.Core
