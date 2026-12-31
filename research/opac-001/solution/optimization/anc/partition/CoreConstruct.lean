import CoreReduction
namespace OPAC.Core
open List

def ample (n : Nat) := 20*n+10

def Fits (r : Shape) (q : Runners) :=
  ∀ i, i<10 → (atRunner q i).length≤(track r i).length

theorem runner_mem {q : Runners} (k : q.length=10) (i : Nat) (u : i<10) :
    atRunner q i ∈ q := by
  rw [atRunner,List.getElem?_eq_getElem (show i<q.length by omega)]
  exact List.getElem_mem _

theorem runnerWeight {q : Runners} (s : Shape) (m : s ∈ q) : s.sum≤weight q := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  simp [weight];omega

theorem fits_ample {n : Nat} {q : Runners} {c : Shape} (m : (q,c) ∈ objects n) :
    Fits (βset (ample n) c) q := by
  obtain ⟨k,g,w,v,z⟩ := (objects_iff ..).mp m
  have t := len_le_sum v
  have u : c.length≤ample n := by unfold ample;omega
  have p := (packed (βdesc v u)).mp ((closed_iff ..).mpr z)
  intro i e
  have a := runner_mem k i e
  have b := len_le_sum (g _ a)
  have y := runnerWeight _ a
  have h : n∈track (βset (ample n) c) i := by
    rw [track_iff e]
    exact βmem.mpr (.inl (by unfold ample;omega))
  rw [p i e,memBase] at h
  omega

theorem placed_order {q : Runners} {r : Shape}
    (k : q.length=10) (g : Good q) (f : Fits r q) : Ordered (place r q) :=
  fun i u => βdesc (g _ (runner_mem k i u)) (f i u)

theorem placed_collapse {q : Runners} {r : Shape} (v : Desc r) (z : Closed r)
    (k : q.length=10) (g : Good q) (f : Fits r q) :
    Collapse (arrange (place r q)) r := by
  intro i u
  rw [arranged (placed_order k g f) i u,place,βlen (f i u)]
  exact (packed v).mp z i u

theorem placed_components {q : Runners} {r : Shape}
    (k : q.length=10) (g : Good q) (f : Fits r q) :
    components (arrange (place r q))=q := by
  have o := placed_order k g f
  apply List.ext_getElem (by simp [components,k])
  intro i a b
  have u : i<10 := by omega
  have e := componentAt (arrange (place r q)) i u
  rw [arranged o i u,place,decode_β (g _ (runner_mem k i u)) (f i u)] at e
  rwa [atRunner,atRunner,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at e

theorem collapse_unique {l r : Shape} (v : Desc r) (p : Collapse l r) : lowerAll l=r := by
  apply tracks_eq (lowerDesc l) v
  intro i u
  rw [lowerCollapse l i u,p i u]

theorem combine_spec {q : Runners} {c : Shape} {h : Nat}
    (k : q.length=10) (g : Good q) (v : IsPart c) (z : Closed (beads c))
    (u : c.length≤h) (f : Fits (βset h c) q) :
    let x := combine10 h (q,c)
    IsPart x ∧ x.length≤h ∧ x.sum=c.sum+10*weight q ∧
    split10 h x=(q,c) := by
  let r := βset h c
  let l := arrange (place r q)
  have d : Desc l := arrangeDesc (placed_order k g f)
  have t : Desc r := βdesc v u
  have p : Collapse l r := placed_collapse t ((closed_iff ..).mpr z) k g f
  have y : components l=q := placed_components k g f
  have a : l.length=h := (collapse_length d t p).trans (βlen u)
  obtain ⟨vx,ux,m⟩ := decodeAll d
  rw [a] at ux m
  have pc : Collapse (βset h (decode l)) (βset h c) := by rw [m];exact p
  have sz := sizeCollapse vx v ux u pc
  rw [m,y] at sz
  refine ⟨vx,ux,sz,?_⟩
  change split10 h (decode l)=(q,c)
  rw [split10,shrink,m,y,collapse_unique t p,decode_β v u]

theorem split_combine {n : Nat} {z : Runners × Shape} (m : z ∈ objects n) :
    combine10 (ample n) z ∈ parts n ∧ split10 (ample n) (combine10 (ample n) z)=z := by
  obtain ⟨q,c⟩ := z
  obtain ⟨k,g,w,v,z⟩ := (objects_iff ..).mp m
  have a := len_le_sum v
  obtain ⟨vx,_,sz,e⟩ := combine_spec k g v z (by unfold ample;omega) (fits_ample m)
  exact ⟨(Port.partsEq ..).mpr ⟨vx,sz.trans w⟩,e⟩

#print axioms split_combine
end OPAC.Core
