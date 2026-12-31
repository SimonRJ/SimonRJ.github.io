import CoreAbacus
namespace OPAC.Core
open List

/-- Slide each runner's beads all the way down, retaining its bead count. -/
def Collapse (l r : Shape) :=
  ∀ i, i<10 → track r i=base (track l i).length

def components (l : Shape) : Runners :=
  (List.range 10).map fun i => decode (track l i)

theorem collapse_length {l r : Shape} (d : Desc l) (v : Desc r) (p : Collapse l r) :
    l.length=r.length := by
  apply equalLength d v
  intro i u
  rw [p i u,lenBase]

theorem collapse_closed {l r : Shape} (v : Desc r) (p : Collapse l r) : Closed r := by
  apply (packed v).mpr
  intro i u
  rw [p i u,lenBase]

theorem good_components {l : Shape} (d : Desc l) :
    (components l).length=10 ∧ Good (components l) := by
  refine ⟨by simp [components],?_⟩
  intro s h
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp h
  exact (decodeAll (track_ordered d i (List.mem_range.mp u))).1

def Affine (f : Nat → Int) (m : Int) :=
  ∀ i, i<10 → ∀ b : Nat, f (b*10+i)=f i + m*b

theorem chargeBeads (f : Nat → Int) (m : Int) (a : Affine f m)
    (x : Shape) (i : Nat) (u : i<10) :
    total (fun b => f (b*10+i)) (beads x) =
      total (fun b => f (b*10+i)) (base x.length) + m * (x.sum:Int) := by
  induction x with
  | nil => simp [beads,base,zeros,total]
  | cons b l ih =>
    rw [beads,total_cons,List.length_cons,nextBase,total_cons,ih,a i u,a i u,
      List.sum_cons,Int.natCast_add,Int.natCast_add,Int.mul_add,Int.mul_add]
    omega

theorem chargeTrack (f : Nat → Int) (m : Int) (a : Affine f m)
    {l : Shape} (d : Desc l) (i : Nat) (u : i<10) :
    total (fun b => f (b*10+i)) l =
      total (fun b => f (b*10+i)) (base l.length) + m * ((decode l).sum:Int) := by
  obtain ⟨_,h,t⟩ := decodeAll d
  have e := chargeBeads f m a (decode l ++ zeros (l.length-(decode l).length)) i u
  have z : (decode l ++ zeros (l.length-(decode l).length)).length=l.length := by
    simp [zeros];omega
  unfold βset at t
  rw [t,z,List.sum_append] at e
  simpa [zeros,List.sum_replicate_nat] using e

theorem chargeTracks (f : Nat → Int) (m : Int) (a : Affine f m)
    {l r : Shape} (d : Desc l) (p : Collapse l r) (is : List Nat) (b : ∀ i∈is, i<10) :
    total f (is.flatMap (fun i => (track l i).map (fun t => t*10+i))) =
    total f (is.flatMap (fun i => (track r i).map (fun t => t*10+i))) +
      m * (weight (is.map fun i => decode (track l i)) : Int) := by
  induction is with
  | nil => simp [total,weight]
  | cons i is ih =>
    have u := b i (by simp)
    have t := chargeTrack f m a (track_ordered d i u) i u
    rw [← p i u] at t
    rw [List.flatMap_cons,List.flatMap_cons,total_append,total_append,ih
      (fun j h => b j (List.mem_cons_of_mem _ h)),List.map_cons]
    have y : ∀ z : Shape, total f (z.map (fun t => t*10+i)) =
        total (fun t => f (t*10+i)) z := by
      intro z
      simp [total,List.map_map,Function.comp_def]
    rw [y,y,t,show weight (decode (track l i) :: (is.map fun j => decode (track l j))) =
      (decode (track l i)).sum + weight (is.map fun j => decode (track l j)) by rfl,
      Int.natCast_add,Int.mul_add]
    omega

theorem chargeCollapse (f : Nat → Int) (m : Int) (a : Affine f m)
    {l r : Shape} (d : Desc l) (v : Desc r) (p : Collapse l r) :
    total f l = total f r + m * (weight (components l):Int) := by
  rw [total_perm _ (reassemble d),total_perm _ (reassemble v)]
  exact chargeTracks f m a d p _ (fun _ h => List.mem_range.mp h)

def raw (b : Nat) : Int := b
theorem raw_charge (x : Shape) :
    total raw (beads x) = total raw (base x.length) + x.sum := by
  induction x with
  | nil => simp [beads,base,zeros,total]
  | cons b x ih =>
    rw [beads,List.length_cons,nextBase,total_cons,total_cons,ih,List.sum_cons]
    unfold raw;omega

theorem βcharge {x : Shape} {h : Nat} (u : x.length≤h) :
    total raw (βset h x) = total raw (base h) + x.sum := by
  rw [βset,raw_charge,show (x++zeros (h-x.length)).length=h by simp [zeros];omega]
  simp [zeros,List.sum_replicate_nat]

theorem sizeCollapse {x y : Shape} {h : Nat}
    (vx : IsPart x) (vy : IsPart y) (ux : x.length≤h) (uy : y.length≤h)
    (p : Collapse (βset h x) (βset h y)) :
    x.sum = y.sum + 10*weight (components (βset h x)) := by
  have q := chargeCollapse raw 10 (by intro i _ b;unfold raw;omega)
    (βdesc vx ux) (βdesc vy uy) p
  rw [βcharge ux,βcharge uy] at q
  omega

#print axioms sizeCollapse
end OPAC.Core
