import CoreRimCells
import CorePadding
namespace OPAC.Core.Rim
open List

theorem appendTop {x y : Shape} {n : Nat} (g : Top n x y) (s : Shape) :
    Top n (x++s) (y++s) := by
  induction g with
  | single p => exact Top.single p
  | next p _ ih => exact Top.next p ih

theorem appendStrip {x y : Shape} {n : Nat} (g : Strip n x y) (s : Shape) :
    Strip n (x++s) (y++s) := by
  induction g with
  | start p => exact Strip.start (appendTop p _)
  | skip _ ih => exact Strip.skip ih

theorem padExtend {x : Shape} {h H : Nat} (p : x.length≤h) (v : h≤H) :
    pad h x++zeros (H-h)=pad H x := by
  rw [pad,pad,List.append_assoc,zeros,zeros,zeros,List.replicate_append_replicate]
  rw [show h-x.length+(H-h)=H-x.length by omega]

theorem sameShrink {x y : Shape} {h : Nat} (v : IsPart x) (u : x.length≤h)
    (g : IsPart y) (w : y.length≤h) (f : Removal 10 x y) : shrink h x=shrink h y := by
  obtain ⟨b,p,q,t⟩ := f
  let H := h+10*b
  have a : b≤H := by unfold H;omega
  have j := appendStrip t (zeros (H-b))
  rw [padExtend p a,padExtend q a] at j
  obtain ⟨_,_,c,l,e,r⟩ := slide j
  have z (i : Nat) : (track (βset H x) i).length=(track (βset H y) i).length := by
    simp only [track,List.length_map]
    let pred := fun v : Nat => v%10==i
    change (List.filter pred (beads (pad H x))).length=(List.filter pred (beads (pad H y))).length
    rw [(e.filter pred).length_eq,(r.filter pred).length_eq]
    simp [pred,List.filter_cons]
    split <;> rfl
  have k : shrink H x=shrink H y := by
    unfold shrink lowerAll
    rw [show (fun i => base (track (βset H x) i).length)=
        (fun i => base (track (βset H y) i).length) from funext (fun i => congrArg base (z i))]
  exact (congrArg Prod.snd (padding_independent v u b)).symm.trans
    (k.trans (congrArg Prod.snd (padding_independent g w b)))

inductive Path : Nat → Shape → Shape → Prop
| done {x : Shape} (v : IsPart x) (p : isCore x=true) : Path 0 x x
| step {x y z : Shape} {n : Nat} (v : IsPart x) (r : Removal 10 x y) (h : Path n y z) :
    Path (n+1) x z

theorem terminates (x : Shape) (v : IsPart x) : ∃ n y, Path n x y := by
  by_cases w : Closed (beads x)
  · have h := (coreSpec x.sum x).mpr ⟨⟨v,rfl⟩,w⟩
    exact ⟨0,x,.done v (List.mem_filter.mp h).2⟩
  obtain ⟨y,g,r⟩ := strip_exists v w
  have z := (strip_invariant r).1
  obtain ⟨n,t,p⟩ := terminates y g
  exact ⟨n+1,t,.step v r p⟩
termination_by x.sum
decreasing_by omega

theorem endpoint {n : Nat} {x y : Shape} (f : Path n x y) :
    IsPart x ∧ IsPart y ∧ isCore y=true ∧ x.sum=y.sum+10*n ∧
    ∀ h, x.sum≤h → shrink h x=y ∧ weight (components (βset h x))=n := by
  induction f with
  | @done x v p =>
    have b := (core_criterion v).mp p
    have c : Closed (beads x) := Classical.byContradiction (fun t => b (strip_exists v t))
    refine ⟨v,v,p,by simp,?_⟩
    intro h l
    have u : x.length≤h := Nat.le_trans (len_le_sum v) l
    have g := (packed (βdesc v u)).mp ((closed_iff h x).mpr c)
    have q : Collapse (βset h x) (βset h x) := g
    have r := sizeCollapse v v u u q
    exact ⟨by rw [shrink,collapse_unique (βdesc v u) q,decode_β v u],by omega⟩
  | @step x y z n v r _ ih =>
    obtain ⟨a,b,c,k,j⟩ := ih
    have u := (strip_invariant r).1
    refine ⟨v,b,c,by omega,?_⟩
    intro h t
    have p : x.length≤h := Nat.le_trans (len_le_sum v) t
    have q : y.length≤h := Nat.le_trans (len_le_sum a) (by omega)
    have w := (sameShrink v p a q r).trans (j h (by omega)).1
    obtain ⟨i,m,d⟩ := reduction v p
    have l := sizeCollapse v i p m d
    rw [w] at l
    exact ⟨w,by omega⟩

theorem geometricCore {x : Shape} (v : IsPart x) :
    Path (weight (split10 (ample x.sum) x).1) x (split10 (ample x.sum) x).2 := by
  obtain ⟨n,y,f⟩ := terminates x v
  obtain ⟨p,q⟩ := (endpoint f).2.2.2.2 (ample x.sum) (by unfold ample;omega)
  simp only [split10,p,q]
  exact f

#print axioms endpoint
#print axioms geometricCore
end OPAC.Core.Rim
