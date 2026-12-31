import CoreBeta
namespace OPAC.Core
open List

/-- Low-order residues are fixed runner numbers, using 0 through 9. -/
def track (l : Shape) (i : Nat) := (l.filter (·%10 == i)).map (·/10)
def display (p : Nat → Shape) := (List.range 10).flatMap fun i =>
    (p i).map (fun a => a*10+i)
def arrange (p : Nat → Shape) :=
  (display p).mergeSort (fun a b => decide (a≥b))
def Ordered (p : Nat → Shape) := ∀ i, i<10 → Desc (p i)

theorem track_iff {l : Shape} {i b : Nat} (h : i<10) :
    b∈track l i ↔ b*10+i ∈ l := by
  simp [track]
  constructor
  · rintro ⟨a,⟨m,t⟩,e⟩
    rwa [show b*10+i=a by omega]
  · intro m
    exact ⟨b*10+i,⟨m,by omega⟩,by omega⟩

theorem track_ordered {l : Shape} (d : Desc l) : Ordered (track l) := by
  intro i _
  unfold track
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ d)
  intro a b ha hb e
  simp at ha hb
  change a/10 > b/10
  omega

theorem display_mem {p : Nat → Shape} {t : Nat} :
    t ∈ display p ↔ (t/10) ∈ p (t%10) := by
  constructor
  · intro m
    obtain ⟨i,mi,h⟩ := List.mem_flatMap.mp m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp mi
    rwa [show (a*10+i)/10 = a by omega, show (a*10+i)%10 = i by omega]
  · intro h
    exact List.mem_flatMap.mpr ⟨t%10,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨t/10,h,by omega⟩⟩

theorem display_unique {p : Nat → Shape} (h : Ordered p) :
    (display p).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i m
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (h i (List.mem_range.mp m))
    intro a b g
    change a*10+i≠b*10+i
    omega
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j u v e a ma b mb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mb
    simp at u v
    omega

theorem reassemble {l : Shape} (d : Desc l) : l.Perm (display (track l)) := by
  apply (List.perm_ext_iff_of_nodup (descUnique d) (display_unique (track_ordered d))).mpr
  intro a
  rw [display_mem,track_iff (by omega),show a/10*10+a%10=a by omega]

theorem arrangeDesc {p : Nat → Shape} (h : Ordered p) : Desc (arrange p) := by
  let rel := fun a b : Nat => decide (a≥b)
  have n := (List.mergeSort_perm (display p) rel).symm.nodup (display_unique h)
  have w := List.pairwise_mergeSort (le:=rel)
    (by simp [rel];intros;omega) (by simp [rel];intros;omega) (display p)
  apply List.Pairwise.imp _ (List.Pairwise.and w n)
  intro a b u
  simp [rel] at u
  omega

theorem ordered_eq {l r : Shape} (u : Desc l) (v : Desc r)
    (e : ∀ a, a∈l ↔ a∈r) : l=r :=
  List.Perm.eq_of_pairwise (by intros;omega) u v
    ((List.perm_ext_iff_of_nodup (descUnique u) (descUnique v)).mpr e)

theorem tracks_eq {l r : Shape} (u : Desc l) (v : Desc r)
    (e : ∀ i, i<10 → track l i=track r i) : l=r := by
  apply ordered_eq u v
  intro a
  rw [show a∈l ↔ (a/10) ∈ track l (a%10) by
        rw [track_iff (by omega),show a/10*10+a%10=a by omega],
      e _ (by omega),track_iff (by omega),show a/10*10+a%10=a by omega]

theorem arranged {p : Nat → Shape} (h : Ordered p) (i : Nat) (u : i<10) :
    track (arrange p) i=p i := by
  apply ordered_eq (track_ordered (arrangeDesc h) i u) (h i u)
  intro a
  rw [track_iff u,arrange,(List.mergeSort_perm ..).mem_iff,display_mem,
    show (a*10+i)/10=a by omega,show (a*10+i)%10=i by omega]

theorem equalLength {l r : Shape} (d : Desc l) (v : Desc r)
    (e : ∀ i, i<10 → (track l i).length=(track r i).length) : l.length=r.length := by
  rw [(reassemble d).length_eq,(reassemble v).length_eq]
  simp only [display,List.length_flatMap,List.length_map]
  exact congrArg List.sum (List.map_congr_left (fun i h => e i (List.mem_range.mp h)))

theorem noSpaces {l : Shape} (d : Desc l)
    (g : ∀ a∈l, 0<a → a-1∈l) : l=base l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp d
    have r : l.length≤a := (decodeSpec v a u).1
    have k := ih v (by
      intro t m e
      have s := u t m
      exact (List.mem_cons.mp (g t (by simp [m]) e)).resolve_left (by omega))
    have b : a=l.length := by
      by_cases h : 0<a
      · have m := (List.mem_cons.mp (g a (by simp) h)).resolve_left (by omega)
        have w := (memBase ..).mp (show a-1∈base l.length by rwa [←k])
        omega
      · omega
    rw [List.length_cons,nextBase,←k,b]

theorem packed {l : Shape} (d : Desc l) :
    Closed l ↔ ∀ i, i<10 → track l i = base (track l i).length := by
  constructor
  · intro c i u
    apply noSpaces (track_ordered d i u)
    intro a m g
    rw [track_iff u] at m ⊢
    rw [show (a-1)*10+i = a*10+i-10 by omega]
    exact c _ m (by omega)
  · intro h b m k
    have i : b%10<10 := by omega
    have t : b/10 ∈ track l (b%10) := by
      rw [track_iff i,show b/10*10+b%10=b by omega];exact m
    rw [h _ i,memBase] at t
    have u : b/10-1 ∈ track l (b%10) := by
      rw [h _ i,memBase];omega
    rwa [track_iff i,show (b/10-1)*10+b%10=b-10 by omega] at u

#print axioms arranged
#print axioms packed
end OPAC.Core
