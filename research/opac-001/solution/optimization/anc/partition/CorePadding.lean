import CorePartitions
namespace OPAC.Core
open List

theorem βextend {x : Shape} {h : Nat} (u : x.length≤h) (t i : Nat) :
    i∈βset (h+t) x ↔ i<t ∨ ∃ b∈βset h x, i=b+t := by
  simp only [βmem]
  constructor
  · rintro (e|⟨a,m,e⟩)
    · by_cases p : i<t
      · exact .inl p
      · exact .inr ⟨i-t,.inl (by omega),by omega⟩
    · exact .inr ⟨a+(h-x.length),.inr ⟨a,m,rfl⟩,by omega⟩
  · rintro (e|⟨b,m,e⟩)
    · left;omega
    · rcases m with m|⟨a,p,w⟩
      · left;omega
      · exact .inr ⟨a,p,by omega⟩

theorem trackExtend {x : Shape} {h : Nat} (v : IsPart x) (u : x.length≤h)
    (i : Nat) (b : i<10) :
    let l := track (βset h x) i
    track (βset (h+10) x) i = βset (l.length+1) (decode l) := by
  let l := track (βset h x) i
  obtain ⟨a,p,e⟩ := decodeAll (track_ordered (βdesc v u) i b)
  change (decode l).length≤l.length at p
  change βset l.length (decode l)=l at e
  apply ordered_eq (track_ordered (βdesc v (by omega : x.length≤h+10)) i b)
    (βdesc a (by omega : (decode l).length≤l.length+1))
  intro t
  rw [track_iff b,βextend u,βextend p,e]
  constructor
  · rintro (w|⟨y,m,w⟩)
    · left;omega
    · by_cases z : t=0
      · left;omega
      · refine .inr ⟨t-1, (track_iff b).mpr ?_, by omega⟩
        rwa [show (t-1)*10+i=y by omega]
  · rintro (w|⟨y,m,w⟩)
    · left;omega
    · exact .inr ⟨y*10+i,(track_iff b).mp m,by omega⟩

theorem componentsExtend {x : Shape} {h : Nat} (v : IsPart x) (u : x.length≤h) :
    components (βset (h+10) x)=components (βset h x) := by
  apply List.map_congr_left
  intro i m
  have b := List.mem_range.mp m
  obtain ⟨g,p,_⟩ := decodeAll (track_ordered (βdesc v u) i b)
  rw [trackExtend v u i b,decode_β g (by omega)]

theorem shrinkExtend {x : Shape} {h : Nat} (v : IsPart x) (u : x.length≤h) :
    shrink (h+10) x=shrink h x := by
  obtain ⟨a,t,p⟩ := reduction v u
  have f : (shrink h x).length≤h+10 := by omega
  have c : Collapse (βset (h+10) x) (βset (h+10) (shrink h x)) := by
    intro i b
    obtain ⟨_,e,_⟩ := decodeAll (track_ordered (βdesc v u) i b)
    rw [trackExtend a t i b,trackExtend v u i b,p i b,lenBase,decode_zero,βlen (by omega)]
    rfl
  rw [shrink,collapse_unique (βdesc a f) c,decode_β a f]

theorem padding_independent {x : Shape} {h : Nat} (v : IsPart x) (u : x.length≤h) (k : Nat) :
    split10 (h+10*k) x = split10 h x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have t : x.length≤h+10*k := by omega
    unfold split10 at *
    rw [componentsExtend v t,shrinkExtend v t,ih]

#print axioms padding_independent
end OPAC.Core
