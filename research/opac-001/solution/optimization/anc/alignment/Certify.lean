import Counts
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm
theorem revRow (B : Int → Int) (s : Nat) (sy : ∀ i, B (-i)=B i) (i : Int) :
    (rowsFor B s i).map mirror=rowsFor B s (-i) := by
  have d (j : Int) : defect B s (-j)=defect B s j := by simp [defect,sy]
  have c : rest B s (-i)=rest B s i := by
    rw [rest,rest,sy,d,show -i-1= -(i+1) by omega,show -i+1= -(i-1) by omega,d,d];omega
  simp [rowsFor,plan,mirror,c,d]

theorem revSpan (n : Nat) : ((span n).map Neg.neg).Perm (span n) := by
  apply (List.perm_ext_iff_of_nodup (ndmap (ndSpan n) (by intro x y h;omega)) (ndSpan n)).mpr
  intro i
  simp only [List.mem_map,spanMem]
  constructor
  · rintro ⟨j,u,v⟩;omega
  · intro a;exact ⟨-i,by omega,by omega⟩

theorem symmetric (B : Int → Int) (s n : Nat) (sy : ∀ i, B (-i)=B i) :
    (((span n).flatMap (rowsFor B s)).map mirror).Perm ((span n).flatMap (rowsFor B s)) := by
  have a := List.Perm.flatMap_right (rowsFor B s) (revSpan n)
  simpa only [List.map_flatMap,List.flatMap_map,Function.comp_def,revRow B s sy] using a

theorem zeroValue (h : Nat) (hp : 0<h) (b : Block) (p : proper b) : zero h b=b.fixed := by
  by_cases x : b.i=0
  · have u : includes h b 0 := by unfold includes;dsimp only;split <;> omega
    have w := unchanged h hp b 0 u
    simp [zero,capacity,w]
  · simp [zero,capacity,p.2.1 x]

theorem certify {a : List Nat} {n h : Nat} {B : Int → Int} {X : Type} (A : World X) (hp : 0<h)
    (f : limit B n) (e : mass a=expand h 1 B) (x : A.n=mass a) (u : A.s=get a 0)
    (v : Test B A.s) : Certified a n h := by
  have t := rowsProper A f e x u v
  have sy := centerSymm A h 1 (by decide) ⟨n,f⟩ (x.trans e)
  have properRow (i : Int) : ∀ b∈rowsFor B (get a 0) i, proper b := by
    have z := (t i).1;rw [planned f e] at z;exact z
  have ok : ∀ b∈(deck a n h).1, proper b := by
    rw [listed f e]
    intro b m
    obtain ⟨i,_,g⟩ := List.mem_flatMap.mp m
    exact properRow i b g
  refine ⟨ok,?_,?_,correctTotals hp f e (by rw [←u];exact v)⟩
  · rw [listed f e];exact symmetric B _ _ sy
  · rw [List.map_congr_left (g:=Block.fixed) (fun b m => zeroValue h hp b (ok b m)),listed f e]
    apply Int.ofNat_inj.mp
    rw [totalFlat,onePoint (ndSpan _) (show (0:Int)∈span (n+1) from spanMem.mpr (by omega))]
    · have q := (t 0).2
      rw [planned f e,ite_eq_left rfl] at q
      exact congrArg Int.ofNat q
    · intro i _ g
      have q := (t i).2
      rw [planned f e,ite_eq_right g] at q
      exact congrArg Int.ofNat q
#print axioms certify
end OPAC.Engine
