import MirrorSlot
namespace OPAC.Engine
def tag (b : Block) := (b.i,b.bent)
def distinct (l : List Block) := (l.map tag).Nodup

theorem indexed (h : Nat) (k : Key) (l : List Block) (b : Block) (j : Nat) (d : distinct l)
    (u : b∈l) (v : j<capacity h k b) :
    (findBlock h k l ((offsetOf h k b.i b.bent l).1+j)).1=some (b,j) := by
  induction l with
  | nil => simp at u
  | cons c l ih =>
    obtain ⟨m,g⟩ := List.nodup_cons.mp (show (tag c::l.map tag).Nodup from d)
    rw [offsetOf]
    rcases List.mem_cons.mp u with rfl|t
    · simp [findBlock,v]
    · have p : ¬(b.i=c.i ∧ b.bent=c.bent) := by
        intro e;exact m (List.mem_map.mpr ⟨b,t,Prod.ext e.1 e.2⟩)
      rw [ite_eq_right p,findBlock]
      dsimp only
      rw [ite_eq_right (by omega),show capacity h k c+(offsetOf h k b.i b.bent l).1+j-capacity h k c=
          (offsetOf h k b.i b.bent l).1+j by omega]
      exact ih g t

theorem recoverIndex (h : Nat) (k : Key) (l : List Block) (b : Block) (i j : Nat)
    (d : distinct l) (e : (findBlock h k l i).1=some (b,j)) :
    (offsetOf h k b.i b.bent l).1+j=i := by
  induction l generalizing i with
  | nil => simp [findBlock] at e
  | cons c l ih =>
    obtain ⟨m,g⟩ := List.nodup_cons.mp (show (tag c::l.map tag).Nodup from d)
    rw [findBlock] at e
    dsimp only at e
    split at e
    · simp only [Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [offsetOf]
    · rename_i a
      have mem (z : List Block) (u : Nat) (p : (findBlock h k z u).1=some (b,j)) : b∈z := by
        clear ih m g d e
        induction z generalizing u with
        | nil => simp [findBlock] at p
        | cons y z ih =>
          rw [findBlock] at p;dsimp only at p;split at p
          · simp at p;simp [p.1]
          · exact List.mem_cons_of_mem _ (ih _ p)
      have p : ¬(b.i=c.i ∧ b.bent=c.bent) := by
        intro w;exact m (List.mem_map.mpr ⟨b,mem l _ e,Prod.ext w.1 w.2⟩)
      rw [offsetOf,ite_eq_right p]
      have w := ih _ g e
      dsimp only;omega

theorem distinctDeck (a : List Nat) (n h : Nat) : distinct (deck a n h).1 := by
  suffices ∀ l : List Nat, l.Nodup →
    distinct (l.flatMap (fun j : Nat => (make a n h ((j:Int)-n-1)).1)) by
    simpa [deck,List.flatMap_map,Function.comp_def] using this (List.range (2*n+3)) List.nodup_range
  intro l d
  induction l with
  | nil => simp [distinct]
  | cons i l ih =>
    obtain ⟨m,g⟩ := List.nodup_cons.mp d
    have q (b : Bool) : ((i:Int)-n-1,b) ∉
        (l.flatMap (fun j : Nat => (make a n h ((j:Int)-n-1)).1)).map tag := by
      intro e
      obtain ⟨c,u,z⟩ := List.mem_map.mp e
      obtain ⟨j,r,t⟩ := List.mem_flatMap.mp u
      have w : c.i=(j:Int)-n-1 := by
        simp only [make,List.mem_cons,List.not_mem_nil,or_false] at t
        rcases t with rfl|rfl <;> rfl
      have y : c.i=(i:Int)-n-1 := congrArg Prod.fst z
      exact m ((show j=i by omega) ▸ r)
    specialize ih g
    unfold distinct at *
    rw [List.flatMap_cons,List.map_append]
    change (((i:Int)-n-1,false)::((i:Int)-n-1,true)::_).Nodup
    simp [q,ih]
def serial (b : Block) (k : Key) (j : Nat) :=
  if k.w=0 ∧ k.paired ∧ b.i=0 then b.fixed+2*j else j

theorem nativeSide (b : Block) (w : Int) (a : Nat)
    (e : (canonical b w a).2.1=false) :
    let t := canonical b w a
    t.2.2.1=b.i ∧ (t.1.w:Int)=w ∧ serial b t.1 t.2.2.2=a := by
  have q : ¬(w<0 ∨ (w=0 ∧ (b.i<0 ∨ (b.i=0 ∧ b.fixed≤a ∧ (a-b.fixed)%2=1)))) := by
    simpa [canonical] using e
  simp [canonical,q,serial]
  (repeat' split) <;> omega

theorem fromNative (h : Nat) (l : List Block) (b : Block) (k : Key) (j : Nat)
    (p : proper b) (u : legalKey k) (v : j<capacity h k b) :
    position h l b k.w (serial b k j) =
    ⟨k,false,(offsetOf h k b.i b.bent l).1+j⟩ := by
  obtain ⟨w,q⟩ := k
  unfold legalKey at u;unfold capacity at v
  split at v
  · omega
  by_cases z : w=0
  · subst w
    cases q
    · simp at v
      have x : b.i=0 := by unfold proper at p;omega
      simp [position,canonical,serial,x,show ¬b.fixed≤j by omega]
    · simp at v
      by_cases t : b.i=0
      · simp [position,canonical,serial,t]
      · have y : 0<b.i := by split at v <;> omega
        simp [position,canonical,serial,t,show ¬b.i<0 by omega]
  · have f : q=false := by cases q <;> simp_all
    subst q;simp [position,canonical,serial,z,show ¬(w:Int)<0 by omega]

theorem present (h : Nat) (_hp : 0<h) (l : List Block) (d : distinct l) (c : closed l)
    (x : Place) (k : legalKey x.key) (u : norm x=x) (v : x.idx<volume h x.key l) :
    ∃ b∈l, ∃ a, a<b.count ∧ ∃ w, includes h b w ∧ position h l b w a=x := by
  obtain ⟨b,m,j,e,q⟩ := found _ _ _ _ v
  have o := recoverIndex h x.key l b x.idx j d e
  have t := (c b m).1
  have j1 := fromNative h l b x.key j t k q
  rw [o] at j1
  have i : includes h b x.key.w := by
    have y := hits h b x.key.w
    unfold capacity at q;split at q
    · omega
    · rename_i z;rw [Classical.not_not.mp z] at y;exact y
  have y := room _ _ _ _ t q
  cases r : x.rev
  · exact ⟨b,m,_,y,_,i,j1.trans (by rw [←r])⟩
  · refine ⟨mirror b,(c b m).2,mate b (serial b x.key j),(mateOk b _ t y).1,_,
      reflected h b _ i,?_⟩
    rw [reflPos,j1]
    change Place.mk x.key (orientKey x.key true) x.idx=x
    rw [←r];exact u
end OPAC.Engine
