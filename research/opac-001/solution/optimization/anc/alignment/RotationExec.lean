import SlotIndex
namespace OPAC.Engine
def advanceP (h : Nat) (l : List Block) (f : Bool) (z : Place) :=
  ((move h l f z).1.map norm).getD z
theorem reduceWeight (h : Nat) (b : Block) (w z : Int) (e : w%period h=z%period h) :
    atWeight h b w=atWeight h b z := by
  have t : (w-b.i+h)%period h=(z-b.i+h)%period h := by
    rw [Int.add_emod,Int.sub_emod,e,←Int.sub_emod,←Int.add_emod]
  unfold period at t
  simp only [atWeight,t]

theorem flipWeight (h : Nat) (hp : 0<h) (b : Block) (w : Int) :
    atWeight h (mirror b) (-w)= -atWeight h b w := by
  rw [reduceWeight _ _ _ _ (negCongr _ _ _ (congruent h b w).symm)]
  exact unchanged h hp _ _ (reflected h b _ (hits h b w))

theorem forwardSlot (h : Nat) (hp : 0<h) (l : List Block) (d : distinct l)
    (b : Block) (m : b∈l) (p : proper b) (w : Int) (g : includes h b w)
    (a : Nat) (v : a<b.count) (e : (position h l b w a).rev=false) (f s : Bool) :
    let z := position h l b w a
    let z' := position h l b (atWeight h b (w+deltaStep (f != s))) a
    advanceP h l f {z with rev:=s}=(if s then reflectP z' else z') := by
  let t := canonical b w a
  have r : t.2.1=false := e
  obtain ⟨i,u,y⟩ := nativeSide b w a r
  change t.2.2.1=b.i at i
  change (t.1.w:Int)=w at u
  change serial b t.1 t.2.2.2=a at y
  obtain ⟨_,c,j,z,k,q⟩ := targetRoom h hp b w a p v g
  change c.i=t.2.2.1 at z
  have eq : c=b := by
    rcases j with rfl|rfl
    · rfl
    · have x := z.trans i
      unfold mirror at x ⊢;dsimp only at x;rw [x]
  subst c
  have ix := indexed h t.1 l b t.2.2.2 d m q
  let x := position h l b w a
  have find : (findBlock h x.key l x.idx).1=some (b,t.2.2.2) := by
    change (findBlock h t.1 l ((offsetOf h t.1 t.2.2.1 b.bent l).1+t.2.2.2)).1=_
    rw [i];exact ix
  have eta : target h f {x with rev:=s} b t.2.2.2=canonical b (atWeight h b (w+deltaStep (f != s))) a := by
    change canonical b (atWeight h b ((t.1.w:Int)+deltaStep (f != s))) (serial b t.1 t.2.2.2)=_
    rw [u,y]
  change advanceP h l f {x with rev:=s}=_
  simp only [advanceP,move,find,Option.map_some,Option.getD_some,turn,eta]
  cases s
  · simp only [Bool.bne_false,Bool.false_eq_true,↓reduceIte];exact normalPos h l b (atWeight h b (w+deltaStep f)) a
  · simp [reflectP,norm,position]

theorem rotate (h : Nat) (hp : 0<h) (l : List Block) (d : distinct l) (c : closed l)
    (b : Block) (m : b∈l) (w : Int) (g : includes h b w)
    (a : Nat) (v : a<b.count) (f : Bool) :
    advanceP h l f (position h l b w a)=position h l b (atWeight h b (w+deltaStep f)) a := by
  obtain ⟨p,y⟩ := c b m
  cases e : (position h l b w a).rev
  · have j := forwardSlot h hp l d b m p w g a v e f false
    simpa only [show {position h l b w a with rev:=false}=position h l b w a by rw [←e],
      Bool.bne_false,Bool.false_eq_true,↓reduceIte] using j
  · have z : (position h l (mirror b) (-w) (mate b a)).rev=false := by
      rw [reflPos];simp [reflectP,e,orientKey]
    have j := forwardSlot h hp l d _ y (c _ y).1 _ (reflected h b w g) _ (mateOk _ _ p v).1 z f true
    have r : {position h l (mirror b) (-w) (mate b a) with rev:=true}=position h l b w a := by
      rw [reflPos];simp only [reflectP];rw [←e]
    dsimp only at j
    rw [r,show -w+deltaStep (f != true)= -(w+deltaStep f) by cases f <;> simp [deltaStep] <;> omega,
      flipWeight _ hp,reflPos,reflectTwice,normalPos] at j
    exact j
#print axioms rotate
end OPAC.Engine
