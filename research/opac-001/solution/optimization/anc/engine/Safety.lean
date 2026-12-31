import Deck
namespace OPAC.Engine
def mirror (b : Block) := { b with i := -b.i }
def includes (h : Nat) (b : Block) (w : Int) :=
  let d := w-b.i
  let t := (h:Int)
  if b.bent then d= -t-1 ∨ (-t<d ∧ d<t) ∨ d=t+1 else -t≤d ∧ d≤t

theorem hits (h : Nat) (b : Block) (w : Int) : includes h b (atWeight h b w) := by
  have t := Int.emod_lt_of_pos (w-b.i+h) (show 0<2*(h:Int)+1 by omega)
  have u := Int.emod_nonneg (w-b.i+h) (show 2*(h:Int)+1≠0 by omega)
  cases e : b.bent <;> simp [includes,atWeight,e]
  · omega
  · split <;> try omega

theorem unchanged (h : Nat) (hp : 0<h) (b : Block) (w : Int) (v : includes h b w) :
    atWeight h b w=w := by
  have mid (u : -(h:Int)≤w-b.i) (t : w-b.i≤h) :
      (w-b.i+h)%(2*(h:Int)+1)=w-b.i+h := Int.emod_eq_of_lt (by omega) (by omega)
  cases e : b.bent
  · simp [includes,e] at v
    simp [atWeight,e,mid v.1 v.2];omega
  · simp [includes,e] at v
    rcases v with a|⟨a,c⟩|a
    · have x : (w-b.i+h)%(2*(h:Int)+1)=2*(h:Int) := by
        rw [show w-b.i+h=2*(h:Int)+(-1)*(2*(h:Int)+1) by omega,Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      simp [atWeight,e,x];split <;> omega
    · simp [atWeight,e,mid (by omega) (by omega)]
      split <;> try omega
    · simp [atWeight,e,show w-b.i+h=2*(h:Int)+1 by omega];omega

theorem reflected (h : Nat) (b : Block) (w : Int) (v : includes h b w) :
    includes h (mirror b) (-w) := by
  cases e : b.bent <;> simp [includes,mirror,e] at * <;> omega

def volume (h : Nat) (k : Key) (l : List Block) := (l.map (capacity h k)).sum
theorem found (h : Nat) (k : Key) (l : List Block) (j : Nat) (u : j<volume h k l) :
    ∃ b ∈ l, ∃ t, (findBlock h k l j).1=some (b,t) ∧ t<capacity h k b := by
  induction l generalizing j with
  | nil => simp [volume] at u
  | cons b l ih =>
    simp only [volume,List.map_cons,List.sum_cons] at u
    rw [findBlock];dsimp only;split
    · exact ⟨b,by simp,j,rfl,by assumption⟩
    · obtain ⟨c,z,t,e,m⟩ := ih (j-capacity h k b) (by unfold volume;omega)
      exact ⟨c,by simp [z],t,e,m⟩

theorem inserted (h : Nat) (k : Key) (l : List Block) (b : Block) (j : Nat)
    (u : b∈l) (v : j<capacity h k b) :
    (offsetOf h k b.i b.bent l).1+j<volume h k l := by
  induction l with
  | nil => simp at u
  | cons c l ih =>
    rw [offsetOf]
    simp only [volume,List.map_cons,List.sum_cons]
    by_cases a : b=c
    · subst c;simp;omega
    have q := ih (by simpa [a] using u)
    unfold volume at q
    split <;> dsimp only <;> omega

def proper (b : Block) := b.fixed ≤ b.count ∧ (b.i≠0 → b.fixed=0) ∧
  (b.i=0 → (b.count-b.fixed)%2=0)
def closed (l : List Block) := ∀ b∈l, proper b ∧ mirror b∈l

theorem room (h : Nat) (k : Key) (b : Block) (j : Nat)
    (f : proper b) (v : j<capacity h k b) :
    (if k.w=0 ∧ k.paired ∧ b.i=0 then b.fixed+2*j else j)<b.count := by
  unfold capacity at v
  unfold proper at f
  split <;> (repeat' split at v) <;> simp_all <;> omega

def legalKey (k : Key) := k.paired=true → k.w=0
theorem targetRoom (h : Nat) (hp : 0<h) (b : Block) (w : Int) (a : Nat)
    (f : proper b) (v : a<b.count) (g : includes h b w) :
    let t := canonical b w a
    legalKey t.1 ∧ ∃ c, (c=b ∨ c=mirror b) ∧ c.i=t.2.2.1 ∧ c.bent=b.bent ∧
      t.2.2.2<capacity h t.1 c := by
  have r := unchanged h hp b w g
  have u := unchanged h hp (mirror b) (-w) (reflected h b w g)
  by_cases l : w<0
  · have z : w≠0 := by omega
    have p : w.natAbs≠0 := by omega
    have m : (w.natAbs:Int)= -w := by omega
    simp only [canonical,l,true_or,decide_true,↓reduceIte]
    refine ⟨by simp [legalKey,z],mirror b,Or.inr rfl,rfl,rfl,?_⟩
    simp [capacity,z,m,u,p,mirror] at *
    unfold proper at f
    split <;> try omega
    split <;> omega
  by_cases z : w=0
  · subst w
    simp only [Int.neg_zero] at u
    by_cases x : b.i<0
    · have d : b.i≠0 := by omega
      have e : 0<(mirror b).i := by simp [mirror,x]
      simp only [canonical,x,true_or]
      refine ⟨by simp [legalKey],mirror b,Or.inr rfl,rfl,rfl,?_⟩
      simp [capacity,u,d,e,show -(b.i)≠0 by omega,show (mirror b).count=b.count by rfl,v]
    by_cases y : b.i=0
    · have p := f.2.2 y
      have q := f.1
      by_cases d : a<b.fixed
      · simp [canonical,y,show ¬b.fixed≤a by omega]
        exact ⟨by simp [legalKey],Or.inl (by simp [capacity,r,d])⟩
      by_cases o : (a-b.fixed)%2=1
      · simp [canonical,y,o,show b.fixed≤a by omega,show b.fixed≤a-1 by omega]
        refine ⟨by simp [legalKey],Or.inl (?_)⟩
        simp [capacity,r,y];omega
      · simp [canonical,y,o,show b.fixed≤a by omega]
        refine ⟨by simp [legalKey],Or.inl (?_)⟩
        simp [capacity,r,y];omega
    · have d : b.i>0 := by omega
      simp [canonical,x,y]
      exact ⟨by simp [legalKey],Or.inl (by simp [capacity,r,d,v])⟩
  · have m : (w.natAbs:Int)=w := by omega
    have p : w.natAbs≠0 := by omega
    simp [canonical,l,z]
    exact ⟨by simp [legalKey],Or.inl (by simp [capacity,m,p,r,v])⟩

theorem safeMove (h : Nat) (hp : 0<h) (l : List Block) (hl : closed l)
    (f : Bool) (x : Place) (a : x.idx<volume h x.key l) :
    ∃ y, (move h l f x).1=some y ∧ legalKey y.key ∧ y.idx<volume h y.key l := by
  obtain ⟨b,v,j,e,t⟩ := found _ _ _ _ a
  obtain ⟨g,r⟩ := hl b v
  have u := room _ _ _ _ g t
  have d := targetRoom h hp b _ _ g u (hits h b ((x.key.w:Int)+(if f != x.rev then 1 else -1)))
  let z := target h f x b j
  change legalKey z.1 ∧ ∃ c, (c=b ∨ c=mirror b) ∧ c.i=z.2.2.1 ∧ c.bent=b.bent ∧
      z.2.2.2<capacity h z.1 c at d
  obtain ⟨k,c,w,m,p,q⟩ := d
  have j1 : c∈l := by rcases w with rfl|rfl <;> assumption
  have o := inserted h z.1 l c _ j1 q
  rw [m,p] at o
  refine ⟨(turn h l f x b j).1,?_,k,o⟩
  simp [move,e]
#print axioms safeMove
end OPAC.Engine
