import Dyson
import Lower
namespace OPAC.Beads

-- Strict positive decreasing lists, in largest-first order.
def Strict : Shape → Prop
| [] => True
| x::xs => width xs < x ∧ Strict xs

theorem long {x : Shape} (s : Strict x) : x.length ≤ width x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨w,v⟩ := s
    have := ih v
    simp [width] at *
    omega

def holes : Nat → Shape → Shape
| 0,_ => []
| k+1,x => (x.length+k+1)::holes k (cut x)

def fromH : Shape → Shape
| [] => []
| b::bs => pad (b-bs.length-1) (fromH bs)

theorem holesSpec (k : Nat) (x : Shape) (h : Valid k x) :
    Strict (holes k x) ∧ (holes k x).length = k ∧
    width (holes k x) = x.length + k ∧ fromH (holes k x) = x := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => simp [Strict,holes,width,fromH]
    | cons a l => simp [Valid] at h; omega
  | succ k ih =>
    obtain ⟨v,l,_,i⟩ := cutSpec h
    obtain ⟨s,len,w,t⟩ := ih (cut x) v
    rw [holes,Strict,List.length_cons,fromH,len,w,t]
    exact ⟨⟨by omega,s⟩,rfl,by simp [width,Nat.add_assoc],by rw [show x.length+k+1-k-1=x.length by omega];exact i⟩

theorem fromHSpec (b : Shape) (s : Strict b) :
    Valid b.length (fromH b) ∧ (fromH b).length + b.length = width b ∧
    holes b.length (fromH b) = b := by
  induction b with
  | nil => simp [Valid,fromH,width,holes]
  | cons a b ih =>
    obtain ⟨ha,sb⟩ := s
    obtain ⟨v,len,g⟩ := ih sb
    obtain ⟨h,j,t⟩ := padSpec v (n:=a-b.length-1) (by omega)
    rw [fromH,List.length_cons,holes,j,t,g]
    refine ⟨h,?_,?_⟩
    · change _ = a; omega
    · rw [show a-b.length-1+b.length+1=a by omega]

theorem triNext (t : Int) : tri (t+1) = tri t + t := by
  have e : (t+1)*(t+1-1)=t*(t-1)+2*t := by grind
  rw [productEven,productEven] at e
  omega

theorem holesEnergy (k : Nat) (x : Shape) (h : Valid k x) :
    ((holes k x).sum:Int) = x.sum + tri (-(k:Int)) := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => decide
    | cons a l => simp [Valid] at h; omega
  | succ k ih =>
    obtain ⟨v,_,e,_⟩ := cutSpec h
    have eq := triNext (-(k:Int)-1)
    rw [show -(k:Int)-1+1= -k by omega] at eq
    rw [holes,List.sum_cons,Int.natCast_add,ih _ v]
    rw [show -((k+1:Nat):Int) = -k-1 by omega]
    omega

-- Nonnegative bead positions are stored increased by one.
def insert (a : Nat) (x : Shape) := if a=0 then x else a::x

def read (b : Shape) : Shape → Shape
| [] => fromH b
| a::as' => insert (a+b.length-as'.length-1) (read b as')

def code : Nat → Int → Shape → Shape × Shape
| 0,t,x => ([], holes (-t).toNat x)
| k+1,t,x =>
  if 0 < (width x:Int)+t then
    let p := code k (t-1) x.tail
    (((width x:Int)+t).toNat :: p.1,p.2)
  else ([],holes (-t).toNat x)

def level (t : Int) (x : Shape) := ((width x:Int)+t).toNat

theorem readSpec (a b : Shape) (sa : Strict a) (sb : Strict b) :
    IsPart (read b a) ∧ level ((a.length:Int)-b.length) (read b a) = width a ∧
    ∀ k, width a ≤ k → code k ((a.length:Int)-b.length) (read b a) = (a,b) := by
  induction a with
  | nil =>
    obtain ⟨v,_,h⟩ := fromHSpec b sb
    have w := (cap v).2
    have z : (width (fromH b):Int) + ((([]:Shape).length:Int)-b.length) ≤ 0 := by simp;omega
    rw [read]
    refine ⟨(cap v).1,by simp [level,width] at *; omega,?_⟩
    intro k _
    cases k <;> simp [code,h]
    omega
  | cons a l ih =>
    obtain ⟨lt,sl⟩ := sa
    obtain ⟨v,w,back⟩ := ih sl
    unfold level at w
    have := long sl
    let z := a+b.length-l.length-1
    have wz : width (read b l) ≤ z := by unfold z;omega
    have vz := mono (xs:=read b l) v wz
    have post : IsPart (insert z (read b l)) ∧ width (insert z (read b l)) = z ∧
        (insert z (read b l)).tail = read b l := by
      by_cases e : z=0
      · have empty : read b l = [] := by
          cases hh : read b l with
          | nil => rfl
          | cons x xs => rw [hh,e] at vz; simp [Valid] at vz;omega
        simp [insert,e,empty,IsPart,width,Valid]
      · simp only [insert,ite_eq_right e]
        exact ⟨⟨by omega,Nat.le_refl _,vz⟩,rfl,rfl⟩
    rw [read]
    obtain ⟨vp,wp,tp⟩ := post
    change IsPart (insert z _) ∧ _
    have ea : (width (insert z (read b l)):Int) + ((↑(a::l).length:Int)-b.length) = a := by
      rw [wp,List.length_cons];unfold z;omega
    refine ⟨vp,?_,?_⟩
    · change ((width (insert z (read b l)):Int) + _).toNat = a
      rw [ea];simp
    intro k hk
    change a ≤ k at hk
    cases k with
    | zero => omega
    | succ k =>
      change code (k+1) _ (insert z _) = _
      rw [code,ea,ite_eq_left (by omega)]
      simp only [tp,show ((↑(a::l).length:Int)-b.length)-1=(l.length:Int)-b.length by
        rw [List.length_cons];omega,back k (by omega)]
      simp

structure Coded (t : Int) (x a b : Shape) : Prop where
  s : Strict a
  h : Strict b
  charge : (a.length:Int)-b.length=t
  top : width a = level t x
  back : read b a = x
  weight : (a.sum:Int)-a.length+b.sum = x.sum+tri t

theorem base (t : Int) (x : Shape) (v : IsPart x) (h : (width x:Int)+t ≤ 0) :
    Coded t x [] (holes (-t).toNat x) := by
  have g := mono (xs:=x) v (show width x ≤ (-t).toNat by omega)
  obtain ⟨s,l,_,r⟩ := holesSpec _ _ g
  refine ⟨trivial,s,by rw [List.length_nil,l];omega,?_,r,?_⟩
  · unfold level;change 0 = _;omega
  · have e := holesEnergy _ _ g
    rw [show -(((-t).toNat):Int)=t by omega] at e
    simp [e]

theorem codeSpec (k : Nat) (t : Int) (x : Shape) (v : IsPart x)
    (h : level t x ≤ k) : Coded t x (code k t x).1 (code k t x).2 := by
  induction k generalizing t x with
  | zero => unfold level at h; exact base t x v (by omega)
  | succ k ih =>
    rw [code]
    split
    · rename_i pos
      have vt : Valid (width x) x.tail := by
        cases x with
        | nil => trivial
        | cons a l => exact v.2.2
      obtain ⟨v',w'⟩ := cap vt
      have lt : level (t-1) x.tail < level t x := by unfold level;omega
      obtain ⟨sa,sb,c,top,bk,wei⟩ := ih (t-1) x.tail v' (by omega)
      let a := (code k (t-1) x.tail).1
      let b := (code k (t-1) x.tail).2
      change Coded t x (level t x :: a) b
      change (a.length:Int)-b.length=t-1 at c
      have le : (level t x:Int) = (width x:Int)+t := by unfold level;omega
      refine ⟨⟨lt_of_eq_of_lt top lt,sa⟩,sb,by rw [List.length_cons];omega,rfl,?_,?_⟩
      · rw [read,show level t x+b.length-a.length-1=width x by omega]
        change insert (width x) (read b a) = x
        change read b a = _ at bk
        rw [bk]
        cases x with
        | nil => rfl
        | cons z l =>
          have hz : z≠0 := Nat.ne_of_gt v.1
          simp [insert,width,hz]
      · change (a.sum:Int)-a.length+b.sum = _ at wei
        have ex : x.sum=width x+x.tail.sum := by cases x <;> simp [width]
        have e := triNext (t-1)
        rw [show t-1+1=t by omega] at e
        rw [List.sum_cons,List.length_cons];omega
    · exact base _ _ v (by omega)

def encode (t : Int) (x : Shape) := code (level t x) t x

theorem forward (t : Int) (x : Shape) (v : IsPart x) :
    Coded t x (encode t x).1 (encode t x).2 := codeSpec _ _ _ v (Nat.le_refl _)

theorem backward (a b : Shape) (sa : Strict a) (sb : Strict b) :
    IsPart (read b a) ∧ encode ((a.length:Int)-b.length) (read b a)=(a,b) := by
  obtain ⟨v,w,t⟩ := readSpec a b sa sb
  exact ⟨v,t _ (by omega)⟩
#print axioms forward
#print axioms backward
end OPAC.Beads
