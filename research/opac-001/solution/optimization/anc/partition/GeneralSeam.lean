import Jumps

/-! Both half paths and the closing edge for arbitrary odd period. -/
namespace OPAC.Jumps
def trail (x : Int) : List Int → List Int
  | [] => []
  | y::ys => (y-x)::trail y ys

def finish (x : Int) : List Int → Int
  | [] => x
  | y::ys => finish y ys

def between (x : Int) (xs : List Int) (e : Int) :=
  List.zipWith (fun a b => b-a) (x::xs) (xs++[e])

theorem shift (x y : Int) (xs : List Int) (e : Int) :
    between x (y::xs) e = (y-x)::between y xs e := rfl

theorem joined (x : Int) (xs ys : List Int) (e : Int) :
    between x (xs++ys) e = trail x xs ++ between (finish x xs) ys e := by
  induction xs generalizing x with
  | nil => rfl
  | cons y xs ih => rw [List.cons_append,shift,ih];rfl

theorem totals (x : Int) (xs : List Int) :
    (trail x xs).sum = finish x xs-x ∧ (trail x xs).length=xs.length := by
  induction xs generalizing x with
  | nil => simp [trail,finish]
  | cons y xs ih => simp [trail,finish,(ih y).2];have := (ih y).1;omega

theorem reflectBack (x y : Int) (ys : List Int) :
    between x (ys.reverse.map (fun t => -t)) (-y) =
    (-finish y ys-x)::(trail y ys).reverse := by
  induction ys generalizing y with
  | nil => rfl
  | cons z ys ih =>
    let l := ys.reverse.map (fun t => -t)
    have w : between x (l++[-z]) (-y) = between x l (-z) ++ [z-y] := by
      rw [joined,←List.append_nil l] -- align the second path
      simp only [List.append_nil]
      have q := joined x l [] (-z)
      rw [List.append_nil] at q
      rw [q,List.append_assoc]
      change _ ++ [_,-y - -z]=_ ++ [_,z-y]
      rw [show -y - -z=z-y by omega]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,trail,finish]
    rw [w,ih]
    rfl

theorem cyclicPath (x : Int) (xs ys : List Int) :
    cyclic (x::(xs ++ ys.reverse.map (fun t => -t))) =
    trail x xs ++ (-finish (-x) ys-finish x xs)::(trail (-x) ys).reverse := by
  change between x _ x=_
  rw [joined]
  have e := reflectBack (finish x xs) (-x) ys
  rw [Int.neg_neg] at e
  rw [e]

theorem closing (p x : Int) (xs ys : List Int)
    (len : (xs.length:Int)+ys.length=p-1) (hp : 1<p)
    (a : valid p (trail x xs)) (b : valid p (trail (-x) ys)) :
    -finish (-x) ys-finish x xs =
    1-p+p*(drops p (trail x xs)+drops p (trail (-x) ys)) := by
  have e := accounting _ _ hp a
  have g := accounting _ _ hp b
  obtain ⟨q,r⟩ := totals x xs
  obtain ⟨s,t⟩ := totals (-x) ys
  rw [Int.mul_add]
  omega

theorem reflectedTest (p x : Int) (xs ys : List Int)
    (len : (xs.length:Int)+ys.length=p-1) (hp : 1<p) :
    valid p (cyclic (x::(xs ++ ys.reverse.map (fun t => -t)))) ↔
      valid p (trail x xs) ∧ valid p (trail (-x) ys) ∧
      drops p (trail x xs)+drops p (trail (-x) ys)≤1 := by
  rw [cyclicPath]
  let l := trail x xs ++ trail (-x) ys
  have e : -l.sum= -finish (-x) ys-finish x xs := by
    simp only [l,List.sum_append,(totals x xs).1,(totals (-x) ys).1];omega
  have g : (l.length:Int)=p-1 := by
    simp [l,(totals x xs).2,(totals (-x) ys).2,len]
  have q : drops p l=drops p (trail x xs)+drops p (trail (-x) ys) := by
    simp [drops,l]
  have k : valid p (trail x xs ++ (-finish (-x) ys-finish x xs)::(trail (-x) ys).reverse) ↔
      valid p l ∧ allowed p (-l.sum) := by
    simp only [valid,l,List.mem_append,List.mem_cons,List.mem_reverse] at *
    grind
  rw [k,and_congr_right (seam p l hp g),q]
  simp only [valid,l,List.mem_append];grind

theorem fixedTest (p : Int) (xs : List Int) (len : 2*(xs.length:Int)=p-1) (hp : 1<p)
    (v : valid p (cyclic (0::(xs ++ xs.reverse.map (fun t => -t))))) :
    drops p (trail 0 xs)=0 := by
  obtain ⟨_,_,a⟩ := (reflectedTest p 0 xs xs (by omega) hp).mp v
  rw [Int.neg_zero] at a
  have z (l : List Int) : 0≤drops p l := by
    induction l with
    | nil => simp [drops]
    | cons d l ih => simp only [drops,List.map_cons,List.sum_cons,drop] at ih ⊢;split <;> omega
  have := z (trail 0 xs)
  omega

#print axioms reflectedTest
#print axioms fixedTest
end OPAC.Jumps
