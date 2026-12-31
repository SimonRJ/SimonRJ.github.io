import DissectSeries
namespace OPAC.Dissect
noncomputable section
open Classical
set_option maxHeartbeats 0
set_option maxRecDepth 50000
variable {X Y : Type}

theorem swapTotal (l : List X) (k : List Y) (f : X → Y → Int) :
    total l (fun x => total k (f x)) = total k (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil =>
    have z (ls : List Y) : (ls.map (fun _ => (0:Int))).sum = 0 := by
      induction ls with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih];rfl
    simp [total,z]
  | cons x l ih =>
    have add (a b : Y → Int) : total k (fun z => a z+b z)=total k a+total k b := by
      simpa using linear 1 1 a b k
    have step (a : X → Int) : total (x::l) a=a x+total l a := by simp [total]
    simp only [step,ih,add]

theorem zeroTotal (l : List X) (f : X → Int) (h : ∀ x ∈ l, f x=0) :
    total l f = 0 := by
  rw [totalBy l (g:=fun _ => 0) h];induction l <;> simp_all [total]

theorem oneTotal [DecidableEq X] (l : List X) (x : X) (h : x∈l) (d : l.Nodup)
    (w : X → Int) :
    total l (fun a => if a=x then w a else 0)=w x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have z := List.nodup_cons.mp d
    by_cases ax : a=x
    · subst a
      have g := zeroTotal l (fun a => if a=x then w a else 0) (by
        intro y hy;split <;> grind)
      simp only [total,List.map_cons,List.sum_cons,ite_true] at *
      omega
    · have hx := (List.mem_cons.mp h).resolve_left (Ne.symm ax)
      specialize ih hx z.2
      simp [total,ax] at ih ⊢;exact ih

theorem onePower (N a b x y : Int) (ha : 0≤a) (hb : 0≤b) :
    total (List.range (N.toNat+1)) (fun i => atN i a x * atN (N-i) b y) =
       atN N (a+b) (x*y) := by
  by_cases h : a+b=N
  · have e : a.toNat ∈ List.range (N.toNat+1) := List.mem_range.mpr (by omega)
    rw [totalBy _ (g:=fun i => if i=a.toNat then x*y else 0) (by
      intro i _;unfold atN;(repeat' split) <;> first | omega | simp_all)]
    have o := oneTotal _ _ e List.nodup_range (fun _ => x*y)
    rw [o,atN,ite_eq_left h]
  · rw [show atN N (a+b) (x*y)=0 by simp [atN,h]]
    apply zeroTotal
    intro i _
    unfold atN;(repeat' split) <;> first | omega | simp_all

theorem evalGen (P : X → Prop) (w s : X → Int) (N : Int)
    (l : List X) (d : l.Nodup) (mem : ∀ x, x∈l → P x)
    (cover : ∀ x, P x → w x=N → x∈l) :
    gen P w s N = total l (fun x => atN N (w x) (s x)) := by
  unfold gen
  rw [←evaluate _ l d (by
    intro x hx;apply cover <;> simp only [atN] at hx <;> grind)]
  apply totalBy
  intro x hx;rw [ite_eq_left (mem x hx)]

theorem crossND (l : List X) (k : List Y) (d : l.Nodup) (h : k.Nodup) :
    (l.flatMap (fun x => k.map (Prod.mk x))).Nodup := by
  refine ndFlat _ _ d ?_ ?_
  · intro x;exact List.Pairwise.map _ (fun a b ne eq => ne (congrArg Prod.snd eq)) h
  · rintro a b ⟨x,y⟩;simp;grind

theorem totalCross (l : List X) (k : List Y) (f : X × Y → Int) :
    total (l.flatMap (fun x => k.map (Prod.mk x))) f =
    total l (fun x => total k (fun y => f (x,y))) := by
  rw [totalFlat]
  simp [total,Function.comp_def]

theorem genConv (P : X → Prop) (Q : Y → Prop) (w s : X → Int) (v t : Y → Int)
    (hx : properS P w) (hy : properS Q v) :
    conv (gen P w s) (gen Q v t) =
    gen (fun a : X × Y => P a.1 ∧ Q a.2) (fun a => w a.1+v a.2)
      (fun a => s a.1*t a.2) := by
  funext N
  let l := enum (hx.2 N.toNat)
  let k := enum (hy.2 N.toNat)
  have ld : l.Nodup := Pick.noRepeat _
  have kd : k.Nodup := Pick.noRepeat _
  have lm x : x∈l ↔ P x ∧ w x≤N.toNat := enumMem _ _
  have km y : y∈k ↔ Q y ∧ v y≤N.toNat := enumMem _ _
  rw [conv,evalGen _ _ _ N _ (crossND l k ld kd)]
  · rw [totalCross]
    let g (i : Nat) (x : X) (y : Y) := atN i (w x) (s x)*atN (N-i) (v y) (t y)
    have a (i : Nat) (hi : i ∈ List.range (N.toNat+1)) :
        gen P w s i * gen Q v t (N-i)= total l (fun x => total k (g i x)) := by
      have u := List.mem_range.mp hi
      rw [evalGen _ _ _ _ l ld (fun x h => ((lm _).mp h).1) (by
        intro x hx hw;rw [lm];exact ⟨hx,by omega⟩)]
      rw [evalGen _ _ _ _ k kd (fun x h => ((km _).mp h).1) (by
        intro x hx hw;rw [km];exact ⟨hx,by omega⟩)]
      unfold g
      simp only [totalMult]
      rw [Int.mul_comm,←totalMult]
      apply totalBy;intros;grind
    rw [totalBy _ a,swapTotal]
    apply totalBy
    intro x he
    rw [swapTotal]
    apply totalBy
    intro y hy'
    exact onePower _ _ _ _ _ (hx.1 x ((lm _).mp he).1) (hy.1 y ((km _).mp hy').1)
  · rintro ⟨x,y⟩;simp [lm,km];grind
  · rintro ⟨x,y⟩ ⟨a,b⟩ eq
    have z := hx.1 x a;have u := hy.1 y b
    simp [lm,km];grind

theorem jacAsGen (p r : Int) :
    jacobi p r = gen (fun _ : Int => True) (jWeight p r) sigma := by
  funext N;simp [jacobi,gen,jWeight];rfl

theorem jProper (p r : Int) (h : 0<r ∧ 2*r<p) :
    properS (fun _ : Int => True) (jWeight p r) := by
  have bound (a : Int) : Lattice.T a ≤ jWeight p r a := by
    have z : 0≤Lattice.T a+a := by
      have w := (triangleBounds a).1;have := (triangleBounds (-a)).1;unfold Lattice.T at *;grind
    exact mockBound p r h (Lattice.T a) a (triangleBounds a).1 (by omega)
  constructor
  · exact fun a _ => Int.le_trans (triangleBounds a).1 (bound a)
  · intro N;refine ⟨box (N.natAbs+2),?_⟩
    rintro a ⟨_,ha⟩
    have t := triangleBounds a;have v := bound a
    exact boxSpec (by omega) (by omega)
