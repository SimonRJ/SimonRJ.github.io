import Ceiling
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}

def deep (p d : Int) := max 0 (-((d-1)/p)-1)
theorem exactJump (hp : 3≤p) (d : Int) (r : d%p=1%p) :
    p*max d 0 = p-1+d+p*(p-1)*up p d+p*deep p d := by
  have e := Int.emod_add_mul_ediv (d-1) p
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp r] at e
  unfold up deep
  by_cases a : 0≤(d-1)/p
  · have := Int.mul_nonneg (by omega : 0≤p) a
    rw [Int.max_eq_left (by omega : 0≤d),Int.max_eq_left a,Int.max_eq_left (by omega)]
    grind
  · have := Int.mul_le_mul_of_nonneg_left (show (d-1)/p ≤ -1 by omega) (show 0≤p by omega)
    rw [Int.mul_neg,Int.mul_one] at this
    rw [Int.max_eq_right (by omega : d≤0),Int.max_eq_right (by omega : (d-1)/p≤0),Int.max_eq_right (by omega)]
    grind

theorem exactWord (hp : 3≤p) (o : Cycle p) :
    total o=2*(p-1)*(1+excess o)+2*Fibre.total (cyclic o.xs) (deep p) := by
  have aux (l : List Int) (r : Moves p 1 l) :
      p*positive l=(p-1)*(l.length:Int)+l.sum+p*(p-1)*Variation.A p l+
        p*Fibre.total l (deep p) := by
    induction l with
    | nil => simp [positive,Variation.A]
    | cons d ds ih =>
      have a := exactJump hp d (r _ (by simp))
      have b := ih (fun x m => r x (List.mem_cons_of_mem _ m))
      simp only [positive,Variation.A,List.map_cons,List.sum_cons,List.length_cons,
        Int.natCast_add,Int.natCast_one,Fibre.step] at b ⊢
      grind
  have a := aux _ o.step
  rw [(countCycle _).1,(countCycle _).2,o.len] at a
  have b := twice (cyclic o.xs)
  rw [(countCycle _).1] at b
  unfold total excess
  apply Int.eq_of_mul_eq_mul_left (by omega : p≠0)
  grind

theorem edgeExact (hp : 3≤p) (h : Int) (o : Cycle p) (a b : Int)
    (mb : b∈o.xs) (st : (b-a)%p=1%p) (N : Nat)
    (large : ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N) :
    Fibre.total (span N) (pay hp h o a) = up p (b-a) ∨ a∉o.xs := by
  by_cases ma : a∈o.xs
  · left
    apply Int.le_antisymm (edgeBound hp h o a b mb st _ (ndSpan N))
    let P := fun i => q hp h i o<0 ∧ rep hp o (i+h)=a
    have size (k : List Int) : Fibre.total k (pay hp h o a)=((k.filter (fun i => decide (P i))).length:Int) := by
      change Fibre.total k (fun i => ind (P i))=_
      induction k with
      | nil => simp [Fibre.total]
      | cons i k ih =>
        by_cases e : P i <;> simp [Fibre.total,List.filter,ind,e] at * <;> omega
    let m := (up p (b-a)).toNat
    let g := fun j : Nat => a+((j:Int)+1)*p-h
    have nd : ((List.range m).map g).Nodup := by
      apply ndmap List.nodup_range
      intro x y e
      unfold g at e
      have := Int.eq_of_mul_eq_mul_right (by omega : p≠0)
        (show ((x:Int)+1)*p=((y:Int)+1)*p by omega)
      omega
    have sub : (List.range m).map g ⊆ (span N).filter (fun i => decide (P i)) := by
      intro i hi
      obtain ⟨j,r,rfl⟩ := List.mem_map.mp hi
      have u := List.mem_range.mp r
      unfold m up at u
      have y := (Int.le_ediv_iff_mul_le (by omega : 0<p)).mp
        (show (j:Int)+1≤(b-a-1)/p by omega)
      have z := Int.mul_pos (show 0<(j:Int)+1 by omega) (by omega : 0<p)
      have t : (g j+h)%p=a%p := by unfold g;rw [Int.sub_add_cancel,Int.add_mul_emod_self_right]
      have v : b%p=(g j+h+1)%p := by
        calc
          _ = (a+(b-a))%p := by rw [show a+(b-a)=b by omega]
          _ = _ := by rw [Int.add_emod,st,←t,←Int.add_emod]
      apply List.mem_filter.mpr
      refine ⟨spanMem.mpr ?_,decide_eq_true ?_⟩
      · have := large a ma;have := large b mb;unfold g;omega
      · have s := (repSpec hp o (g j+h)).2.2 _ ma t.symm
        have k := (repSpec hp o (g j+h+1)).2.2 _ mb v
        unfold P q bit
        rw [←s,←k]
        unfold g
        split <;> split <;> omega
    have len := nd.length_le_of_subset sub
    rw [List.length_map,List.length_range] at len
    rw [size]
    unfold m at len
    omega
  · exact Or.inr ma

theorem orbitExact (hp : 3≤p) (h : Int) (o : Cycle p) (N : Nat)
    (large : ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N) :
    Fibre.total (span N) (negQ hp h o)=excess o := by
  let k := span N
  change Fibre.total k _=_
  have point (i : Int) : negQ hp h o i=Fibre.total o.xs (fun a => pay hp h o a i) := by
    rw [onePoint (noRepeats o) (repSpec hp o (i+h)).1]
    · simp [negQ,pay]
    · intro a _ e;exact no (fun w => e w.2.symm)
  rw [funext point,totalSwap k o.xs (fun i a => pay hp h o a i)]
  let f := fun a => Fibre.total k (pay hp h o a)
  let path := fun (a b : Int) (xs : List Int) => List.zipWith (fun x y => y-x) (a::xs) (xs++[b])
  have go (b : Int) (mb : b∈o.xs) (xs : List Int) (a : Int)
      (ma : a∈o.xs) (sub : xs⊆o.xs) (r : Moves p 1 (path a b xs)) :
      Fibre.total (a::xs) f = Variation.A p (path a b xs) := by
    induction xs generalizing a with
    | nil =>
      have g := (edgeExact hp h o a b mb (r _ (by simp [path])) N large).resolve_right (fun v => v ma)
      simpa [Fibre.total,f,k,Variation.A,path] using g
    | cons t xs ih =>
      have u : path a b (t::xs)=(t-a)::path t b xs := rfl
      rw [u] at r ⊢
      have x : f a=up p (t-a) := (edgeExact hp h o a t (sub (by simp)) (r _ (by simp)) N large).resolve_right (fun v => v ma)
      have y := ih t (sub (by simp)) (fun _ m => sub (List.mem_cons_of_mem _ m)) (fun _ m => r _ (List.mem_cons_of_mem _ m))
      simp only [Fibre.total,Variation.A,List.map_cons,List.sum_cons] at y ⊢
      omega
  have s := o.step
  unfold excess
  cases e : o.xs with
  | nil => simp [cyclic,Variation.A,Fibre.total]
  | cons a xs =>
    rw [e] at s
    exact go a (by simp [e]) xs a (by simp [e]) (by rw [e];simp) s

def slackSum (hp : 3≤p) (h : Int) (N : Nat) (os : List (Cycle p)) (d : Int → Int) :=
  Fibre.total (span N) (fun i => count os (fun o => negQ hp h o i) - d i)
def depthSum (os : List (Cycle p)) :=
  count os (fun o => Fibre.total (cyclic o.xs) (deep p))

theorem exactList (hp : 3≤p) (h : Int) (N : Nat) (os : List (Cycle p))
    (large : ∀ o∈os, ∀ x∈o.xs, -(N:Int)≤x-h ∧ x-h≤N) (d : Int → Int) :
    count os total - 2*(p-1)*((os.length:Int)+Fibre.total (span N) d) =
      2*(p-1)*slackSum hp h N os d + 2*depthSum os := by
  unfold slackSum depthSum
  simp only [show ∀ (l : List (Cycle p)) f, count l f=Fibre.total l f from fun _ _ => rfl]
  rw [totalSub,totalSwap (span N) os (fun i o => negQ hp h o i)]
  rw [byTerms os (g:=excess) (fun o m => orbitExact hp h o N (large o m))]
  have t : Fibre.total os total=2*(p-1)*((os.length:Int)+Fibre.total os excess)+
      2*Fibre.total os (fun o => Fibre.total (cyclic o.xs) (deep p)) := by
    clear large
    induction os with
    | nil => simp
    | cons o os ih =>
      simp only [Fibre.step,List.length_cons,Int.natCast_add,Int.natCast_one]
      rw [exactWord hp o,ih]
      grind
  rw [t]
  grind

theorem slackIdentity {B : Int → Int} {N : Nat} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : limit B N) (eq : A.n=expand n 1 B)
    (large : ∀ o∈extracted l, ∀ x∈o.xs, -(N:Int)≤x-n ∧ x-n≤N) :
    Cost A F-price A n (Dsum B A.s N) =
      2*(modulus n-1)*slackSum hp n N (extracted l) (defect B A.s) + 2*depthSum (extracted l) ∧
    (∀ i, defect B A.s i ≤ count (extracted l) (fun o => negQ hp n o i)) := by
  constructor
  · have z := orbitCount hp (weightList l)
    rw [Scores,List.length_map] at z
    unfold price Dsum
    rw [z,←costWords l]
    exact exactList hp n N _ large _
  · intro i
    have a := pointLower hp (h:=n) (by unfold modulus period;omega) (extracted l) i
    simp only [fixedWords l,qData l hp ⟨N,fin⟩ eq] at a
    exact a
#print axioms slackIdentity
