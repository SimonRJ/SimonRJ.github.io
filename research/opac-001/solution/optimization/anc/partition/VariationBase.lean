import VariationEnd

/-! The three small ordinary crank cases. There is exactly one object
per residue, so every admissible action has the displayed measurements. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h : Nat}

private theorem injList (xs : List X) (f : X → Int) (nd : (xs.map f).Nodup)
    (x y : X) (a : x∈xs) (b : y∈xs) (e : f x=f y) : x=y := by
  induction xs with
  | nil => simp at a
  | cons z xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a with rfl|ax <;> rcases List.mem_cons.mp b with rfl|byy
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨y,byy,e.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨x,ax,e⟩))
    · exact ih nd.2 ax byy

def residueList (h : Nat) (xs : List Int) := xs.map (fun x => x%modulus h)

def Full (h : Nat) (xs : List Int) :=
  (residueList h xs).Nodup ∧
  ∀ i∈List.range (period h), (i:Int)∈residueList h xs

theorem faithful (d : Full h (Scores A)) {x y : X}
    (e : A.wt x%modulus h=A.wt y%modulus h) : x=y := by
  have m := d.1
  rw [residueList,Scores,List.map_map] at m
  exact injList _ _ m x y (A.full x) (A.full y) e

theorem fullAction (d : Full h (Scores A)) : ∃ F, Laws A h F := by
  have cover (i : Int) : ∃ x, A.wt x%modulus h=i%modulus h := by
    have u := Int.emod_nonneg i (Int.ne_of_gt (room h))
    have t := Int.emod_lt_of_pos i (room h)
    have m := d.2 (i%modulus h).toNat (List.mem_range.mpr (by unfold modulus at *;omega))
    rw [Int.toNat_of_nonneg u,residueList,Scores,List.map_map] at m
    obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact ⟨x,e⟩
  let pick := fun i => Classical.choose (cover i)
  have get (i) : A.wt (pick i)%modulus h=i%modulus h := Classical.choose_spec (cover i)
  let f := fun x => pick (A.wt x+1)
  let g := fun x => pick (A.wt x-1)
  have a (x) : A.wt (f x)%modulus h=(A.wt x+1)%modulus h := get _
  have b (x) : A.wt (g x)%modulus h=(A.wt x-1)%modulus h := get _
  have c : ∀x, g (f x)=x := by
    intro x;apply faithful d;rw [b,Int.sub_emod,a,←Int.sub_emod,Int.add_sub_cancel]
  have w : ∀x, f (g x)=x := by
    intro x;apply faithful d;rw [a,Int.add_emod,b,←Int.add_emod,Int.sub_add_cancel]
  refine ⟨⟨f,g,c,w⟩,?_,?_,?_⟩
  · intro x
    change (A.wt (f x)-A.wt x)%modulus h=_
    rw [Int.sub_emod,a,←Int.sub_emod,show A.wt x+1-A.wt x=1 by omega]
  · intro x
    have t (k : Nat) : A.wt (Fibre.run f x k)%modulus h=(A.wt x+k)%modulus h := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ranSucc,a,Int.add_emod,ih,←Int.add_emod]
        congr 1;omega
    apply faithful d
    change A.wt (Fibre.run f x (period h))%modulus h=_
    rw [t]
    exact Int.add_emod_right _ _
  · intro x
    apply faithful d
    change A.wt (f (A.rev x))%modulus h=A.wt (A.rev (g x))%modulus h
    rw [a,A.flip,A.flip,←Int.zero_sub (A.wt (g x)),Int.sub_emod,b,←Int.sub_emod,
      show 0-(A.wt x-1)= -A.wt x+1 by omega]

def price (h : Nat) (xs : List Int) (x : Int) : Int :=
  let y := (xs.find? (fun z => z%modulus h==(x+1)%modulus h)).getD 0
  (y-x).natAbs

theorem unitPrice (d : Full h (Scores A)) (l : Laws A h F) (x : X) :
    price h (Scores A) (A.wt x)=((A.wt (F.f x)-A.wt x).natAbs:Int) := by
  have e : A.wt (F.f x)%modulus h=(A.wt x+1)%modulus h := stepRun l x 1
  let test := fun z : Int => z%modulus h==(A.wt x+1)%modulus h
  have t : test (A.wt (F.f x))=true := beq_iff_eq.mpr e
  change ((((Scores A).find? test).getD 0-A.wt x).natAbs:Int)=_
  cases v : (Scores A).find? test with
  | none => exact False.elim (List.find?_eq_none.mp v _ (List.mem_map_of_mem (A.full _)) t)
  | some y =>
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some v)
    have q : test (A.wt z)=true := List.find?_some v
    unfold test at q
    have w : z=F.f x := faithful d ((beq_iff_eq.mp q).trans e.symm)
    subst z;rfl

def Checked (h : Nat) (xs : List Int) (w d v : Int) :=
  Full h xs ∧ (∀ x∈xs, ∀ y∈xs,y-x≤w) ∧ (∃ x∈xs, ∃ y∈xs,y-x=w) ∧
  (∀ x∈xs, price h xs x≤d) ∧ (∃ x∈xs, price h xs x=d) ∧
  (xs.map (price h xs)).sum=v

def ExactTable (A : World X) (h : Nat) (w d v : Int) :=
  (∃ F, Laws A h F) ∧ ∀ F, Laws A h F →
    (∀ b, Spread A F b ↔ w≤b) ∧ (∀ b, Jumps A F b ↔ d≤b) ∧ Cost A F=v

theorem table {w d v : Int} (c : Checked h (Scores A) w d v) : ExactTable A h w d v := by
  obtain ⟨full,spread,⟨_,a,_,b,e⟩,jump,⟨_,u,t⟩,cost⟩ := c
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp b
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp u
  refine ⟨fullAction full,?_⟩
  intro F l
  have mem (q : X) : A.wt q∈Scores A := List.mem_map_of_mem (A.full q)
  refine ⟨?_,?_,?_⟩
  · intro B
    constructor
    · intro s
      let i := ((A.wt y-A.wt x)%modulus h).toNat
      have w : Fibre.run F.f x i=y := by
        apply faithful full
        have m := Int.emod_nonneg (A.wt y-A.wt x) (Int.ne_of_gt (room h))
        rw [stepRun l,show (i:Int)=(A.wt y-A.wt x)%modulus h by unfold i;omega,
          Int.add_emod_emod,show A.wt x+(A.wt y-A.wt x)=A.wt y by omega]
      have := s x i;rw [w] at this;omega
    · intro g x k
      exact Int.le_trans (spread _ (mem x) _ (mem _)) g
  · intro B
    constructor
    · intro s
      rw [unitPrice full l] at t
      have := s z;omega
    · intro g x;rw [←unitPrice full l];exact Int.le_trans (jump _ (mem _)) g
  · have e : Cost A F=((Scores A).map (price h (Scores A))).sum := by
      unfold Cost
      change _=Fibre.total (A.all.map A.wt) _
      rw [totalMap];exact byTerms _ (fun x _ => (unitPrice full l x).symm)
    exact e.trans cost

set_option maxRecDepth 100000
theorem smallCrankExact :
    ExactTable (Crank.ordinary (n:=4) (by decide)) 2 8 6 24 ∧
    ExactTable (Crank.ordinary (n:=5) (by decide)) 3 10 8 36 ∧
    ExactTable (Crank.ordinary (n:=6) (by decide)) 5 12 12 40 := by
  refine ⟨table ?_,table ?_,table ?_⟩
  all_goals rw [crankScores];unfold Checked Full;decide +kernel

#print axioms fullAction
#print axioms table
#print axioms smallCrankExact
end
end OPAC.Variation.Perm
