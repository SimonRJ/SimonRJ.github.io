import Hybrid
/-! An executable form of the hybrid step. Every value it returns is the value of `Hybrid.step`, or of its inverse.
It follows strips.py line for line: a strip where one is selected, otherwise signed transfers with strips undone. -/
namespace OPAC.Port.Hybrid.Run
open OPAC.Port.Direct OPAC.Port.Hybrid.T
/-! Hook coordinates, found by peeling and then checked. -/
def peel : Nat → Shape → _root_.Strip.D
| 0,_ => []
| _+1,[] => []
| k+1,w::xs =>
  let y := cut xs
  let a : Int := (w:Int)-1-width y
  (a+1+xs.length-y.length,a)::peel k y
def shapeDec : (d : _root_.Strip.D) → Decidable (_root_.Strip.shape d)
| [] => .isTrue trivial
| (l,x)::t =>
  letI := shapeDec t
  (inferInstance : Decidable ((0≤x ∧ x<l) ∧ _root_.Strip.shape t))
instance (d : _root_.Strip.D) : Decidable (_root_.Strip.shape d) := shapeDec d
def codeRun (x : Shape) : Option _root_.Strip.D :=
  let d := peel x.length x
  if _root_.Strip.shape d ∧ _root_.Strip.read d=x then some d else none
theorem codeOk {x : Shape} {d : _root_.Strip.D} (e : codeRun x=some d) :
    code x=d ∧ _root_.Strip.shape d ∧ _root_.Strip.read d=x := by
  unfold codeRun at e
  simp only at e
  split at e
  · rename_i q
    cases e
    exact ⟨by have := enc q.1;rwa [q.2] at this,q⟩
  · contradiction
/-! The selected block, searched among the 2h+1 possible starts. -/
instance (h L x j : Int) : Decidable (_root_.Strip.fits h L x j) := by
  unfold _root_.Strip.fits _root_.Strip.valid;infer_instance
def block (s : Bool) (l x : Int) : Option Int :=
  ((List.range (modN s)).map fun i : Nat => x-(i:Int)).find? fun j => decide (_root_.Strip.fits (half s) l x j)
theorem blockSome {s : Bool} {l x j : Int} (e : block s l x=some j) : _root_.Strip.fits (half s) l x j := by
  simpa using List.find?_some e
theorem blockNone {s : Bool} {l x : Int} (e : block s l x=none) : ¬_root_.Strip.active (half s) l x := by
  rintro ⟨j,q⟩
  have m : j ∈ (List.range (modN s)).map fun i : Nat => x-(i:Int) := by
    refine List.mem_map.mpr ⟨(x-j).toNat,List.mem_range.mpr ?_,?_⟩ <;>
      (have := q.2; cases s <;> simp [modN,half] at * <;> omega)
  have := List.find?_eq_none.mp e j m
  exact this (by simpa using q)
def moveRun (s : Bool) : _root_.Strip.D → Option _root_.Strip.D
| [] => none
| (l,x)::t =>
  match block s l x with
  | some j => some ((l,j+_root_.Strip.turn (half s) (x-j))::t)
  | none => (moveRun s t).map ((l,x)::·)
theorem moveSome {s : Bool} {d e : _root_.Strip.D} (q : moveRun s d=some e) :
    _root_.Strip.live (half s) d ∧ _root_.Strip.move (half s) d=e := by
  induction d generalizing e with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    unfold moveRun at q
    split at q
    · rename_i j b
      cases q
      have f := blockSome b
      have a : _root_.Strip.active (half s) l x := ⟨j,f⟩
      exact ⟨.inl a,by rw [_root_.Strip.move,ite_eq_left a,_root_.Strip.nextAt (hp s) f]⟩
    · rename_i b
      obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp q
      obtain ⟨v,w⟩ := ih mu
      exact ⟨.inr v,by rw [_root_.Strip.move,ite_eq_right (blockNone b),w]⟩
theorem moveNone {s : Bool} {d : _root_.Strip.D} (q : moveRun s d=none) : ¬_root_.Strip.live (half s) d := by
  induction d with
  | nil => exact id
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    unfold moveRun at q
    split at q
    · contradiction
    · rename_i b
      rintro (a|a)
      · exact blockNone b a
      · exact ih (Option.map_eq_none_iff.mp q) a
/-- `none` when the coordinates fail their check, `some none` off the strip domain, `some (some y)` for a strip move. -/
def stripRun (s : Bool) (x : Shape) : Option (Option Shape) := (codeRun x).map fun d => (moveRun s d).map _root_.Strip.read
theorem stripMoved {s : Bool} {x y : Shape} (e : stripRun s x=some (some y)) : U s x ∧ S s x=y := by
  obtain ⟨d,a,b⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨u,c,rfl⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨k,_⟩ := codeOk a
  obtain ⟨l,m⟩ := moveSome c
  exact ⟨by unfold U;rwa [k],by unfold S;rw [k,m]⟩
theorem stripFixed {s : Bool} {x : Shape} (e : stripRun s x=some none) : ¬U s x := by
  obtain ⟨d,a,b⟩ := Option.map_eq_some_iff.mp e
  unfold U
  rw [(codeOk a).1]
  exact moveNone (Option.map_eq_none_iff.mp b)
/-- The inverse strip move: conjugate, move, conjugate. -/
def stripBack (s : Bool) (x : Shape) : Option (Option Shape) := (stripRun s (conjugate x)).map fun y => y.map conjugate
theorem backMoved {s : Bool} {x y : Shape} (e : stripBack s x=some (some y)) : U s (conjugate x) ∧ T.R s x=y := by
  obtain ⟨z,a,b⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨w,rfl,rfl⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨u,v⟩ := stripMoved a
  exact ⟨u,by unfold T.R;rw [v]⟩
theorem backFixed {s : Bool} {x : Shape} (e : stripBack s x=some none) : ¬U s (conjugate x) := by
  obtain ⟨z,a,b⟩ := Option.map_eq_some_iff.mp e
  rw [Option.map_eq_none_iff.mp b] at a
  exact stripFixed a
theorem flipIff (s : Bool) {x : Shape} (v : IsPart x) : U s (conjugate x) ↔ U s x := by
  obtain ⟨w,_,_,e⟩ := conjugation x v
  exact ⟨fun a => by have := T.flip s w a;rwa [e] at this,T.flip s v⟩
/-! Cancellation of strips between two residue classes. -/
section
/-- `G j` may be any function that gives the signed transfer between classes j and j+1, such as a proved table. -/
def Transfers (s : Bool) (n : Nat) (h : good s n) (G : Nat → Shape → Shape) : Prop :=
  ∀ j : Nat, j+1<modN s → ∀ x, both s n j x → G j x=(Direct.raw s n h j).run x
theorem signedTransfers (s : Bool) (n : Nat) (h : good s n) :
    Transfers s n h (fun j => (Direct.raw s n h j).run) := fun _ _ _ _ => rfl
variable (s : Bool) (G : Nat → Shape → Shape)
/-- Forward transfer on the complement: a signed transfer, then a strip undone, until no strip is selected. -/
def up (j : Nat) : Nat → Shape → Option Shape
| 0,_ => none
| k+1,x =>
  let y := G j x
  match stripBack s y with
  | none => none
  | some none => some y
  | some (some z) => up j k z
def down (j : Nat) : Nat → Shape → Option Shape
| 0,_ => none
| k+1,y =>
  let x := G j y
  match stripRun s x with
  | none => none
  | some none => some x
  | some (some z) => down j k z
noncomputable def edge (n : Nat) (h : good s n) (j : Int) : _root_.Strip.Edge (Fiber s n j) (Fiber s n (j+1)) :=
  let g := Direct.adj s n h j
  ⟨Extend.enumF s n j,Extend.enumF s n (j+1),Extend.fullF _,Extend.fullF _,g.go,g.undo,g.left,g.right,
     (fun x => U s x.val),(fun y => U s y.val),(wire h).S j,(wire h).R j,(wire h).sv j,(wire h).ru j,(wire h).rs j,(wire h).sr j⟩
variable {s G} {n : Nat} (h : good s n) (gr : Transfers s n h G)
include gr
theorem upPath (j : Nat) (bj : j+1<modN s) (k : Nat) (z : Fiber s n j) (y : Shape) (e : up s G j k z.val=some y) :
    ∃ w : Fiber s n (j+1), w.val=y ∧ ¬U s y ∧ (edge s n h (j:Int)).wiring.Path (.inl z) (.inr w) := by
  induction k generalizing z with
  | zero => contradiction
  | succ k ih =>
    let w := (Direct.adj s n h j).go z
    have wv : w.val=G j z.val := (gr j bj z.val (.inl z.property)).symm
    have aw : (edge s n h (j:Int)).wiring.a (.inl z)=.inr w := rfl
    simp only [up,←wv] at e
    split at e
    · contradiction
    · rename_i q
      cases e
      have nu : ¬U s w.val := fun u => backFixed q ((flipIff s w.property.1).mpr u)
      have stay : (edge s n h (j:Int)).wiring.b (.inr w)=.inr w := ite_eq_right nu
      exact ⟨w,rfl,nu,by rw [←aw];exact .last _ (by rw [aw,stay])⟩
    · rename_i z' q
      obtain ⟨u,r⟩ := backMoved q
      have u' := (flipIff s w.property.1).mp u
      let v := (wire h).R j w
      have vv : v.val=z' := by
        change (bwd h j w).val=z'
        rw [bwd,dite_eq_left u'];exact r
      have b : (edge s n h (j:Int)).wiring.b (.inr w)=.inl v := ite_eq_left u'
      obtain ⟨t,a,c,d⟩ := ih v (by rw [vv];exact e)
      exact ⟨t,a,c,.step _ _ (by rw [aw,b];exact fun g => nomatch g) (by rw [aw,b];exact d)⟩
theorem downPath (j : Nat) (bj : j+1<modN s) (k : Nat) (y : Fiber s n (j+1)) (x : Shape) (e : down s G j k y.val=some x) :
    ∃ w : Fiber s n j, w.val=x ∧ ¬U s x ∧ (edge s n h (j:Int)).wiring.Path (.inr y) (.inl w) := by
  induction k generalizing y with
  | zero => contradiction
  | succ k ih =>
    let w := (Direct.adj s n h j).undo y
    have wv : w.val=G j y.val := (gr j bj y.val (.inr y.property)).symm
    have aw : (edge s n h (j:Int)).wiring.a (.inr y)=.inl w := rfl
    simp only [down,←wv] at e
    split at e
    · contradiction
    · rename_i q
      cases e
      have nu : ¬U s w.val := stripFixed q
      have stay : (edge s n h (j:Int)).wiring.b (.inl w)=.inl w := ite_eq_right nu
      exact ⟨w,rfl,nu,by rw [←aw];exact .last _ (by rw [aw,stay])⟩
    · rename_i z' q
      obtain ⟨u,r⟩ := stripMoved q
      let v := (wire h).S j w
      have vv : v.val=z' := by
        change (fwd h j w).val=z'
        rw [fwd,dite_eq_left u];exact r
      have b : (edge s n h (j:Int)).wiring.b (.inl w)=.inr v := ite_eq_left u
      obtain ⟨t,a,c,d⟩ := ih v (by rw [vv];exact e)
      exact ⟨t,a,c,.step _ _ (by rw [aw,b];exact fun g => nomatch g) (by rw [aw,b];exact d)⟩
theorem upOk (j : Nat) (bj : j+1<modN s) (k : Nat) (x : Extend.Sub (U s) s n j) (y : Shape) (e : up s G j k x.val=some y) :
    ((Extend.restricted (wire h) h j).go x).val=y := by
  let z : Fiber s n j := ⟨x.val,x.property.1⟩
  obtain ⟨w,a,_,p⟩ := upPath h gr j bj k z y e
  have q := ((edge s n h (j:Int)).forward z x.property.2).choose_spec.2.1
  have g := Sum.inr.inj ((edge s n h (j:Int)).wiring.only q _ p)
  rw [←a,←g];rfl
theorem downOk (j : Nat) (bj : j+1<modN s) (k : Nat) (x : Extend.Sub (U s) s n (j+1)) (y : Shape) (e : down s G j k x.val=some y) :
    ((Extend.restricted (wire h) h j).undo x).val=y := by
  let z : Fiber s n (j+1) := ⟨x.val,x.property.1⟩
  obtain ⟨w,a,_,p⟩ := downPath h gr j bj k z y e
  have q := ((edge s n h (j:Int)).backward z x.property.2).choose_spec.2.2
  have g := Sum.inl.inj ((edge s n h (j:Int)).wiring.only q _ p)
  rw [←a,←g];rfl
end
section
variable (s : Bool) (G : Nat → Shape → Shape) (fuel : Nat)
def climb : Nat → Shape → Option Shape
| 0,x => some x
| i+1,x => (climb i x).bind (up s G i fuel)
def drop : Nat → Shape → Option Shape
| 0,x => some x
| i+1,x => (down s G i fuel x).bind (drop i)
def toSeed (r : Nat) (x : Shape) : Option Shape :=
  if modN s<2*r then (drop s G fuel (modN s-r) (conjugate x)).map conjugate else drop s G fuel r x
def fromSeed (r : Nat) (x : Shape) : Option Shape :=
  if modN s<2*r then (climb s G fuel (modN s-r) (conjugate x)).map conjugate else climb s G fuel r x
/-- The successor, or the predecessor when `back` is set. `none` means that the fuel ran out. -/
def hybridRun (back : Bool) (x : Shape) : Option Shape :=
  match (if back then stripBack s x else stripRun s x) with
  | none => none
  | some (some y) => some y
  | some none =>
    let r := rankMod (modN s) x
    (toSeed s G fuel r x).bind (fromSeed s G fuel ((if back then r+(modN s-1) else r+1)%modN s))
variable {s G fuel} {n : Nat} (h : good s n) (gr : Transfers s n h G)
include gr
theorem climbOk (i : Nat) (bi : i<modN s) (x : Extend.Seed (U s) s n) (y : Shape) (e : climb s G fuel i x.val=some y) :
    ((Extend.ladder (wire h) h i).go x).val=y := by
  induction i generalizing y with
  | zero => exact Option.some.inj e
  | succ i ih =>
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp e
    have q := ih (by omega) z a
    exact upOk h gr i bi fuel ((Extend.ladder (wire h) h i).go x) y (by rw [q];exact b)
theorem dropOk (i : Nat) (bi : i<modN s) (x : Extend.Sub (U s) s n i) (y : Shape) (e : drop s G fuel i x.val=some y) :
    ((Extend.ladder (wire h) h i).undo x).val=y := by
  induction i generalizing y with
  | zero => exact Option.some.inj e
  | succ i ih =>
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp e
    have q := downOk h gr i bi fuel x z a
    exact ih (by omega) ((Extend.restricted (wire h) h i).undo x) y (by rw [q];exact b)
theorem toSeedOk {r : Nat} (b : r<modN s) (x : Extend.Sub (U s) s n r) (y : Shape)
    (e : toSeed s G fuel r x.val=some y) :
    ((Extend.route (wire h) (closed s) h r).undo x).val=y := by
  unfold toSeed at e
  by_cases c : modN s<2*r
  · rw [ite_eq_left c] at e
    obtain ⟨z,a,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [Extend.route,dite_eq_left ⟨b,c⟩]
    have q := dropOk h gr (modN s-r) (by omega) (Extend.mirrorF (closed s) (r:Int) ((modN s-r:Nat):Int) (by
      rw [←modCast,show (r:Int)+(modN s-r:Nat)=modN s by omega,Int.emod_self]) x) z a
    exact congrArg conjugate q
  · rw [ite_eq_right c] at e
    rw [Extend.route,dite_eq_right (fun z => c z.2)]
    exact dropOk h gr r b x y e
theorem fromSeedOk {r : Nat} (b : r<modN s) (x : Extend.Seed (U s) s n) (y : Shape)
    (e : fromSeed s G fuel r x.val=some y) :
    ((Extend.route (wire h) (closed s) h r).go x).val=y := by
  unfold fromSeed at e
  by_cases c : modN s<2*r
  · rw [ite_eq_left c] at e
    obtain ⟨z,a,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [Extend.route,dite_eq_left ⟨b,c⟩]
    exact congrArg conjugate (climbOk h gr (modN s-r) (by omega) ((Extend.J (closed s) s n).go x) z a)
  · rw [ite_eq_right c] at e
    rw [Extend.route,dite_eq_right (fun z => c z.2)]
    exact climbOk h gr r b x y e
/-- Every value returned forwards is the hybrid step of Theorem 10.1. -/
theorem runForward {x y : Shape} (v : IsPart x) (m : x.sum=n) (e : hybridRun s G fuel false x=some y) :
    step h x=y := by
  unfold hybridRun at e
  simp only [Bool.false_eq_true,ite_false] at e
  split at e
  · contradiction
  · rename_i q
    cases e
    obtain ⟨u,w⟩ := stripMoved q
    rw [fastStep h u,w]
  · rename_i q
    have nu := stripFixed q
    let X : Extend.Part (U s) n := ⟨x,⟨v,m⟩,nu⟩
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp e
    have k := toSeedOk h gr (Extend.bound s X).1 (Extend.classify s X) z a
    rw [step,dite_eq_left ⟨⟨v,m⟩,nu⟩]
    exact fromSeedOk h gr (Nat.mod_lt _ (positive s)) ((Extend.route (wire h) (closed s) h (Extend.res s X)).undo
      (Extend.classify s X)) y (by rw [k];exact b)
/-- Every value returned backwards is a partition of the same size that the hybrid step sends to the input. -/
theorem runBackward {x y : Shape} (v : IsPart x) (m : x.sum=n) (e : hybridRun s G fuel true x=some y) :
    IsPart y ∧ y.sum=n ∧ step h y=x := by
  unfold hybridRun at e
  simp only [ite_true] at e
  split at e
  · contradiction
  · rename_i q
    cases e
    obtain ⟨u,w⟩ := backMoved q
    have l := backLaw s v ((flipIff s v).mp u)
    rw [w] at l
    exact ⟨l.1,l.2.2.1.trans m,by rw [fastStep h l.2.1];exact l.2.2.2.2⟩
  · rename_i q
    have nu : ¬U s x := fun u => backFixed q ((flipIff s v).mpr u)
    let X : Extend.Part (U s) n := ⟨x,⟨v,m⟩,nu⟩
    let F := Extend.system (wire h) (closed s) h
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp e
    have k := toSeedOk h gr (Extend.bound s X).1 (Extend.classify s X) z a
    have bm := Nat.mod_lt (Extend.res s X+(modN s-1)) (positive s)
    have g := fromSeedOk h gr bm ((Extend.route (wire h) (closed s) h (Extend.res s X)).undo
      (Extend.classify s X)) y (by rw [k];exact b)
    let Y : Extend.Part (U s) n := F.atR ((Extend.res s X+(modN s-1))%modN s) (F.back X)
    have yv : Y.val=y := g
    have t : F.turn Y=X := by
      have r1 : F.residue Y=(Extend.res s X+(modN s-1))%modN s := F.index _ bm _
      have r2 : F.back Y=F.back X := F.retract _ bm _
      unfold Frame.turn
      rw [r1,r2,Nat.mod_add_mod,show Extend.res s X+(modN s-1)+1=Extend.res s X+modN s by
        have := positive s;omega,Nat.add_mod_right,Nat.mod_eq_of_lt (Extend.bound s X).1]
      exact F.sectionLaw X
    refine ⟨yv ▸ Y.property.1.1,yv ▸ Y.property.1.2,?_⟩
    rw [←yv,step,dite_eq_left Y.property]
    exact congrArg Subtype.val t
end
#print axioms runForward
#print axioms runBackward
end OPAC.Port.Hybrid.Run
