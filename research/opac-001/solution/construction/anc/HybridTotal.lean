import HybridRun
import DirectCounts
namespace OPAC.Port.Hybrid.Run
open OPAC.Port.Direct OPAC.Port.Hybrid.T
set_option maxHeartbeats 1200000

theorem peelRead {d : _root_.Strip.D} (v : _root_.Strip.shape d) (k : Nat)
    (b : (_root_.Strip.read d).length ≤ k) : peel k (_root_.Strip.read d) = d := by
  induction d generalizing k with
  | nil => cases k <;> rfl
  | cons z t ih =>
    obtain ⟨l,a⟩ := z
    rw [_root_.Strip.shape] at v
    obtain ⟨_,c,w,r,_⟩ := _root_.Strip.wrapped v.1 (_root_.Strip.validRead v.2)
    rw [_root_.Strip.read] at b ⊢
    cases k with
    | zero => have := v.1; omega
    | succ k =>
      have e := ih v.2 k (by have := v.1; omega)
      simp only [_root_.Strip.wrap,List.tail_cons,width,List.headD_cons,List.length_cons] at c w r
      rw [_root_.Strip.wrap,peel]
      simp only [c,e,List.cons.injEq,Prod.mk.injEq,and_true]
      simp only [width] at *
      constructor <;> omega

theorem stripTotal (s : Bool) {x : Shape} (v : IsPart x) : stripRun s x ≠ none := by
  obtain ⟨p,q⟩ := T.spec v
  have a := peelRead p x.length (by simp [q])
  rw [q] at a
  simp [stripRun,codeRun,a,p,q]

theorem backTotal (s : Bool) {x : Shape} (v : IsPart x) : stripBack s x ≠ none := by
  simp [stripBack,stripTotal s (conjugation x v).1]

/-- A walk stays on its starting side. Count only the possible keys on that side. -/
theorem bounded {α X : Type} (w : Splice α) (f : X → α)
    (key : X → Shape) (inj : ∀ x y, key x = key y → x=y)
    (n : Nat) (valid : ∀ x, key x ∈ parts n)
    (P : Nat → X → Prop)
    (advance : ∀ k z, P (k+1) z ∨ ∃ u, w.b (w.a (f z)) ≠ w.a (f z) ∧
      w.b (w.a (f z)) = f u ∧ (P k u → P (k+1) z))
    (fuel : Nat) (bound : (parts n).length ≤ fuel) (x : X) (start : w.b (f x)=f x)
    (emb : ∀ u v, f u=f v → u=v) : P fuel x := by
  suffices go : ∀ k : Nat, ∀ (seen : List X) z, seen.Nodup → z ∉ seen →
      (∀ t ∈ seen, w.b (f t) = f t ∨ ∃ v ∈ seen, w.b (w.a (f v)) = f t) →
      (w.b (f z) = f z ∨ ∃ v ∈ seen, w.b (w.a (f v)) = f z) →
      (parts n).length ≤ k + seen.length → P k z by
    exact go fuel [] x (by simp) (by simp) (by simp) (.inl start) bound
  intro k
  induction k with
  | zero =>
    intro seen z nod fresh _ _ b
    have nd : ((z::seen).map key).Nodup := List.pairwise_map.mpr
      ((List.nodup_cons.mpr ⟨fresh,nod⟩).imp (fun {u v} ne e => ne (inj u v e)))
    have sub : (z::seen).map key ⊆ parts n := by
      intro y hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      exact valid u
    have a := nd.length_le_of_subset sub
    rw [List.length_map,List.length_cons] at a
    omega
  | succ k ih =>
    intro seen z nod fresh closed prev b
    rcases advance k z with done|⟨u,ne,e,next⟩
    · exact done
    have cl : ∀ t ∈ z::seen, w.b (f t) = f t ∨ ∃ v ∈ seen, w.b (w.a (f v)) = f t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact prev
      · exact closed _ ht
    have fr : u ∉ z::seen := by
      intro hu
      rcases cl _ hu with eq|⟨v,hv,eq⟩
      · rw [←e,w.bb] at eq
        exact ne eq.symm
      · have g := congrArg (fun t => w.a (w.b t)) (eq.trans e.symm)
        simp only [w.bb,w.aa] at g
        exact fresh (emb v z g ▸ hv)
    apply next
    exact ih (z::seen) u (List.nodup_cons.mpr ⟨fresh,nod⟩) fr
      (by
        intro t ht
        rcases cl t ht with h|⟨v,hv,h⟩
        · exact .inl h
        · exact .inr ⟨v,List.mem_cons_of_mem _ hv,h⟩)
      (.inr ⟨z,by simp,e⟩) (by simp only [List.length_cons]; omega)

section
variable {s : Bool} {n fuel : Nat} {G : Nat → Shape → Shape}
  (h : good s n) (gr : Transfers s n h G) (bound : (parts n).length ≤ fuel)
include gr bound

theorem upTotal (j : Nat) (bj : j+1<modN s) (x : Extend.Sub (U s) s n j) :
    up s G j fuel x.val = some (((Extend.restricted (wire h) h j).go x).val) := by
  have ex : ∃ y, up s G j fuel x.val = some y := by
    refine bounded (edge s n h (j:Int)).wiring (X:=Fiber s n j) Sum.inl
      Subtype.val (fun _ _ e => Subtype.ext e) n
      (fun t => (partsEq _ _).mpr ⟨t.property.1,t.property.2.1⟩)
      (fun k z => ∃ y, up s G j k z.val = some y) ?_ fuel bound
      ⟨x.val,x.property.1⟩ (ite_eq_right x.property.2) (fun _ _ e => Sum.inl.inj e)
    intro k z
    let w := (Direct.adj s n h j).go z
    have wv : w.val=G j z.val := (gr j bj z.val (.inl z.property)).symm
    simp only [up,←wv]
    cases q : stripBack s w.val with
    | none => exact False.elim (backTotal s w.property.1 q)
    | some o =>
      cases o with
      | none => exact .inl ⟨_,rfl⟩
      | some z' =>
        obtain ⟨u,r⟩ := backMoved q
        have u' := (flipIff s w.property.1).mp u
        let v := (wire h).R j w
        have vv : v.val=z' := by
          change (bwd h j w).val=z'
          rw [bwd,dite_eq_left u'];exact r
        have b : (edge s n h (j:Int)).wiring.b (.inr w)=.inl v := ite_eq_left u'
        exact .inr ⟨v,by change (edge s n h (j:Int)).wiring.b (.inr w) ≠ .inr w; rw [b]; simp,b,by rw [vv]; exact id⟩
  obtain ⟨y,e⟩ := ex
  rw [upOk h gr j bj fuel x y e,e]

theorem downTotal (j : Nat) (bj : j+1<modN s) (x : Extend.Sub (U s) s n (j+1)) :
    down s G j fuel x.val = some (((Extend.restricted (wire h) h j).undo x).val) := by
  have ex : ∃ y, down s G j fuel x.val = some y := by
    refine bounded (edge s n h (j:Int)).wiring (X:=Fiber s n (j+1)) Sum.inr
      Subtype.val (fun _ _ e => Subtype.ext e) n
      (fun t => (partsEq _ _).mpr ⟨t.property.1,t.property.2.1⟩)
      (fun k z => ∃ y, down s G j k z.val = some y) ?_ fuel bound
      ⟨x.val,x.property.1⟩ (ite_eq_right x.property.2) (fun _ _ e => Sum.inr.inj e)
    intro k z
    let w := (Direct.adj s n h j).undo z
    have wv : w.val=G j z.val := (gr j bj z.val (.inr z.property)).symm
    simp only [down,←wv]
    cases q : stripRun s w.val with
    | none => exact False.elim (stripTotal s w.property.1 q)
    | some o =>
      cases o with
      | none => exact .inl ⟨_,rfl⟩
      | some z' =>
        obtain ⟨u,r⟩ := stripMoved q
        let v := (wire h).S j w
        have vv : v.val=z' := by
          change (fwd h j w).val=z'
          rw [fwd,dite_eq_left u];exact r
        have b : (edge s n h (j:Int)).wiring.b (.inl w)=.inr v := ite_eq_left u
        exact .inr ⟨v,by change (edge s n h (j:Int)).wiring.b (.inl w) ≠ .inl w; rw [b]; simp,b,by rw [vv]; exact id⟩
  obtain ⟨y,e⟩ := ex
  rw [downOk h gr j bj fuel x y e,e]

theorem climbTotal (i : Nat) (bi : i<modN s) (x : Extend.Seed (U s) s n) :
    climb s G fuel i x.val = some (((Extend.ladder (wire h) h i).go x).val) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [climb,ih (by omega),Option.bind_some]
    exact upTotal h gr bound i bi ((Extend.ladder (wire h) h i).go x)

theorem dropTotal (i : Nat) (bi : i<modN s) (x : Extend.Sub (U s) s n i) :
    drop s G fuel i x.val = some (((Extend.ladder (wire h) h i).undo x).val) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [drop,downTotal h gr bound i bi x,Option.bind_some]
    exact ih (by omega) ((Extend.restricted (wire h) h i).undo x)

theorem toTotal {r : Nat} (b : r<modN s) (x : Extend.Sub (U s) s n r) :
    toSeed s G fuel r x.val = some (((Extend.route (wire h) (closed s) h r).undo x).val) := by
  unfold toSeed
  by_cases c : modN s<2*r
  · rw [ite_eq_left c,Extend.route,dite_eq_left ⟨b,c⟩]
    have q := dropTotal h gr bound (modN s-r) (by omega) (Extend.mirrorF (closed s) (r:Int) ((modN s-r:Nat):Int) (by
      rw [←modCast,show (r:Int)+(modN s-r:Nat)=modN s by omega,Int.emod_self]) x)
    exact congrArg (Option.map conjugate) q
  · rw [ite_eq_right c,Extend.route,dite_eq_right (fun z => c z.2)]
    exact dropTotal h gr bound r b x

theorem fromTotal {r : Nat} (b : r<modN s) (x : Extend.Seed (U s) s n) :
    fromSeed s G fuel r x.val = some (((Extend.route (wire h) (closed s) h r).go x).val) := by
  unfold fromSeed
  by_cases c : modN s<2*r
  · rw [ite_eq_left c,Extend.route,dite_eq_left ⟨b,c⟩]
    exact congrArg (Option.map conjugate) (climbTotal h gr bound (modN s-r) (by omega) ((Extend.J (closed s) s n).go x))
  · rw [ite_eq_right c,Extend.route,dite_eq_right (fun z => c z.2)]
    exact climbTotal h gr bound r b x

theorem total (back : Bool) {x : Shape} (v : IsPart x) (m : x.sum=n) :
    ∃ y, hybridRun s G fuel back x = some y := by
  unfold hybridRun
  cases q : (if back then stripBack s x else stripRun s x) with
  | none =>
    cases back
    · exact False.elim (stripTotal s v q)
    · exact False.elim (backTotal s v q)
  | some o =>
    cases o with
    | some y => exact ⟨y,rfl⟩
    | none =>
      have nu : ¬U s x := by
        cases back
        · exact stripFixed q
        · exact fun u => backFixed q ((flipIff s v).mpr u)
      let X : Extend.Part (U s) n := ⟨x,⟨v,m⟩,nu⟩
      let z := (Extend.route (wire h) (closed s) h (Extend.res s X)).undo (Extend.classify s X)
      have t : toSeed s G fuel (rankMod (modN s) x) x = some z.val :=
        toTotal h gr bound (Extend.bound s X).1 (Extend.classify s X)
      simp only [t,Option.bind_some]
      exact ⟨_,fromTotal h gr bound (Nat.mod_lt _ (positive s)) z⟩

theorem forwardTotal {x : Shape} (v : IsPart x) (m : x.sum=n) :
    hybridRun s G fuel false x = some (step h x) := by
  obtain ⟨y,e⟩ := total h gr bound false v m
  rw [runForward h gr v m e,e]

theorem backwardTotal {x : Shape} (v : IsPart x) (m : x.sum=n) :
    ∃ y, hybridRun s G fuel true x = some y ∧ IsPart y ∧ y.sum=n ∧ step h y=x := by
  obtain ⟨y,e⟩ := total h gr bound true v m
  exact ⟨y,e,runBackward h gr v m e⟩
end

/-- A proof-only cover of all positive compositions of n+1. -/
private def bump : Shape → Shape
  | [] => [1]
  | a::t => (a+1)::t
private def comps : Nat → List Shape
  | 0 => [[1]]
  | k+1 => (comps k).map (1::·) ++ (comps k).map bump

private theorem clen (k : Nat) : (comps k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comps,ih,Nat.pow_succ,Nat.mul_two]

private theorem cover (k : Nat) (x : Shape) (p : ∀ a ∈ x, 0 < a) (m : x.sum=k+1) :
    x ∈ comps k := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => simp at m
    | cons a t =>
      have ha := p a (by simp)
      rw [List.sum_cons] at m
      cases t with
      | nil => simp at m; subst a; simp [comps]
      | cons b u =>
        have hb := p b (by simp)
        rw [List.sum_cons] at m
        omega
  | succ k ih =>
    cases x with
    | nil => simp at m
    | cons a t =>
      have ha := p a (by simp)
      have pt : ∀ b ∈ t, 0 < b := fun b hb => p b (List.mem_cons_of_mem _ hb)
      rw [List.sum_cons] at m
      rw [comps,List.mem_append]
      by_cases e : a=1
      · subst a
        exact .inl (List.mem_map.mpr ⟨t,ih t pt (by omega),rfl⟩)
      · refine .inr (List.mem_map.mpr ⟨(a-1)::t,ih _ ?_ (by rw [List.sum_cons];omega),?_⟩)
        · simp only [List.mem_cons]
          rintro b (rfl|hb)
          · omega
          · exact pt b hb
        · simp [bump,Nat.sub_add_cancel ha]

theorem fuelBound (n : Nat) : (parts n).length ≤ 2^(n-1) := by
  have nd : (parts n).Nodup := OPAC.unique (2*n+1) n n (by omega)
  cases n with
  | zero =>
    have sub : parts 0 ⊆ [[]] := by
      intro x hx
      obtain ⟨v,m⟩ := (partsEq _ _).mp hx
      cases x with
      | nil => simp
      | cons a t => have := v.1; rw [List.sum_cons] at m; omega
    exact nd.length_le_of_subset sub
  | succ n =>
    rw [Nat.succ_sub_one,←clen]
    apply nd.length_le_of_subset
    intro x hx
    obtain ⟨v,m⟩ := (partsEq _ _).mp hx
    apply cover n x _ m
    clear m hx
    induction x with
    | nil => simp
    | cons a t ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact v.1
      · exact ih (cap v.2.2).1 b hb

/-- The executable evaluator needs no population table or external timeout. -/
def evaluate (s : Bool) (n : Nat) (h : good s n) (back : Bool) (x : Shape) : Shape :=
  (hybridRun s (fun j => (Direct.raw s n h j).run) (2^(n-1)) back x).getD []

theorem evaluateForward {s : Bool} {n : Nat} (h : good s n) {x : Shape} (v : IsPart x) (m : x.sum=n) :
    evaluate s n h false x = step h x := by
  unfold evaluate
  rw [forwardTotal h (signedTransfers s n h) (fuelBound n) v m]
  rfl

theorem evaluateBackward {s : Bool} {n : Nat} (h : good s n) {x : Shape} (v : IsPart x) (m : x.sum=n) :
    let y := evaluate s n h true x
    IsPart y ∧ y.sum=n ∧ step h y=x := by
  obtain ⟨y,e,q⟩ := backwardTotal h (signedTransfers s n h) (fuelBound n) v m
  unfold evaluate
  rw [e]
  exact q

#print axioms forwardTotal
#print axioms backwardTotal
#print axioms evaluateForward
#print axioms evaluateBackward

section
variable {s : Bool} {n : Nat} (h : good s n)

theorem evalOn (x : Shape) (a : x ∈ parts n) :
    evaluate s n h false x = step h x :=
  evaluateForward h ((partsEq _ _).mp a).1 ((partsEq _ _).mp a).2

theorem iterOn (x : Shape) (a : x ∈ parts n) (k : Nat) :
    iterate (evaluate s n h false) x k = iterate (step h) x k ∧
    iterate (step h) x k ∈ parts n := by
  induction k with
  | zero => exact ⟨rfl,a⟩
  | succ k ih =>
    rw [iterate,iterate,ih.1]
    exact ⟨evalOn h _ ih.2,(verified h _ ih.2).1⟩

theorem executableLaws : Statement (modN s) n (evaluate s n h false) := by
  intro x a
  obtain ⟨b,d,e,f,g,i,j⟩ := verified h x a
  obtain ⟨v,m⟩ := (partsEq _ _).mp b
  obtain ⟨u,_,w,_⟩ := conjugation _ v
  have c := (partsEq n _).mpr ⟨u,w.trans m⟩
  refine ⟨by rwa [evalOn h x a],fun k => ?_,?_,fun k hk kt => ?_,?_,?_,?_⟩
  · rw [(iterOn h x a k).1,d]
  · rw [(iterOn h x a _).1,e]
  · rw [(iterOn h x a k).1]
    exact f k hk kt
  · rw [(iterOn h x a _).1,evalOn h _ (iterOn h x a _).2,g]
  · rw [evalOn h x a,(iterOn h _ b _).1,i]
  · rw [evalOn h x a,evalOn h _ c,j]

theorem inverseLaws (x : Shape) (a : x ∈ parts n) :
    evaluate s n h true x ∈ parts n ∧
    evaluate s n h false (evaluate s n h true x) = x ∧
    evaluate s n h true (evaluate s n h false x) = x ∧
    evaluate s n h true x = iterate (evaluate s n h false) x (modN s - 1) := by
  have rev (z : Shape) (hz : z ∈ parts n) :
      evaluate s n h true z ∈ parts n ∧ evaluate s n h false (evaluate s n h true z) = z ∧
      evaluate s n h true z = iterate (evaluate s n h false) z (modN s - 1) := by
    obtain ⟨v,m⟩ := (partsEq _ _).mp hz
    obtain ⟨u,w,q⟩ := evaluateBackward h v m
    have t := (partsEq _ _).mpr ⟨u,w⟩
    have r := (evalOn h _ t).trans q
    have e := (executableLaws h _ t).2.2.2.2.2.1
    rw [r] at e
    exact ⟨t,r,e.symm⟩
  obtain ⟨b,d,e⟩ := rev x a
  exact ⟨b,d,(rev _ (executableLaws h x a).1).2.2.trans (executableLaws h x a).2.2.2.2.2.1,e⟩
end
#print axioms executableLaws
#print axioms inverseLaws
end OPAC.Port.Hybrid.Run
