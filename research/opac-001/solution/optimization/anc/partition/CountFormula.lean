import Readout
namespace OPAC.Fibre
noncomputable section
open Classical
variable {X Y : Type} {A : World X} {B : World Y} {b : Int} {h : Nat}

theorem atZero (eq : A.n=expand h b B.n) : B.n 0 ≤ A.n 0 := by
  let g := fun i : Nat => if i=h then B.n 0 else 0
  have t : total (List.range (2*h+1)) g=g h :=
    onePoint List.nodup_range (List.mem_range.mpr (by omega)) g (by intro i _ hi;simp [g,hi])
  have e : g h=B.n 0 := by simp [g]
  rw [eq,←e,←t];apply totalLE
  intro i;by_cases hi : i=h
  · simp [g,hi,shift]
  · simp only [g,ite_eq_right hi];exact numPos _ _

theorem reflectedEnumeration (pb : 0<b) (eq : A.n=expand h b B.n) (fix : A.s=B.s)
    {n m : Nat} (a : limit A.n n) (c : limit B.n m) :
    Sized (Rotations true A h b)
      (2^(twins A-twins B) * fac (twins A) * posFact A n / (fac (twins B)*posFact B m)) := by
  have q := intervalEnumeration true pb eq (fun _ => fix) a c
  have t := atZero eq
  have u := twinsEq A
  have v := twinsEq B
  have e : 2^twins A = 2^twins B*2^(twins A-twins B) := by
    rw [←Nat.pow_add,show twins B+(twins A-twins B)=twins A by omega]
  have z : fixed A=fixed B := congrArg Int.toNat fix
  have p : 0<2^twins B*fac (fixed B) := Nat.mul_pos (Nat.pow_pos (by decide)) (facPos _)
  have g : order true A n = 2^twins B*fac (fixed B)*
      (2^(twins A-twins B)*fac (twins A)*posFact A n) := by
    simp only [order,ite_true,reflected,e,z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have f : order true B m = 2^twins B*fac (fixed B)*(fac (twins B)*posFact B m) := by
    simp only [order,ite_true,reflected,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rwa [g,f,Nat.mul_div_mul_left _ _ p] at q

theorem plainEnumeration (pb : 0<b) (eq : A.n=expand h b B.n)
    {n m : Nat} (a : limit A.n n) (c : limit B.n m) :
    Sized (Rotations false A h b) (allFact A (span n)/allFact B (span m)) :=
  intervalEnumeration false pb eq (by simp) a c

def flat (A : World X) (h w : Nat) : Prop :=
  ∀ j : Int, A.n j=if -(h:Int)≤j ∧ j≤h then w else 0
def spike (w : Nat) := fun j : Int => if j=0 then (w:Int) else 0
theorem spikeLimit (w : Nat) : limit (spike w) 0 := by
  intro i hi;unfold spike;split <;> omega
theorem flatLimit {w : Nat} (f : flat A h w) : limit A.n h := by
  intro i hi;rw [f];split <;> omega
theorem flatExpand {w : Nat} (f : flat A h w) : A.n=expand h 1 (spike w) := by
  funext j
  rw [f];unfold expand
  split
  next e =>
    let i := (j+h).toNat
    have l : (i:Int)=j+h := by unfold i;omega
    rw [onePoint List.nodup_range (List.mem_range.mpr (show i<2*h+1 by omega)) _ (by
      intro z _ ne;simp only [spike,shift,Int.mul_one];split <;> omega)]
    simp only [spike,shift,Int.mul_one];split <;> omega
  next e =>
    rw [Int.natCast_zero]
    rw [show (0:Int)=total (List.range (2*h+1)) (fun _ => 0) by simp [totalConst]]
    apply byTerms;intro i hi
    have t := List.mem_range.mp hi
    simp only [shift,spike,Int.mul_one];split <;> omega

theorem flatProduct {w : Nat} (f : flat A h w) :
    posFact A h=(fac w)^h := by
  suffices g : ∀ i≤h, posFact A i=(fac w)^i from g h (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => simp [posFact]
  | succ i ih =>
    have a : sizeAt A (i+1)=w := by
      rw [sizeAt,f,ite_eq_left (by omega)];simp
    rw [posFact,a,ih (by omega),Nat.pow_succ,Nat.mul_comm]

theorem uniformEnumeration {w : Nat} (f : flat A h w) :
    Sized (Rotations true A h 1) ((fac w)^h) := by
  have eq := flatExpand f
  have t : A.s≤spike w 0 := by
    have v := A.capacity;rw [f,ite_eq_left (by omega)] at v;simpa [spike] using v
  obtain ⟨Y,D,⟨d⟩⟩ := (criterion A h 1 (by decide) (spikeLimit w |> fun l => ⟨0,l⟩) eq).mpr
    ⟨fun i => by unfold spike;split <;> omega,t⟩
  obtain ⟨e,z⟩ := layoutData d
  have v := expandInjective (by decide : (0:Int)<1) (bounded D)
    ⟨0,spikeLimit w⟩ (e.symm.trans eq)
  have tw : twins A=twins D := by
    unfold twins;rw [v,z,f,ite_eq_left (by omega),spike,ite_eq_left rfl]
  have q := reflectedEnumeration (by decide) e z (flatLimit f)
    (show limit D.n 0 by rw [v];exact spikeLimit w)
  rw [tw,Nat.sub_self,Nat.pow_zero,Nat.one_mul,flatProduct f,
      show posFact D 0=1 from rfl,Nat.mul_one,Nat.mul_div_cancel_left _ (facPos _)] at q
  exact q
#print axioms reflectedEnumeration
#print axioms plainEnumeration
#print axioms uniformEnumeration

def ResidueActions (A : World X) (h : Nat) :=
  {u : Bij X X //
    (∀ x, A.wt (u.f x)%(2*(h:Int)+1)=(A.wt x+1)%(2*(h:Int)+1)) ∧
    (∀ x k, run u.f x k=x ↔ k%(2*h+1)=0) ∧
    (∀ x, u.f (A.rev x)=A.rev (u.g x))}

theorem residueEnumeration {w : Nat} (f : flat A h w) :
    Sized (ResidueActions A h) ((fac w)^h) := by
  have z := every A (flatLimit f)
  have step (u : Bij X X) : Short A h 1 u ↔
      (∀ x, A.wt (u.f x)%(2*(h:Int)+1)=(A.wt x+1)%(2*(h:Int)+1)) := by
    constructor
    · intro s x
      rcases s x with j|j
      · rw [j]
      · rw [j,width,Int.mul_one,Int.sub_emod_right]
    · intro s x
      have e := z x
      have d := z (u.f x)
      unfold band at e d
      have t := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (s x)
      let i := A.wt (u.f x)-(A.wt x+1)
      let p := 2*(h:Int)+1
      change i%p=0 at t
      have a : -p≤i ∧ i<p := by unfold i p;omega
      simp only [width,Int.mul_one]
      by_cases g : 0≤i
      · rw [Int.emod_eq_of_lt g a.2] at t;left;unfold i at t;omega
      · have y : (i+p)%p=0 := (Int.add_emod_right i p).trans t
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at y
        right;unfold i p at y;omega
  let t : Bij (Rotations true A h 1) (ResidueActions A h) :=
    ⟨fun v => ⟨v.val,(step _).mp v.property.1,v.property.2.1,v.property.2.2 rfl⟩,
     fun v => ⟨v.val,(step _).mpr v.property.1,v.property.2.1,fun _=>v.property.2.2⟩,
     fun _=>rfl,fun _=>rfl⟩
  exact (uniformEnumeration f).byBij t
#print axioms residueEnumeration
end
end OPAC.Fibre
