import TailAddress

/-! A tightened cutoff using the compact header. For l≥13 the original
large-branch encoding already works without a cutoff on N. For l≤12,
the compact header always has width between four and twenty-seven. -/
namespace OPAC.Tail

theorem readyLarge {N t l : Nat} {d : Digits} (lo : N≤2*t+24)
    (g : N=l*l+2*wt d l) (y : 13≤l) : Ready t l d (plan l d) := by
  rw [plan,ite_eq_right (by omega)]
  have f : 10*l+34 ≤ l*l := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le y
    rw [e,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add];omega
  have c := storeCost false (blank d 1) l
  have z := blankCost d 1 l (by omega)
  rw [ite_eq_left (by omega)] at z
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at c
  refine ⟨rfl,Nat.le_refl _,by change 1≤l;omega,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · change l<l+1;omega
  · change 2≤l+1;omega
  · change 2*(l+1)-1≤2*l+2;omega
  · change 28≤2*l+2;omega
  · change readPlan (2*l+2)=_
    rw [readPlan,ite_eq_left (by omega),show (2*l+2-2)/2=l by omega]
  · change (store false (blank d 1) l).sum+2*(2*l+2)+(l+1)≤t
    omega

def compact (t : Nat) (x : Shape) :=
  let z := diag x.length x
  if z.len≤12 then smallBody t z.len z.d else encode t x

def recover (N : Nat) (y : Shape) :=
  if width y<28 then smallRead N y else unpack N y

def encodeResult (t N : Nat) (x : Shape) :=
  Target t (compact t x) ∧ 4≤width (compact t x) ∧ recover N (compact t x)=x

theorem compactSpec {N t : Nat} (hi : 902≤N) (lo : N≤2*t+24)
    (x : Shape) (v : x∈self N) :
    encodeResult t N x := by
  obtain ⟨v,e,s⟩ := memSelf.mp v
  let z := diag x.length x
  have g : Coordinates x z := coordinates x.length x v s (Nat.le_refl _)
  have q : N=z.len*z.len+2*wt z.d z.len := e.symm.trans g.size
  unfold encodeResult
  change Target t (if z.len≤12 then smallBody t z.len z.d else encode t x) ∧
    4≤width (if z.len≤12 then smallBody t z.len z.d else encode t x) ∧
    recover N (if z.len≤12 then smallBody t z.len z.d else encode t x)=x
  split
  · rename_i small
    have nz : 1≤z.len := by
      by_cases u : z.len=0
      · rw [u] at q;simp [wt,tot] at q;omega
      · omega
    obtain ⟨a,b,c,d⟩ := smallSpec hi lo q nz small g.bound
    exact ⟨a,b,by rw [recover,ite_eq_left c,d,g.inverse]⟩
  · have h := readyLarge lo q (by omega)
    have r := sealed h
    let p := plan z.len z.d
    have w : 28≤width (encode t x) := r.2.1
    refine ⟨r.1,by omega,?_⟩
    rw [recover,ite_eq_right (by omega)]
    change rebuild (readPlan p.top).l
      (restore N (readPlan p.top) (extract (readPlan p.top) (body t p z.d)))=x
    have b : readPlan p.top=p := h.back
    rw [b,digitRead h g.bound q,h.len,g.inverse]

theorem compactStrict {N t : Nat} (hi : 902≤N) (lo : N≤2*t+24) :
    s N < (targets t).length := by
  have u := compactSpec hi lo
  have d : ((self N).map (compact t)).Nodup := by
    apply ndMap (ndSelf _)
    intro x hx y hy e
    have v := (u x hx).2.2
    rw [e,(u y hy).2.2] at v
    exact v.symm
  have e : (missed t::(self N).map (compact t)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,d⟩
    intro h
    obtain ⟨x,hx,b⟩ := List.mem_map.mp h
    have a := (u x hx).2.1
    rw [b,missed] at a
    split at a <;> simp [width] at a
  have l : missed t::(self N).map (compact t) ⊆ targets t := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact memTargets.mpr (missedSpec t (by omega)).1
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact memTargets.mpr (u x hx).1
  have c := e.length_le_of_subset l
  rw [List.length_cons,List.length_map] at c
  exact c

theorem tightTail (N t : Nat) (hi : 902≤N) (lo : N≤2*t+24) :
    g t>s N := by
  have c := secondDifference t (by omega)
  have d := compactStrict hi lo
  unfold g;omega

#print axioms compactSpec
#print axioms tightTail
end OPAC.Tail
