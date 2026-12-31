import Savings
import DirectCounts
namespace Strip
open Classical OPAC OPAC.Port.Direct OPAC.Port.Direct.Dihedral
noncomputable section
def pop (n : Nat) := (parts n).map Port.Hybrid.T.code
theorem popSpec (n : Nat) (d : D) : d ∈ pop n ↔ shape d ∧ cost d=n := by
  rw [pop,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨v,s⟩ := (partsEq _ _).mp h
    obtain ⟨p,q⟩ := Port.Hybrid.T.spec v
    exact ⟨p,by rw [←(measure p).2,q,s]⟩
  · rintro ⟨p,q⟩
    exact ⟨read d,(partsEq _ _).mpr ⟨validRead p,(measure p).2.trans q⟩,Port.Hybrid.T.enc p⟩
theorem popNd (n : Nat) : (pop n).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (OPAC.unique (2*n+1) n n (by omega))
  intro x y a b ne eq
  exact ne (by rw [←(Port.Hybrid.T.spec ((partsEq n x).mp a).1).2,eq,(Port.Hybrid.T.spec ((partsEq n y).mp b).1).2])
def freq (n : Nat) (f : D → Prop) := ((pop n).filter (fun d => decide (f d))).length
theorem many {n M : Nat} {f : D → Prop} (out : D → Nat → D)
    (v : ∀ d i, shape d → cost d=n → f d → i<M → shape (out d i) ∧ cost (out d i)=n)
    (inj : ∀ d e i j, shape d → shape e → cost d=n → cost e=n → f d → f e →
          i<M → j<M → out d i=out e j → d=e ∧ i=j) :
    freq n f * M ≤ (parts n).length := by
  let L := (pop n).filter (fun d => decide (f d))
  let P := product L (List.range M)
  let g := fun w : D × Nat => out w.1 w.2
  have p (x : D × Nat) (h : x ∈ P) : (shape x.1 ∧ cost x.1=n) ∧ f x.1 ∧ x.2<M := by
    obtain ⟨y,hy,e⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
    unfold L at hy;rw [List.mem_filter,decide_eq_true_eq,popSpec] at hy
    exact ⟨hy.1,hy.2,List.mem_range.mp hi⟩
  have nd : (P.map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (productNodup ((popNd n).filter _) List.nodup_range)
    intro x y hx hy a b
    obtain ⟨⟨v,c⟩,q,u⟩ := p x hx
    obtain ⟨⟨w,r⟩,s,t⟩ := p y hy
    exact a (Prod.ext_iff.mpr (inj _ _ _ _ v w c r q s u t b))
  have sub : P.map g ⊆ pop n := by
    intro d hd;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨a,b⟩,c,u⟩ := p x hx
    exact (popSpec _ _).mpr (v _ _ a b c u)
  have h := nd.length_le_of_subset sub
  unfold P at h;rw [List.length_map,productLength,List.length_range] at h
  rw [pop,List.length_map] at h;exact h
def fill (s : Nat) : D → D
| [] => []
| (l,a)::d => (l+s,a)::d
theorem fillOk {s l a t} (v : shape ((l,a)::t)) :
    shape (fill s ((l,a)::t)) ∧ cost (fill s ((l,a)::t))=cost ((l,a)::t)+s := by
  rw [shape] at v
  rw [fill,shape,cost,cost,List.length_cons,List.length_cons,wt,wt]
  simp only [qty,Nat.one_mul];exact ⟨⟨⟨by omega,by omega⟩,v.2⟩,by omega⟩
def injectD (m B k n : Nat) (d : D) (q : Nat) :=
  fill (n-cost (pack m B k d q)) (pack m B k d q)
theorem unfill {s t a b : Nat} {u v : D}
    (e : fill s (pair a 0::u)=fill t (pair b 0::v)) :
    pair a 0::u=pair b 0::v := by
  simp only [fill,List.cons.injEq,Prod.ext_iff,pair] at *
  exact ⟨⟨by omega,e.1.2⟩,e.2⟩
theorem density {m B k n : Nat} {f : D → Prop} (p : 0<B) (hk : 0<k)
    (big : 4*(scale m B*k)*(scale m B*k)≤n)
    (test : ∀ d, shape d → f d → narrow m (4*k) d) :
    freq n f * B^k ≤ (parts n).length := by
  apply many (injectD m B k n)
  · intro d i s c a _
    have b := fitsBudget p hk (test _ s a) (by rwa [c]) i
    have u := packed (m:=m) (B:=B) (k:=k) (i:=i) s
    unfold injectD
    cases k with
    | zero => omega
    | succ k =>
      rw [pack] at u b ⊢
      obtain ⟨v,e⟩ := fillOk (s:=n-cost (pack m B (k+1) d i)) u
      rw [pack] at e v
      simp only [pair] at e v b ⊢
      exact ⟨v,e.trans (by omega)⟩
  · intro d e i j s t _ _ a b x y z
    apply unpack s t (test _ s a) (test _ t b) x y
    cases k with
    | zero => omega
    | succ k => unfold injectD at z;rw [pack,pack] at z ⊢;exact unfill z
theorem exponential {h : Int} (hp : h=2 ∨ h=3) (n k : Nat) (hk : 0<k)
    (big : 4*(scale 14 2*k)*(scale 14 2*k)≤n) :
    freq n (fun d => ¬live h d) * 2^k ≤ (parts n).length :=
  density (by decide) hk big (fun _ s a => failure hp s a _)
#print axioms exponential
