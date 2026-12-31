import TailPlan

/-! The two branches of the tail injection and their common inverse.
All lists are already in decreasing order. No sorting or enumerating the
source and target is needed. -/
namespace OPAC.Tail

def Target (t : Nat) (x : Shape) :=
  IsPart x ∧ x.sum=t ∧ 1 ∉ x ∧ ∃ a xs, x=a::a::xs

def body (t : Nat) (p : Plan) (d : Digits) :=
  fill p.a (t-((payload p d).sum+2*p.top)) (payload p d)

def sealShape (t : Nat) (p : Plan) (d : Digits) : Shape := p.top::p.top::body t p d

def extract (p : Plan) (xs : Shape) : Digits := fun i =>
  if 1≤i ∧ i≤p.l ∧ i≠p.j then pull p.sm xs i else 0

def restore (N : Nat) (p : Plan) (f : Digits) : Digits := fun i =>
  if i=p.j then ((N-p.l*p.l)/2-wt f p.l)/p.j else f i

def unpack (N : Nat) (xs : Shape) :=
  let p := readPlan (width xs)
  let f := extract p xs.tail.tail
  rebuild p.l (restore N p f)

theorem sealed {t l : Nat} {p : Plan} {d : Digits} (g : Ready t l d p) :
    Target t (sealShape t p d) ∧ 28≤width (sealShape t p d) ∧
    ∀ i, i<p.a → (body t p d).count i=(payload p d).count i := by
  have b : p.sm=false → blank d p.j 1=0 := by
    intro w;rw [g.big w];simp [blank]
  have u : Wall p.a (payload p d) := by
    unfold payload
    apply liftWall (storeWall _ _ _ b)
    rw [g.len]
    exact Nat.le_of_lt g.bound
  have r := g.room
  obtain ⟨v,e,c⟩ := fillSpec (r:=t-((payload p d).sum+2*p.top)) u g.enough (by omega)
  have w : Wall p.top (body t p d) := liftWall v g.top
  have a := g.tall
  have h := addRow (addRow w (Nat.le_refl _) (by omega)) (Nat.le_refl _) (by omega)
  refine ⟨⟨h.1,?_,h.2,_,_,rfl⟩,a,c⟩
  rw [sealShape,List.sum_cons,List.sum_cons,body,e]
  omega

theorem payloadRead {t l : Nat} {p : Plan} {d : Digits} (g : Ready t l d p)
    (bd : Bounded l d) : extract p (body t p d) = blank d p.j := by
  have c := (sealed g).2.2
  have b : p.sm=false → blank d p.j 1=0 := by
    intro w;rw [g.big w];simp [blank]
  funext i
  rw [extract]
  split
  · rename_i h
    have e : ceiling p.sm i<p.a := by
      have v := g.bound
      have := g.len
      unfold ceiling at *
      cases gsmall : p.sm <;> simp [gsmall] at v ⊢ <;> omega
    have q : pull p.sm (body t p d) i=pull p.sm (payload p d) i := by
      unfold pull
      unfold ceiling at e
      split
      · rename_i k
        rw [ite_eq_left k] at e
        rw [c (2*i) (by omega),c (2*i+1) e]
      · rename_i k
        rw [ite_eq_right k] at e
        rw [c i e]
    rw [q]
    exact pullStore p.sm (blank d p.j) p.l i b h.1 h.2.1
  · rename_i h
    rw [blank]
    split
    · rfl
    · have u := g.len
      by_cases v : i=0
      · subst i;exact bd.1.symm
      · exact (bd.2 i (by omega)).symm

theorem digitRead {N t l : Nat} {p : Plan} {d : Digits} (g : Ready t l d p)
    (bd : Bounded l d) (size : N=l*l+2*wt d l) :
    restore N p (extract p (body t p d)) = d := by
  rw [payloadRead g bd]
  have e := blankCost d p.j l g.pos
  rw [ite_eq_left g.le] at e
  funext i
  rw [restore,g.len]
  split
  · rename_i h
    subst i
    rw [show (N-l*l)/2-wt (blank d p.j) l=p.j*d p.j by omega]
    exact Nat.mul_div_cancel_left _ g.pos
  · rename_i h
    simp [blank,h]

def encode (t : Nat) (x : Shape) : Shape :=
  let z := diag x.length x
  sealShape t (plan z.len z.d) z.d

theorem injection {N t : Nat} (hi : 16000≤N) (lo : N≤2*t+24)
    (x : Shape) (v : IsPart x) (s : conjugate x=x) (e : x.sum=N) :
    Target t (encode t x) ∧ 28≤width (encode t x) ∧ unpack N (encode t x)=x := by
  let z := diag x.length x
  have g : Coordinates x z := coordinates x.length x v s (Nat.le_refl _)
  have q : N=z.len*z.len+2*wt z.d z.len := e.symm.trans g.size
  have h := feasible hi lo q
  have r := sealed h
  refine ⟨r.1,r.2.1,?_⟩
  let p := plan z.len z.d
  change rebuild (readPlan p.top).l
    (restore N (readPlan p.top) (extract (readPlan p.top) (body t p z.d)))=x
  have b : readPlan p.top=p := h.back
  rw [b,digitRead h g.bound q,h.len,g.inverse]

theorem injective {N t : Nat} (hi : 16000≤N) (lo : N≤2*t+24)
    {x y : Shape} (v : IsPart x) (s : conjugate x=x) (e : x.sum=N)
    (w : IsPart y) (a : conjugate y=y) (f : y.sum=N)
    (k : encode t x=encode t y) : x=y := by
  have p := (injection hi lo x v s e).2.2
  have q := (injection hi lo y w a f).2.2
  rw [k,q] at p
  exact p.symm

/-- The missed witness is all twos for even weight. At odd weight
use three threes, followed by twos. -/
def missed (t : Nat) : Shape :=
  if t%2=0 then 2::2::List.replicate ((t-4)/2) 2
  else 3::3::3::List.replicate ((t-9)/2) 2

theorem missedSpec (t : Nat) (h : 8≤t) :
    Target t (missed t) ∧ width (missed t)<28 := by
  have u (k : Nat) : Wall 2 (List.replicate k 2) := by
    simpa using addCopies (x:=[]) (a:=2) (b:=2) k
      ⟨trivial,by simp⟩ (Nat.le_refl 2) (Nat.le_refl 2)
  rw [missed]
  split
  · have w := addRow (addRow (u ((t-4)/2)) (Nat.le_refl 2) (by decide))
        (Nat.le_refl 2) (by decide)
    refine ⟨⟨w.1,?_,w.2,_,_,rfl⟩,by change 2<28;omega⟩
    rw [List.sum_cons,List.sum_cons,List.sum_replicate_nat]
    omega
  · have v := liftWall (u ((t-9)/2)) (show 2≤3 by decide)
    have w := addRow (addRow (addRow v (Nat.le_refl 3) (by decide))
      (Nat.le_refl 3) (by decide)) (Nat.le_refl 3) (by decide)
    refine ⟨⟨w.1,?_,w.2,_,_,rfl⟩,by change 3<28;omega⟩
    rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_replicate_nat]
    omega

#print axioms injection
#print axioms injective
#print axioms missedSpec
end OPAC.Tail
