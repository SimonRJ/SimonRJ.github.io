import CoreEight
namespace OPAC.Core
open List

abbrev Desc (l : Shape) := l.Pairwise (· > ·)
def zeros (m : Nat) : Shape := List.replicate m 0
def base (m : Nat) := beads (zeros m)
def βset (h : Nat) (x : Shape) := beads (x ++ zeros (h-x.length))

theorem lenBeads (s : Shape) : (beads s).length=s.length := by
  induction s <;> simp_all [beads]
theorem lenBase (m : Nat) : (base m).length=m := by simp [base,lenBeads,zeros]
theorem nextBase (m : Nat) : base (m+1) = m :: base m := by
  simp [base,zeros,List.replicate_succ,beads]
theorem memBase (i m : Nat) : i ∈ base m ↔ i<m := by
  induction m with
  | zero => simp [base,zeros,beads]
  | succ m ih => rw [nextBase,List.mem_cons,ih];omega
theorem baseDesc (m : Nat) : Desc (base m) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [nextBase]
    exact List.pairwise_cons.mpr ⟨fun i h => (memBase ..).mp h,ih⟩
theorem descUnique {l : Shape} (h : Desc l) : l.Nodup :=
  List.Pairwise.imp (fun a => Nat.ne_of_gt a) h

theorem padded_mem (x : Shape) (m i : Nat) :
    i ∈ beads (x ++ zeros m) ↔ i<m ∨ ∃ b ∈ beads x, i=b+m := by
  induction x with
  | nil =>
    rw [List.nil_append,←show base m = beads (zeros m) from rfl,memBase]
    simp [beads]
  | cons a x ih =>
    simp only [List.cons_append,beads,List.mem_cons,ih,List.length_append,
      show (zeros m).length=m by simp [zeros]]
    grind

theorem βmem {x : Shape} {h i : Nat} :
    i ∈ βset h x ↔ i < h-x.length ∨ ∃ b ∈ beads x, i=b+(h-x.length) :=
  padded_mem x _ i
theorem βlen {x : Shape} {h : Nat} (u : x.length≤h) : (βset h x).length=h := by
  simp [βset,lenBeads,zeros];omega
theorem len_le_sum {x : Shape} {b : Nat} (u : Valid b x) : x.length ≤ x.sum := by
  induction x generalizing b with
  | nil => simp
  | cons a x ih =>
    obtain ⟨p,_,v⟩ := u
    have := ih v
    simp;omega
theorem βcons (x : Shape) (h a : Nat) (t : x.length≤h) :
    βset (h+1) (a::x) = (a+h) :: βset h x := by
  simp [βset,beads,zeros]
  omega
theorem βdesc {x : Shape} {b h : Nat} (p : Valid b x) (u : x.length≤h) :
    Desc (βset h x) := by
  induction x generalizing b h with
  | nil => exact baseDesc h
  | cons a x ih =>
    obtain ⟨g,_,v⟩ := p
    cases h with
    | zero => simp at u
    | succ h =>
      have t : x.length≤h := by simp at u;exact u
      rw [βcons x h a t]
      refine List.pairwise_cons.mpr ⟨?_,ih v t⟩
      intro y m
      rcases βmem.mp m with e|⟨j,jm,rfl⟩
      · omega
      · have := bnd _ _ v j jm
        omega

def decode : Shape → Shape
| [] => []
| b::l => if b ≤ l.length then [] else (b-l.length)::decode l

theorem decode_zero (n : Nat) : decode (base n)=[] := by
  cases n with
  | zero => rfl
  | succ m => rw [nextBase,decode,lenBase,ite_eq_left (by omega)]
theorem decode_β {x : Shape} {b h : Nat} (p : Valid b x) (u : x.length≤h) :
    decode (βset h x) = x := by
  induction x generalizing b h with
  | nil => exact decode_zero h
  | cons a x ih =>
    obtain ⟨g,_,v⟩ := p
    cases h with
    | zero => simp at u
    | succ h =>
      have t : x.length≤h := by simpa using u
      rw [βcons x h a t,decode,βlen t,ite_eq_right (by omega),ih v t]
      simp

theorem decodeSpec {l : Shape} (d : Desc l) (b : Nat) (g : ∀ t∈l, t<b) :
    l.length≤b ∧ Valid (b-l.length) (decode l) ∧ (decode l).length≤l.length ∧
    βset l.length (decode l)=l := by
  induction l generalizing b with
  | nil => exact ⟨by simp,True.intro,by simp [decode],rfl⟩
  | cons a l ih =>
    obtain ⟨q,v⟩ := List.pairwise_cons.mp d
    obtain ⟨t,s,w,y⟩ := ih v a q
    have p := g a (by simp)
    rw [decode,List.length_cons]
    split
    · rename_i r
      have u : decode l=[] := by
        generalize decode l = z at s ⊢
        cases z <;> simp [Valid] at * <;> omega
      rw [u] at y
      change base l.length=l at y
      refine ⟨by omega,True.intro,by simp,?_⟩
      change base (l.length+1)=a::l
      rw [nextBase,y,show l.length=a by omega]
    · refine ⟨by omega,⟨by omega,by omega,s⟩,by simp;omega,?_⟩
      rw [βcons _ _ _ w,y,show a-l.length+l.length=a by omega]

theorem decodeAll {l : Shape} (d : Desc l) :
    IsPart (decode l) ∧ (decode l).length≤l.length ∧ βset l.length (decode l)=l := by
  have g : ∀ t∈l, t<l.sum+1 := by
    intro t m
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    simp;omega
  obtain ⟨_,p,v,e⟩ := decodeSpec d _ g
  exact ⟨(cap p).1,v,e⟩

def Closed (l : Shape) : Prop := ∀ b∈l, 10≤b → b-10∈l
theorem closed_iff (h : Nat) (x : Shape) : Closed (βset h x) ↔ Closed (beads x) := by
  constructor
  · intro g b m k
    have w := g (b+(h-x.length)) (βmem.mpr (.inr ⟨b,m,rfl⟩)) (by omega)
    rcases βmem.mp w with w|⟨a,p,e⟩
    · omega
    · rwa [show b-10=a by omega]
  · intro g b m k
    apply βmem.mpr
    rcases βmem.mp m with w|⟨a,p,e⟩
    · left;omega
    · by_cases u : a<10
      · left;omega
      · exact .inr ⟨a-10,g a p (by omega),by omega⟩

#print axioms decodeAll
#print axioms closed_iff
end OPAC.Core
