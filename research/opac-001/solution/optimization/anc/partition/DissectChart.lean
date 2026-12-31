import DissectBook
namespace OPAC.Core.Charges.Comp.LP
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def book (p e : Bool) := if p then bookBA else if e then bookAE else bookCA
theorem tests (p e : Bool) (c : e=true → p=false) (i : Nat) (a : i<343) :
    let b := book p e
    let z := base p i
    let y := pick b i
    free e y ∧ bg (tp p e y.1) (ta e y.1) y.2.1=bg (!p) true z ∧
    wt y.2=tt e y.1 (z.energy+1) ∧ undo b y=i := by
  have h : check p e (book p e) = true := by
    cases p <;> cases e
    · exact checkCA
    · exact checkAE
    · exact checkBA
    · exact False.elim (by simp at c)
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr a))

theorem slide_bg (p a : Bool) (k : Int) (z : Five) :
    bg p a (slide p a k z) = bg p a z + 5*k := by
  cases p <;> cases a <;> simp [bg,slide,pol] <;> omega

theorem slide_en (p a : Bool) (k : Int) (z : Five) :
    (slide p a k z).energy = z.energy + (4*k*bg p a z-k + 10*k*k) := by
  cases p <;> cases a <;> simp [bg,slide,pol,Five.energy,Five.sq,Five.sum] <;> grind

theorem slide_add (p a : Bool) (k l : Int) (z : Five) :
    slide p a k (slide p a l z)=slide p a (k+l) z := by
  simp only [slide,Five.mk.injEq];grind

theorem slide_inj (p a : Bool) (k : Int) {x y : Five} (e : slide p a k x=slide p a k y) : x=y := by
  cases x;cases y;simp only [slide,Five.mk.injEq] at e ⊢;omega

def coord (p : Bool) (x : Obj) : Nat :=
  let k := center p x
  ((x.1.a-k+3)*49+(x.1.c-k+3)*7+(x.1.e-k+3)).toNat
def layer (p : Bool) (x : Obj) : Int := (bg (!p) true x.1)/5

theorem chart (p : Bool) (x : Obj) (d : deficit x) (n : near p x) :
    coord p x<343 ∧ x.1=slide (!p) true (layer p x) (base p (coord p x)) := by
  let k := center p x
  let i := coord p x
  have a : i<343 := by unfold i coord;unfold near at n;dsimp at n ⊢;omega
  have r : x.1=slide (!p) true k (row i) := by
    have u : 0≤(x.1.a-k+3)*49+(x.1.c-k+3)*7+(x.1.e-k+3) := by
      unfold k;unfold near at n;dsimp at n;omega
    have h : (i:Int)=(x.1.a-k+3)*49+(x.1.c-k+3)*7+(x.1.e-k+3) := Int.toNat_of_nonneg u
    have z := d.1
    cases x with | mk y s =>
     cases y
     cases p <;> simp [near,k,center,pol,Odd.D,slide,row] at h z n ⊢ <;> omega
  have b : layer p x=bg (!p) true (row i)/5+k := by
    rw [layer,r,slide_bg];omega
  exact ⟨a,by rw [base,b,slide_add,show bg (!p) true (row i)/5+k+ -(bg (!p) true (row i)/5)=k by omega];exact r⟩

#print axioms chart
#print axioms tests
end OPAC.Core.Charges.Comp.LP
