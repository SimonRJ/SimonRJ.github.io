import Transport
import CrossLaws
namespace OPAC.Grid
variable {p n : Nat} {x : Shape}
def validInput (p n : Nat) (r : Int) (x : Shape) := IsPart x ∧ x.sum=n ∧ rank x%p=r%p

theorem tree (p n : Nat) (r : Int) : Tree (2*n+1) (cap p n r) := by
  constructor
  · intro v h
    simp only [cap,walk,List.length_cons]
    conv => rhs; rw [show 2*n+1-v.length=2*n+1-(v.length+1)+1 by omega,mass]
  · intro v h;rw [cap,h,Nat.sub_self,mass];split <;> omega

theorem transfer (hp : p=5 ∨ p=7) {r t : Int} (e : cap p n r []=cap p n t [])
    (v : validInput p n r x) :
    validInput p n t (transport p n r t x) ∧ transport p n t r (transport p n r t x)=x := by
  obtain ⟨l,y,z⟩ := enc hp v.1 v.2.1 v.2.2
  obtain ⟨s,b,c⟩ := reversible (tree _ _ _) (tree _ _ _) e l y
  obtain ⟨a,m,w,f⟩ := dec hp s b
  simp only [transport,tableEq hp,f,c,z]
  exact ⟨⟨a,m,w⟩,trivial⟩
#print axioms transfer
end OPAC.Grid
