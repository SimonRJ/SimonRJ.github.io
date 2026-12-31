import CoreLattice
namespace OPAC.Core.Charges

def beta (c : Five) := (1-(sign c.a-sign c.b+sign c.c-sign c.d+sign c.e))/4
def linear (c j : Five) :=
  sign c.a*j.a-sign c.b*j.b+sign c.c*j.c-sign c.d*j.d+sign c.e*j.e
def bgTheta (a j : Five) := beta a.charge+linear a.charge j

theorem localBG (c j : Int) :
    2*(lower c j-upper c j)=1-sign c+4*(sign c*j) := by
  unfold upper lower sign
  split <;> simp <;> omega

theorem checker_join (c j : Five) (h : c.sum=0) :
    checker (join c j)=beta c + linear c j := by
  have t := ten_join c j
  have := localBG c.a j.a
  have := localBG c.b j.b
  have := localBG c.c j.c
  have := localBG c.d j.d
  have := localBG c.e j.e
  simp only [ten,checker,join,beta,linear] at t ⊢
  omega

abbrev Point := Five × Five
def onLattice (n : Nat) (p : Point) :=
  p.1.sum=1 ∧ 5*(p.1.Q+p.2.energy)=(n:Int)+1
def statistics (p : Point) : Key := (bgTheta p.1 p.2,p.1.L)
def vectorOf (p : Point) := join p.1.charge p.2
def coords (v : Vector) : Point := ((project v).alpha,residual v)
def pointOf (x : Shape) := coords (d x.sum x)

theorem coords_congr {v w : Vector} (h : ∀ i, i<10 → v i=w i) :
    coords v=coords w := by
  simp only [coords,project,residual,five]
  simp only [show 0+5=5 by decide,show 1+5=6 by decide,show 2+5=7 by decide,
    show 3+5=8 by decide,show 4+5=9 by decide]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),
    h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide)]

theorem coords_back {p : Point} (h : p.1.sum=1) : coords (vectorOf p)=p := by
  rw [coords,vectorOf,(split_join ..).1,(split_join ..).2,p.1.back h]

theorem pointOf_eq {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m) :
    pointOf x=coords (d m x) :=
  coords_congr (d_independent v (by have := len_le_sum v;omega) l)

theorem projected {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) (r : x.sum%5=4) :
    (pointOf x).1.sum=1 ∧ (pointOf x).1.charge=project (d m x) ∧
    (pointOf x).1.L=crank x := by
  obtain ⟨a,b,s,u,t,g,w,p,k,f,z,y⟩ := crank_spec x r
  let A : Five := ⟨a,b,s,u,t⟩
  have h : A.sum=1 := g
  have e : project (d m x) = A.charge := by
    have d0 := chargeContent v l c 0 (by decide)
    have d1 := chargeContent v l c 1 (by decide)
    have d2 := chargeContent v l c 2 (by decide)
    have d3 := chargeContent v l c 3 (by decide)
    have d4 := chargeContent v l c 4 (by decide)
    have o : content 5 x=content 0 x := period x 0
    simp only [Nat.reduceAdd] at d0 d1 d2 d3 d4
    simp only [project,Five.charge,A,Five.mk.injEq]
    omega
  rw [pointOf_eq v l,coords,e,A.back h]
  exact ⟨h,rfl,y.symm⟩

theorem point_inverse {m : Nat} {x : Shape} (v : IsPart x) (l : x.length≤10*m)
    (c : Closed (beads x)) (r : x.sum%5=4) (i : Nat) (u : i<10) :
    vectorOf (pointOf x) i=d m x i := by
  rw [vectorOf,(projected v l c r).2.1,pointOf_eq v l]
  exact join_split _ i u

theorem from_core {n : Nat} (h : n%5=4) {x : Shape} (m : x∈cores n) :
    onLattice n (pointOf x) ∧ statistics (pointOf x)=stamp x := by
  obtain ⟨⟨v,e⟩,c⟩ := (coreSpec ..).mp m
  have l : x.length≤10*n := by have := len_le_sum v;omega
  have r : x.sum%5=4 := e ▸ h
  obtain ⟨a,_,w⟩ := projected v l c r
  have s : size (vectorOf (pointOf x))=size (d n x) :=
    tenCongr (by intro i u;rw [point_inverse v l c r i u])
  have b : checker (vectorOf (pointOf x))=checker (d n x) := by
    unfold checker
    rw [point_inverse v l c r 0 (by decide),point_inverse v l c r 2 (by decide),
      point_inverse v l c r 4 (by decide),point_inverse v l c r 6 (by decide),
      point_inverse v l c r 8 (by decide)]
  rw [vectorOf,size_lattice _ _ a,←chargeSize v l c,e] at s
  rw [vectorOf,checker_join _ _ (Five.zero _),←chargeBG v l c] at b
  exact ⟨⟨a,by omega⟩,Prod.ext b w⟩

theorem onto {n : Nat} {p : Point} (h : onLattice n p) :
    ∃ x ∈ cores n, pointOf x=p := by
  let v := vectorOf p
  have z : ten v=0 := (ten_join ..).trans (Five.zero _)
  obtain ⟨m,b⟩ := levelBound v
  obtain ⟨a,t,c,g⟩ := reconstructSpec z b
  have size_eq : size (d m (reconstruct m v))=size v :=
    tenCongr (by intro i u;rw [g i u])
  have u : size v=(n:Int) := by
    unfold v vectorOf
    rw [size_lattice _ _ h.1]
    have := h.2
    omega
  exact ⟨_,(coreSpec ..).mpr ⟨⟨a,Int.ofNat_inj.mp ((chargeSize a t c).trans
    (size_eq.trans u))⟩,c⟩,(pointOf_eq a t).trans ((coords_congr g).trans (coords_back h.1))⟩

theorem injective {n : Nat} (h : n%5=4) {x y : Shape} (u : x∈cores n) (w : y∈cores n)
    (g : pointOf x=pointOf y) : x=y := by
  obtain ⟨⟨v,e⟩,a⟩ := (coreSpec ..).mp u
  obtain ⟨⟨r,s⟩,b⟩ := (coreSpec ..).mp w
  have t : x.length≤10*n := by have := len_le_sum v;omega
  have f : y.length≤10*n := by have := len_le_sum r;omega
  apply sameCharges v t a r f b
  intro i k
  rw [←point_inverse v t a (by omega) i k,←point_inverse r f b (by omega) i k,g]

#print axioms from_core
#print axioms onto
#print axioms injective
end OPAC.Core.Charges
