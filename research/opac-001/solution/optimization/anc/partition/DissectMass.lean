import DissectSum
namespace OPAC.Dissect
noncomputable section
open Port (G geo geoSmall)
open Slot Lattice
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def isQ (g : G) := g.1
def isD (g : G) := !g.1

theorem equalMass (N : Int) : mass N isQ = mass N isD := by
  have z := unmarked N
  unfold mass
  apply Int.sub_eq_zero.mp
  rw [totalSub]
  refine Eq.trans ?_ z
  unfold coeff rowsAt
  rw [List.map_map]
  apply totalBy
  intro x hx
  simp only [Function.comp_apply,isQ,isD]
  rw [exactWt N x ((enumMem _ _).mp hx)]
  rcases x with ⟨f,a,b⟩
  cases f <;> simp [sign,pt]

theorem pureP7 (N : Int) (h : N%7=8%7) :
    mass N isD = eulerSquare 49 (N-8) := by
  let u (x : Pair) : G := (false,1+7*x.1,1+7*x.2)
  let v (g : G) : Pair := (g.2.1/7,g.2.2/7)
  rw [transfer N isD u v]
  · apply extEval
    rintro ⟨a,b⟩
    obtain ⟨eq,sg⟩ := center7 a b
    simp only [u,geoMass,atN,Bool.false_eq_true,↓reduceIte,eq,sg]
    unfold D pent
    congr 1 <;> first | grind | (apply propext;grind)
  · intro x;apply Prod.ext <;> simp [u,v] <;> omega
  · rintro ⟨f,a,b⟩ e l
    simp [isD] at l;subst f
    have eq : D a b=N := e
    obtain ⟨x,y⟩ := pureD a b (by rw [eq,h])
    simp [u,v];omega
  · intros;rfl

theorem squareEval (N : Int) : mass N isD = eulerSquare 1 N := by
  rw [transfer N isD (fun x => (false,x)) Prod.snd]
  · apply extEval
    rintro ⟨a,b⟩
    have e : D a b=pent a+pent b := by unfold D pent;grind
    simp [geoMass,e]
  · intros;rfl
  · rintro ⟨f,a,b⟩ _ v;cases f <;> simp [isD] at *
  · intros;rfl

theorem pureP5 (N : Int) (h : N%5=4) :
    mass N isQ = -eulerSquare 25 (N-4) := by
  let u (x : Pair) : G := (true,-1-5*x.1,-1-5*x.2)
  let v (g : G) : Pair := ((-1-g.2.1)/5,(-1-g.2.2)/5)
  rw [transfer N isQ u v]
  · by_cases ht : (N-4)%25=0
    · let M := (N-4)/25
      have cut (a : Int) : 4+25*a=N ↔ a=M := by unfold M;omega
      have cut' (a : Int) : 25*a=N-4 ↔ 1*a=M := by unfold M;omega
      have l : eulerSquare 25 (N-4)=eulerSquare 1 M := by
        apply extEval;intro x;simp only [atN,cut']
      rw [l,←squareEval,←equalMass]
      rw [transfer M isQ (fun x => (true,x)) Prod.snd (by intros;rfl)
        (by rintro ⟨f,a,b⟩ _ v;cases f <;> simp [isQ] at *) (by intros;rfl)]
      let w := fun x : Pair => geoMass M (true,x)
      have f : finite w := by
        apply inList (enum (geoSmall M)) (geoMass M) (fun x => (true,x)) Prod.snd (by intros;rfl)
        intro y j;exact (enumMem _ _).mpr (active _ _ j)
      have neg : evalZ (fun x => -w x) = -evalZ w := by
        simpa using evalLinear (-1) 0 w w f f
      rw [←neg]
      apply extEval
      rintro ⟨a,b⟩
      obtain ⟨e,s⟩ := center5 a b
      simp only [u,geoMass,atN,w,↓reduceIte,e,s,cut];split <;> simp
    · have zero : evalZ (fun _ : Pair => (0:Int))=0 := by
        rw [←evaluate (fun _ : Pair => (0:Int)) [] (by simp) (by simp)];rfl
      have l : eulerSquare 25 (N-4)=0 := by
        rw [←zero];apply extEval
        intro x;unfold atN;split <;> omega
      rw [l, Int.neg_zero, ←zero]
      apply extEval
      rintro ⟨a,b⟩
      simp only [u,geoMass,atN,↓reduceIte,(center5 a b).1];split <;> omega
  · intro x;apply Prod.ext <;> simp [u,v] <;> omega
  · rintro ⟨f,a,b⟩ e l
    simp [isQ] at l;subst f
    have eq : Q a b=N := e.2
    obtain ⟨x,y⟩ := pureQ a b (by rw [eq,h])
    simp [u,v];omega
  · intros;rfl
