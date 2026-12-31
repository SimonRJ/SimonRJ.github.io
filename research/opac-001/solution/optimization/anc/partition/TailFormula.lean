import TailDyson
import TailPacked
import DissectWinExpand

namespace OPAC.Tail.Formula
open OPAC.Dissect
open OPAC.Crank.Op

def pz (n : Int) : Int := if n<0 then 0 else P n.toNat
def B (n : Int) (m : Nat) : Int := if n<0 then 0 else (above n.toNat m).length

theorem nextB (n : Int) (m : Nat) (h : 0<n ∨ 0<m) :
    B n m=pz (n-m-1)-B (n-m-1) (m+3) := by
  unfold B pz
  by_cases e : n-m-1<0
  · rw [ite_eq_left e,ite_eq_left e]
    split
    · omega
    rw [noAbove _ _ (by omega) (by omega)]
    simp
  · rw [ite_eq_right e,ite_eq_right e,ite_eq_right (by omega)]
    rw [show (n-m-1).toNat=n.toNat-1-m by omega]
    have := recAbove n.toNat m (by omega)
    omega

def w (n m j : Nat) : Int := n-(j:Int)*m-j*(3*(j:Int)-1)/2

theorem move (n m j : Nat) : w n m (j+1)=w n m j-↑(m+3*j:Nat)-1 := by
  simp only [w,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  rw [show ((j:Int)+1)*(3*(j+1)-1)=j*(3*(j:Int)-1)+6*j+2 by grind,
    show ((j:Int)+1)*m=j*(m:Int)+m by grind]
  omega

theorem past (n m j : Nat) : w n m j ≤ (n:Int)-j := by
  induction j with
  | zero => simp [w]
  | succ j ih => rw [move];omega

theorem expandB (n m f j : Nat) (z : 0<n) (d : n<j+f) :
    sigma j*B (w n m j) (m+3*j) =
    total (List.range f) (fun r => sigma (j+r)*pz (w n m (j+r+1))) := by
  induction f generalizing j with
  | zero =>
    have t := past n m j
    simp [B,ite_eq_left (show w n m j<0 by omega),total]
  | succ f ih =>
    have h : 0<w n m j ∨ 0<m+3*j := by
      by_cases e : j=0
      · subst j;simp [w,z]
      · omega
    rw [nextB _ _ h,←move,Int.mul_sub]
    have q := ih (j+1) (by omega)
    rw [show m+3*(j+1)=m+3*j+3 by omega,
        show sigma (↑(j+1:Nat)) = -sigma j by unfold sigma;split <;> split <;> omega,
        Int.neg_mul] at q
    rw [List.range_succ_eq_map]
    simp only [total,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,Nat.add_zero,
      Nat.succ_eq_add_one,Int.natCast_add,Int.natCast_zero,Int.natCast_one,Int.add_zero] at q ⊢
    have g : (fun i : Nat => sigma ((j:Int)+(i+1))*pz (w n m (j+(i+1)+1))) = (fun i : Nat => sigma ((j:Int)+1+i)*pz (w n m (j+1+i+1))) := by funext i; rw [show (j:Int)+(i+1)=j+1+i by omega, show j+(i+1:Nat)=j+1+i by omega]
    rw [g]
    omega

theorem exactB (n m : Nat) (z : 0<n) :
    B n m=total (List.range (n+1)) (fun r => sigma r*pz (w n m (r+1))) := by
  simpa [show sigma 0=1 by decide,show w n m 0=n by simp [w]] using expandB n m (n+1) 0 z (by omega)


theorem exactRank (n m : Nat) (h : 0<n) :
    ordinary n m=total (List.range (n+1)) (fun r =>
      sigma r*(pz (w n m (r+1))-pz (w n m (r+1)-(r+1:Int)))) := by
  have v : ordinary n m=B n m-B n (m+1) := by
    have q := rankSplit n m
    simp [B,ordinary]
    omega
  rw [v,exactB _ _ h,exactB _ _ h,totalSub]
  apply totalBy
  intro i _
  rw [Int.mul_sub,show w n (m+1) (i+1)=w n m (i+1)-(i+1:Int) by
      simp only [w,Int.natCast_add,Int.natCast_one];grind]

theorem ordinaryTail (n m : Nat) (h : 4≤n) (e : n≤m) : ordinary n m=0 := by
  have v := rankSplit n m
  rw [noAbove n m e (by omega),List.length_nil] at v
  unfold ordinary;omega

theorem exactModified (n m : Nat) (h : 4≤n) :
    a n m=total (List.range (n+1)) (fun r =>
      sigma r*(pz (w n m (r+1))-pz (w n m (r+1)-(r+1:Int)))) +
    (if m=n-2 then 1 else 0) - (if m=n-1 then 1 else 0) := by
  rw [←exactRank _ _ (by omega)]
  by_cases e : m=n-2
  · subst m
    rw [lastTwo n h,ordinary,gap n h,List.length_nil];split <;> split <;> omega
  by_cases l : m=n-1
  · subst m
    have v := highRank n (n-1) (by omega) (by omega)
    rw [show n-1-(n-1)=0 by omega,show (bare 0).length=1 by decide +kernel] at v
    rw [outside _ _ h (by omega),v];split <;> split <;> omega
  rw [ite_eq_right e,ite_eq_right l,Int.add_zero,Int.sub_zero]
  by_cases z : n≤m
  · rw [outside _ _ h (by omega),ordinaryTail _ _ h z]
  rw [a,unchanged n m (by omega)];rfl

def restr (k : Nat) : S := fun n _ => if n<0 then 0 else Packed.restricted k n.toNat

theorem rec (k : Nat) : atom 0 (k+1:Nat) (restr (k+1))=restr k := by
  funext n i
  by_cases z : n<0
  · simp only [atom,restr,ite_eq_left z,ite_eq_left (show n-(k+1:Nat)<0 by omega)];omega
  simp only [atom,restr,ite_eq_right z]
  rw [Packed.restrictStep]
  by_cases v : k+1≤n.toNat
  · rw [ite_eq_left v,ite_eq_right (by omega),
      show (n-↑(k+1:Nat)).toNat=n.toNat-(k+1) by omega];omega
  rw [ite_eq_right v,ite_eq_left (by omega)]
  omega

theorem cancel (k : Nat) : E 0 k (restr k)=restr 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E,swapAtom,rec,ih]

theorem top (n : Nat) (e : 0<n) :
    total (Win.idx n) (fun i => sigma i*pz ((n:Int)-Franklin.pentWeight i))=0 := by
  have w := Win.eul n (restr n) n 0 (fun x k i => by simp [restr,k]) (by omega)
  rw [cancel] at w
  have u : restr 0 n 0=0 := by
    cases n with
    | zero => omega
    | succ n => simp [restr,Packed.restricted,enumP]
  rw [u] at w
  rw [w]
  apply totalBy
  intro x _
  have c := (Win.pentNN x).1
  simp only [restr,pz,Packed.restrictAll n _ (show ((n:Int)-Franklin.pentWeight x).toNat≤n by omega)]

#print axioms exactModified
#print axioms top


def signedRange (n : Nat) : List Int := 0 ::
  ((List.range n).map (fun i : Nat => -((i:Int)+1)) ++ (List.range n).map (fun i : Nat => (i:Int)+1))

theorem rangeMem (n : Nat) (x : Int) : x∈signedRange n ↔ -(n:Int)≤x ∧ x≤n := by
  simp only [signedRange,List.mem_cons,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (rfl|⟨a,r,e⟩|⟨a,r,e⟩) <;> omega
  intro h
  by_cases e : x=0
  · exact .inl e
  by_cases p : x>0
  · exact .inr (.inr ⟨(x-1).toNat,by omega,by omega⟩)
  exact .inr (.inl ⟨(-x-1).toNat,by omega,by omega⟩)

theorem rangeNodup (n : Nat) : (signedRange n).Nodup := by
  rw [signedRange,List.nodup_cons,List.nodup_append]
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rcases List.mem_append.mp e with v|v <;> obtain ⟨a,_,u⟩ := List.mem_map.mp v <;> omega
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne e => by apply ne;omega) List.nodup_range
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne e => by apply ne;omega) List.nodup_range
  · intro a b c d e
    obtain ⟨u,_,v⟩ := List.mem_map.mp b
    obtain ⟨q,_,w⟩ := List.mem_map.mp d
    omega

theorem sumTwo (l : List Nat) (f g : Nat → Int) :
    total l (fun r => f r+g r)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [total,List.map_cons,List.sum_cons] at *;omega

theorem euler (n : Nat) (h : 0<n) :
    (P n:Int)=total (List.range (2*n+1)) (fun i =>
      let r := (i:Int)+1
      sigma i*(pz ((n:Int)-r*(3*r-1)/2)+pz ((n:Int)-r*(3*r+1)/2))) := by
  let f := fun i : Int => sigma i*pz ((n:Int)-Franklin.pentWeight i)
  have u (i : Int) (e : f i≠0) : tri i≤n := by
    have z := (Win.pentNN i).2
    by_cases g : n-Franklin.pentWeight i<0
    · simp [f,pz,g] at e
    omega
  have s : total (signedRange (2*n+1)) f=0 := by
    rw [evaluate _ _ (rangeNodup _),←evaluate _ _ (Win.idxND n)]
    · exact top n h
    · exact fun i e => Win.idxMem (u i e)
    · intro i e
      have q := u i e
      have r := Win.bnd i
      rw [rangeMem]
      omega
  let l := List.range (2*n+1)
  have r : f 0+ (total l (fun i => f (-((i:Int)+1))) + total l (fun i => f ((i:Int)+1)))=0 := by
    simpa only [l,total,signedRange,List.map_cons,List.map_append,List.map_map,Function.comp_def,
      List.sum_cons,List.sum_append] using s
  have q : f 0=P n := by simp [f,Franklin.pentWeight,sigma,pz];omega
  rw [q,←sumTwo] at r
  rw [show (P n:Int) = -total l (fun i => f (-((i:Int)+1))+f ((i:Int)+1)) by omega]
  have negT (b : Nat → Int) : -total l b=total l (fun i => -b i) := by
    have t (s : List Nat) : -total s b=total s (fun i => -b i) := by
      induction s with
      | nil => rfl
      | cons j s ih => simp only [total,List.map_cons,List.sum_cons] at *;omega
    exact t l
  rw [negT]
  apply totalBy
  intro i _
  have m : sigma (-((i:Int)+1))= -sigma i := by unfold sigma;split <;> split <;> omega
  have a (x : Int) : Franklin.pentWeight (-x)=x*(3*x-1)/2 := by
    unfold Franklin.pentWeight;congr 1;grind
  have b (x : Int) : Franklin.pentWeight x=x*(3*x+1)/2 := by
    unfold Franklin.pentWeight;congr 1;grind
  dsimp only [f]
  rw [m,sigSucc,a,b]
  grind

#print axioms euler
end OPAC.Tail.Formula
