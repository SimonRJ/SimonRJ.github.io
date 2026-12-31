import MixedNetwork
namespace OPAC.Mixed
open Lattice (T)
open Node
open Network (bits everyBit)

def listings (r : Nat) : List Node :=
  ((box r).flatMap fun m => (shapes r).flatMap fun x =>
    [low m x,high m x,mid m x]) ++
  (bits.flatMap fun s => bits.flatMap fun t => (box r).map (lat s t))

theorem entry {r : Nat} {m : Int} {x : Shape} (v : IsPart x)
    (a : -(r:Int) ≤ m) (b : m ≤ r) (l : x.sum ≤ r) :
    low m x ∈ listings r ∧ high m x ∈ listings r ∧ mid m x ∈ listings r := by
  have g (y : Node) (h : y ∈ [low m x,high m x,mid m x]) : y ∈ listings r :=
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨m,boxSpec a b,List.mem_flatMap.mpr
       ⟨x,shapesSpec v l,h⟩⟩))
  exact ⟨g _ (by simp),g _ (by simp),g _ (by simp)⟩

def fiber (k i n : Int) (x : Node) := valid k i x ∧ price k i x = n
theorem small {k : Int} (ok : OK k) (i n : Int) : Small (fiber k i n) := by
  let r := n.natAbs+(n+step k i).natAbs+3
  refine ⟨listings r,?_⟩
  have v : n+3 ≤ (r:Int) := by unfold r;omega
  have w : n+step k i+3 ≤ r := by unfold r;omega
  rintro x ⟨g,h⟩
  cases x with
  | low m x =>
    have := triangleBounds m
    rw [price] at h
    apply (entry g.1 (m:=m) (r:=r) ?_ ?_ ?_).1
    all_goals rcases ok with rfl | rfl <;> unfold d at h <;> omega
  | high m x =>
    have := triangleBounds (m+d k)
    have e := raw k i m x.sum
    rw [price] at h
    apply (entry g.1 (m:=m) (r:=r) ?_ ?_ ?_).2.1
    all_goals rcases ok with rfl | rfl <;> simp only [d] at * <;> omega
  | mid m x =>
    have := triangleBounds (m+d k)
    have e := raw k i m x.sum
    rw [price] at h
    apply (entry g (m:=m) (r:=r) ?_ ?_ ?_).2.2
    all_goals rcases ok with rfl | rfl <;> simp only [d] at * <;> omega
  | lat s t b =>
    obtain ⟨p,l,u⟩ := g
    have := heightBound (t:=t) ok p l u
    rw [price,cost] at h
    have le : b ≤ r := by split at h <;> omega
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,everyBit _,List.mem_flatMap.mpr
      ⟨t,everyBit _,List.mem_map.mpr ⟨b,boxSpec (by omega) le,rfl⟩⟩⟩))

instance (k i : Int) (x : Node) : Decidable (valid k i x) := by
  cases x <;> simp only [valid] <;> infer_instance
instance (k i n : Int) : DecidablePred (fiber k i n) := fun x => by unfold fiber;infer_instance

def ext (k i n : Int) (x : Node) := fiber k i n x ∧ mirror k i x=x
def path {k : Int} (ok : OK k) (i n : Int) : Match (ext k i n) (sign k i) := by
  apply matchSplice _ _ (main k i) _ (small ok i n)
  · rintro x ⟨v,h⟩
    obtain ⟨u,r,w,c⟩ := primary ok i x v
    exact ⟨⟨u,w.trans h⟩,r,c⟩
  · rintro x ⟨v,h⟩
    obtain ⟨u,r,w,c⟩ := secondary k i x v
    exact ⟨⟨u,w.trans h⟩,r,c⟩

-- A coefficient has one record per partition and theta index, or one
-- record per lattice index and binomial tag. The power i is external.
inductive Term where
 | f (m : Int) (x : Shape)
 | h (b : Int) (t : Bool)
deriving DecidableEq
open Term

def slice (k i n : Int) : Term → Prop
| f m x => IsPart x ∧ Intervals.reduced k m (rank x) i ∧ k*T m + 2*d k*x.sum=n
| h b t => 0 ≤ b ∧ left k b ≤ i ∧ i ≤ right k b ∧ height k i b t=n

def color (k i : Int) : Term → Int
| f m _ => m
| h b t => parity k i b t

def obs (k i n : Int) (y : Bool × Term) :=
  if y.1 then slice k (i-1) (n+step k i) y.2 else slice k i n y.2
def signed (k i : Int) (y : Bool × Term) :=
  color k (power y.1 i) y.2 + if y.1 then d k else 0

def send (k : Int) : Bool × Term → Node
| (false,f m x) => low m x
| (true,f m x) => high (m-d k) x
| (s,h b t) => lat s t b

def ret (k : Int) : Node → Bool × Term
| low m x => (false,f m x)
| high m x => (true,f (m+d k) x)
| mid m x => (false,f m x)
| lat s t b => (s,h b t)

theorem eLow (k i n m : Int) (x : Shape) :
    ext k i n (low m x) ↔ slice k i n (f m x) := by
  simp only [ext,fiber,valid,mirror,price,slice,Intervals.reduced]
  split <;> grind

theorem eHigh {k : Int} (ok : OK k) (i n m : Int) (x : Shape) :
    ext k i n (high m x) ↔ slice k (i-1) (n+step k i) (f (m+d k) x) := by
  have eq := raw k i m x.sum
  have lo : i-1-k*(m+d k)=i-k*m-3 := by
    rcases ok with rfl | rfl <;> unfold d <;> omega
  have hi : i-1-k*(1-(m+d k))= i-k*(1-m-2*d k)-3 := by
    rcases ok with rfl | rfl <;> unfold d <;> omega
  simp only [ext,fiber,valid,mirror,price,slice,Intervals.reduced]
  split <;> grind

theorem eLat (k i n : Int) (s t : Bool) (b : Int) :
    ext k i n (lat s t b) ↔ obs k i n (s,h b t) := by
  cases s <;> simp [ext,fiber,valid,mirror,price,cost,power,obs,slice] <;> omega

theorem encode {k : Int} (ok : OK k) (i n : Int) (z : Bool × Term) (g : obs k i n z) :
    ext k i n (send k z) ∧ ret k (send k z)=z ∧ sign k i (send k z)%2=signed k i z%2 := by
  rcases z with ⟨s,⟨m,x⟩|⟨b,t⟩⟩
  · cases s
    · exact ⟨(eLow ..).mpr g,rfl,by simp [send,signed,sign,color]⟩
    · simp only [send,eHigh ok,ret,Int.sub_add_cancel,sign,signed,color,ite_true]
      exact ⟨g,True.intro,by omega⟩
  · cases s <;> exact ⟨(eLat ..).mpr g,rfl,rfl⟩

theorem decode {k : Int} (ok : OK k) (i n : Int) (x : Node) (v : ext k i n x) :
    obs k i n (ret k x) ∧ send k (ret k x) = x := by
  cases x with
  | low => exact ⟨(eLow ..).mp v,rfl⟩
  | high => exact ⟨(eHigh ok ..).mp v,by simp [ret,send]⟩
  | mid m x =>
    have g := v.2
    simp [mirror] at g;omega
  | lat s t b => cases s <;> exact ⟨(eLat ..).mp v,rfl⟩

def functional {k : Int} (ok : OK k) (i n : Int) : Match (obs k i n) (signed k i) :=
  transport _ (ext k i n) _ (sign k i) (send k) (ret k)
    (encode ok i n) (decode ok i n) (path ok i n)

instance (k i n : Int) (x : Term) : Decidable (slice k i n x) := by
  cases x <;> simp only [slice,Intervals.reduced] <;> infer_instance
instance (k i n : Int) (y : Bool × Term) : Decidable (obs k i n y) := by
  unfold obs;split <;> infer_instance

#print axioms functional
end OPAC.Mixed
