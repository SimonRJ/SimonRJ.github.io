import Price
namespace OPAC.Engine
open OPAC.Port OPAC.Fibre OPAC.Variation.Perm
noncomputable section
open Classical
theorem uniqueTag (l : List Block) (d : distinct l) (b c : Block) (m : b∈l) (n : c∈l)
    (i : b.i=c.i) (e : b.bent=c.bent) : b=c := by
  have t : tag b=tag c := Prod.ext i e
  induction l with
  | nil => simp at m
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp (show (tag a::l.map tag).Nodup from d)
    rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|v
    · rfl
    · exact (p (List.mem_map.mpr ⟨c,v,t.symm⟩)).elim
    · exact (p (List.mem_map.mpr ⟨b,u,t⟩)).elim
    · exact ih q u v

theorem smaller {X Y : Type} (l : List X) (d : l.Nodup) (r : List Y) (R : X → Y → Prop)
    (u : ∀ x∈l, ∃ y∈r, R x y)
    (v : ∀ x z y, R x y → R z y → x=z) : l.length≤r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨y,m,t⟩ := u x (by simp)
    have g := ih b (r.erase y) (by
      intro z e
      obtain ⟨p,q,w⟩ := u z (by simp [e])
      have ne : p≠y := by intro j;subst p;exact a ((v x z y t w).symm ▸ e)
      exact ⟨p,(List.mem_erase_of_ne ne).mpr q,w⟩)
    rw [List.length_erase_of_mem m] at g
    have := List.length_pos_of_mem m
    simp;omega

theorem posValue (h : Nat) (l : List Block) (b : Block) (w : Int) (a : Nat) :
    value (position h l b w a)=w := by
  simpa only [position,value,Bool.bne_false,Bool.false_eq_true,↓reduceIte] using tagged b w a false

namespace Setting
variable {n h : Nat} {r : Bool} (s : Setting r n h)
include s
theorem wtAddr (x : Part n) : (world r s.big).wt x=value (address r n x.val) := by
  rw [←pathWt, path,rawWeight _ _ _ x.property.1 s.big,address,readWeight _ _ _ x.property.1 s.big]

theorem spread : Spread (world r s.big) s.perm (modulus h+1) := by
  intro x i
  obtain ⟨b,m,a,v,w,g,e⟩ := s.covered x
  rw [s.wtAddr,s.wtAddr]
  change value (address r n (Fibre.run (s.act true) x i).val)-value (address r n x.val)≤modulus h+1
  rw [s.travel _ _ m _ v _ g e,←e,posValue,posValue]
  have q := hits h b (w+i)
  unfold includes at q g
  unfold modulus Variation.Perm.period
  dsimp only at q g
  split at q <;> split at g <;> omega

theorem jumps : Jumps (world r s.big) s.perm (modulus h+1) := by
  intro x
  have a := s.spread x 1
  have b := s.spread (s.perm.g x) 1
  simp only [Fibre.run,s.perm.right] at a b
  have c := s.spread (s.perm.f x) ((Variation.Perm.period h)-1)
  have t : Fibre.run s.perm.f (s.perm.f x) (Variation.Perm.period h-1)=x := by
    have aux (i : Nat) : Fibre.run s.perm.f (s.perm.f x) i=Fibre.run s.perm.f x (i+1) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Fibre.run,ih];rfl
    rw [aux,Nat.sub_add_cancel (by unfold Variation.Perm.period;omega),s.laws.cycle]
  rw [t] at c;omega

theorem large (x : Part n) (u : diff (world r s.big) s.perm x=modulus h+1) :
    ∃ b∈board r n h, b.bent=true ∧ ∃ a, a<b.count ∧
    position h (board r n h) b (b.i-h-1) a=address r n x.val := by
  obtain ⟨b,m,a,v,w,g,e⟩ := s.covered x
  unfold diff at u
  rw [s.wtAddr,s.wtAddr] at u
  change value (address r n (s.act true x).val)-_=modulus h+1 at u
  rw [s.actAddr,←e,rotate h s.pos (board r n h) (distinctDeck _ _ _) s.bal.1 _ m _ g _ v,
    posValue,posValue] at u
  have q := hits h b (w+deltaStep true)
  unfold includes at q g
  unfold modulus Variation.Perm.period at u
  dsimp only at q g
  have := s.pos
  have z : b.bent=true ∧ b.i-h-1=w := by
    cases j : b.bent <;> simp [j] at q g ⊢ <;> omega
  exact ⟨b,m,z.1,a,v,by rw [z.2,e]⟩
end Setting
end
end OPAC.Engine
