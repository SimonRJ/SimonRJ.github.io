import Third
namespace OPAC
variable {X Y : Type}
theorem Small.sub {P Q : X → Prop} (s : Small P) (h : ∀ x,Q x → P x) : Small Q := by
  obtain ⟨l,t⟩ := s
  exact ⟨l,fun x v => t x (h x v)⟩

theorem Small.prod {P : X → Prop} {Q : Y → Prop} (a : Small P) (b : Small Q) :
    Small (fun x : X × Y => P x.1 ∧ Q x.2) := by
  obtain ⟨l,t⟩ := a
  obtain ⟨r,u⟩ := b
  exact ⟨l.flatMap (fun x => r.map (Prod.mk x)), fun (x,y) h =>
    List.mem_flatMap.mpr ⟨x,t x h.1,List.mem_map.mpr ⟨y,u y h.2,rfl⟩⟩⟩

end OPAC
