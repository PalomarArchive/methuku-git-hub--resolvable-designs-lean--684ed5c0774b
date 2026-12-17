module

public import ResolvableDesigns.GroupFrame

@[expose] public section
namespace Designs.Resolvable.Rectangles
open Finset
open scoped Classical
noncomputable section

open Routing
variable {U V W E : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype E]
  {G : Graph V E} {m : ℕ} {w : V × V → ℤ} {d : ℤ}
  {D : Frame V V} {P : U × W → V → V → ℤ}

abbrev positions (D : Frame V V) (U W : Type) [Fintype U] [Fintype W] :=
  assemble (fun i : U × W => D.map (fun x => (x,i.1)) (fun y => (y,i.2)))

omit [Fintype V] in
theorem lift_works (p : ∀ i, Renders D (P i)) : Renders (positions D U W) (place P) := by
  let part := fun (i : U × W) (x : V × U) (y : V × W) =>
    if (x.2,y.2) = i then P i x.1 y.1 else 0
  have h (i) : Renders (D.map (fun x => (x,i.1)) (fun y => (y,i.2))) (part i) := by
    apply (p i).inject (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e)
    · intro x y;simp [part]
    · rintro ⟨x,a⟩ ⟨y,b⟩ e
      have t : (a,b) = i := by by_contra v;exact e (by simp [part,v])
      subst i
      exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact (render_sum h).eq (by intro x y;simp [part,place])

omit [Fintype V] in
theorem lift_fee (D : Frame V V) (x : V × U) (y : V × W) :
    (positions D U W).fee x y = D.fee x.1 y.1 := by
  rw [positions,sum_fee,sum_eq_single (x.2,y.2)]
  · exact map_fee (f := fun v => (v,x.2)) (g := fun v => (v,y.2)) D
      (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e) x.1 y.1
  · intro i _ e
    apply map_fee_off
    apply not_and_or.mp
    rintro ⟨⟨a,h⟩,⟨b,j⟩⟩
    have hx : i.1 = x.2 := congrArg (fun v : V × U => v.2) h
    have hy : i.2 = y.2 := congrArg (fun v : V × W => v.2) j
    exact e (Prod.ext hx hy)
  · simp

theorem lift_partners (D : Frame V V) (y : V × W) :
    (partners (positions D U W) y).card ≤ Fintype.card V := by
  have s : partners (positions D U W) y ⊆
      univ.image (fun v : V => (v,y.2)) := by
    intro z m
    obtain ⟨i,h⟩ := sum_joint (mem_filter.mp m).2
    obtain ⟨v,u,l,k,_⟩ := map_joint h
    subst y z
    exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  exact (card_le_card s).trans (card_image_le.trans (le_of_eq card_univ))

end
end Designs.Resolvable.Rectangles
