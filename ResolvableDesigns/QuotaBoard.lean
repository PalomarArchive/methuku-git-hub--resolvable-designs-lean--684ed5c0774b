module

public import ResolvableDesigns.MainBoard

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}

theorem Initial.remainder (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (layout : Layout W X Y B F) (flex : Flexible P W X Y) :
    Remainder D P (R ∪ P) (R \ selected G) W X (unused Y G) (f ⊔ given G) := by
  refine ⟨subset_union_right,sdiff_subset.trans subset_union_left,
    sdiff_subset.trans h.reserve,h.merged g layout,?_,?_,?_,?_⟩
  · intro i
    rw [cells_union]
    apply disjoint_union_left.mpr
    refine ⟨(layout.main i).mono_left (h.paint.fits_cells i),?_⟩
    apply Disjoint.mono_left (g.paint.fits_cells i)
    apply disjoint_union_left.mpr
    rw [h.holes]
    exact ⟨(layout.main i).mono_left sdiff_subset,(flex.away i).symm.mono_left (flex.sub i)⟩
  · intro i
    have a := union_subset_union (union_subset_union (h.covers g i)
      (Subset.refl (W i))) (Subset.refl (X i))
    rw [layout.all] at a
    exact Subset.antisymm (subset_univ _) a
  · exact fun i => sdiff_subset.trans (flex.sub i)
  · intro i
    rw [cells_union]
    exact disjoint_union_left.mpr ⟨(layout.spare i).mono (h.paint.fits_cells i) sdiff_subset,
      sdiff_disjoint.symm⟩

theorem Initial.count (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (layout : Layout W X Y B F) (i : Fin r) :
    (cells (f ⊔ given G) i).card = (B i).card + (Y i \ unused Y G i).card := by
  have e : cells (f ⊔ given G) i = B i ∪ (Y i \ unused Y G i) := by
    apply Subset.antisymm
    · rw [cells_union]
      apply union_subset (h.paint.fits_cells i |>.trans subset_union_left)
      intro x hx
      rcases mem_union.mp (g.paint.fits_cells i hx) with a|a
      · rw [h.holes] at a
        exact mem_union.mpr (Or.inl (mem_sdiff.mp a).1)
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨a,fun m => (mem_sdiff.mp m).2 hx⟩))
    · apply union_subset (h.covers g i)
      rw [cells_union]
      intro x hx
      obtain ⟨m,no⟩ := mem_sdiff.mp hx
      exact mem_union.mpr (Or.inr (Classical.byContradiction fun n => no (mem_sdiff.mpr ⟨m,n⟩)))
  rw [e,card_union_of_disjoint ((layout.spare i).mono_right sdiff_subset)]

theorem Initial.quotas (h : Initial D P R E B H f) (g : State H Y R E b c ∅ G)
    (layout : Layout W X Y B F) (flex : Flexible P W X Y) (dvd : k ∣ n)
    (bound : ∀ i, (Y i \ unused Y G i).card ≤ (F i).card) :
    ∃ q : Fin r → ℕ, (∀ i, q i*k + (Y i \ unused Y G i).card = (F i).card) ∧
      (∀ i, (cells (f ⊔ given G) i).card + q i*k + ((W i).card + (Y i).card) = n) := by
  obtain ⟨e,paint,eq⟩ := flex.base
  have div (i : Fin r) : ∃ j, j*k + (Y i \ unused Y G i).card = (F i).card := by
    have fp := (h.merged g layout).cell_count i
    have c := h.count g layout i
    have w := paint.cell_count i
    rw [eq,show (W ⊔ Y) i = W i ∪ Y i from rfl,
      card_union_of_disjoint ((flex.away i).mono_right (flex.sub i))] at w
    have a : k ∣ (cells (f ⊔ given G) i).card + ((W i).card + (Y i).card) := by
      rw [fp,w]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
    have b := layout.size i
    have c' := bound i
    have d : k ∣ (F i).card - (Y i \ unused Y G i).card := by
      rw [show (F i).card - (Y i \ unused Y G i).card =
        n - ((cells (f ⊔ given G) i).card + ((W i).card + (Y i).card)) by omega]
      exact Nat.dvd_sub dvd a
    obtain ⟨j,hj⟩ := d
    exact ⟨j,by rw [mul_comm];omega⟩
  choose q good using div
  refine ⟨q,good,fun i => ?_⟩
  rw [h.count g layout]
  have a := good i
  have b := layout.size i
  omega

end
end Designs.Resolvable.Patch
