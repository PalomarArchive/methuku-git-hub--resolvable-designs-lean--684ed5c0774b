module

public import ResolvableDesigns.PatchDraw

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}

theorem State.blocks (h : State H Y R E b c ∅ G) : E ⊆ selected G := by
  intro T ht
  obtain ⟨⟨U,i⟩,hu,e⟩ := h.done_ _ (block.mpr ht) (notMem_empty _)
  obtain ⟨_,rfl⟩ := menu_block.mp e
  exact mem_image_of_mem _ hu

theorem State.holes (h : State H Y R E b c ∅ G) (i : Fin r) : H i ⊆ cells (given G) i := by
  intro x hx
  obtain ⟨⟨U,j⟩,hu,e⟩ := h.done_ _ (hole.mpr hx) (notMem_empty _)
  obtain ⟨m,rfl⟩ := menu_hole.mp e
  exact cell_mem.mpr ⟨U,given_mem.mpr hu,(mem_filter.mp m).2.1⟩

theorem State.loss (h : State H Y R E b c S G) :
    (R \ (R \ selected G)).card ≤ (demands H E).card := by
  have a : R \ (R \ selected G) ⊆ selected G := by
    intro T ht
    obtain ⟨m,no⟩ := mem_sdiff.mp ht
    exact Classical.byContradiction fun h => no (mem_sdiff.mpr ⟨m,h⟩)
  exact (card_le_card a).trans (card_image_le.trans ((Nat.le_add_right _ _).trans h.size))

/-- The remaining part of Y. -/
def unused (Y : Board n r) (G : Record n k r) : Board n r :=
  fun i => Y i \ cells (given G) i

theorem Supply.row_loss (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (x : Fin n) :
    (univ.filter fun i => x ∈ Y i ∧ x ∉ unused Y G i).card ≤ u := by
  have sub : (univ.filter fun i => x ∈ Y i ∧ x ∉ unused Y G i) ⊆ seen G x := by
    intro i hi
    obtain ⟨_,m,no⟩ := mem_filter.mp hi
    have used : x ∈ cells (given G) i := by
      by_contra e
      exact no (mem_sdiff.mpr ⟨m,e⟩)
    obtain ⟨T,ht,hx⟩ := cell_mem.mp used
    exact mem_image.mpr ⟨(T,i),mem_filter.mpr ⟨given_mem.mp ht,hx⟩,rfl⟩
  exact (card_le_card sub).trans ((seen_le G x).trans (p.used_rows h x))

theorem Supply.col_loss (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (i : Fin r) :
    (Y i \ unused Y G i).card ≤ v*k := by
  have sub : Y i \ unused Y G i ⊆ busy G i := by
    intro x hx
    obtain ⟨m,no⟩ := mem_sdiff.mp hx
    rw [← given_cells]
    by_contra e
    exact no (mem_sdiff.mpr ⟨m,e⟩)
  exact (card_le_card sub).trans ((busy_le G i).trans (Nat.mul_le_mul_right _ (p.used_cols h i)))

end
end Designs.Resolvable.Patch
