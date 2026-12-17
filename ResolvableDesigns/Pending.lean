module

public import ResolvableDesigns.PatchSupply

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u : Task n k r} {z : Face n k × Fin r}

/-- Previously reserved cells cannot include a still pending hole. -/
theorem State.hole_free (h : State H Y R E b c S G)
    (away : ∀ i, Disjoint (H i) (Y i)) (sub : S ⊆ demands H E)
    (pending : Sum.inl (x,i) ∈ S) : x ∉ busy G i := by
  intro hx
  obtain ⟨⟨B,j⟩,hi,m⟩ := mem_biUnion.mp hx
  obtain ⟨hb,e⟩ := mem_filter.mp hi
  change j = i at e
  subst j
  have no := disjoint_left.mp (away i) (hole.mp (sub pending))
  obtain ⟨⟨y,l⟩|U,ha,act⟩ := mem_biUnion.mp (h.legal hb)
  · obtain ⟨hl,rfl⟩ := menu_hole.mp act
    have ne : x ≠ y := by
      intro e
      subst y
      exact (mem_sdiff.mp ha).2 pending
    exact no ((mem_filter.mp hl).2.2 (mem_erase.mpr ⟨ne,m⟩))
  · obtain ⟨p,rfl⟩ := menu_block.mp act
    exact no ((mem_filter.mp p).2 m)

theorem State.block_free (h : State H Y R E b c S G) (away : Disjoint R E)
    (sub : S ⊆ demands H E) (pending : Sum.inr T ∈ S) :
    ∀ z ∈ G, T ≠ z.1 := by
  rintro ⟨B,j⟩ hz e
  change T = B at e
  subst B
  obtain ⟨⟨y,l⟩|U,ha,act⟩ := mem_biUnion.mp (h.legal hz)
  · exact disjoint_left.mp away (mem_filter.mp (menu_hole.mp act).1).1 (block.mp (sub pending))
  · obtain ⟨_,rfl⟩ := menu_block.mp act
    exact (mem_sdiff.mp ha).2 pending

end
end Designs.Resolvable.Patch
