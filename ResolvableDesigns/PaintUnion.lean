module

public import ResolvableDesigns.Paint

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

variable {D E : Family n k} {Y Z : Board n r} {c e : Colouring n k r}

theorem Paint.down (h : Paint D Y c) : Paint D (cells c) c :=
  ⟨h.covers,h.unique,h.proper,fun _ T ht _ hx => cell_mem.mpr ⟨T,ht,hx⟩⟩

theorem Paint.up (h : Paint D Y c) (sub : ∀ i, cells c i ⊆ Z i) : Paint D Z c :=
  ⟨h.covers,h.unique,h.proper,fun i T ht => (h.down.fits i T ht).trans (sub i)⟩

theorem cells_union (c e : Colouring n k r) (i : Fin r) :
    cells (c ⊔ e) i = cells c i ∪ cells e i := by
  change (c i ∪ e i).biUnion Subtype.val = _
  rw [union_biUnion]
  rfl

/-- Gluing uses disjointness both of blocks and of point-colour cells. -/
theorem Paint.combine (h : Paint D Y c) (g : Paint E Z e)
    (dj : Disjoint D E) (sep : ∀ i, Disjoint (cells c i) (cells e i)) :
    Paint (D ∪ E) (cells (c ⊔ e)) (c ⊔ e) := by
  constructor
  · change (univ.biUnion (fun i => c i ∪ e i)) = _
    rw [biUnion_union,h.covers,g.covers]
  · intro i j T a b
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact h.unique i j T a b
    · exact (disjoint_left.mp dj (h.sub i a) (g.sub j b)).elim
    · exact (disjoint_left.mp dj (h.sub j b) (g.sub i a)).elim
    · exact g.unique i j T a b
  · intro i T a U b ne
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact h.proper i T a U b ne
    · exact (sep i).mono (h.down.fits i T a) (g.down.fits i U b)
    · exact (sep i).symm.mono (g.down.fits i T a) (h.down.fits i U b)
    · exact g.proper i T a U b ne
  · exact fun _ T ht _ hx => cell_mem.mpr ⟨T,ht,hx⟩

/-- Each row of a partial resolution has size equal to the block degree. -/
theorem Paint.row_count (h : Paint D Y c) (x : Fin n) :
    (univ.filter fun i => x ∈ cells c i).card = Designs.degree D {x} := by
  have e : D.filter (fun T => {x} ⊆ T.val) =
      univ.biUnion (fun i => (c i).filter fun T => {x} ⊆ T.val) := by
    ext T
    simp only [mem_filter,← h.covers,mem_biUnion,mem_univ,true_and,exists_and_right]
  rw [Designs.degree,e,card_biUnion,card_filter]
  · exact sum_congr rfl fun i _ => (h.degree i x).symm
  · intro i _ j _ ne
    exact disjoint_left.mpr fun T a b => ne (h.unique i j T (mem_filter.mp a).1 (mem_filter.mp b).1)

end
end Designs.Resolvable
