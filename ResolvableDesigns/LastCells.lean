module

public import ResolvableDesigns.Flexible

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

variable {D P Q : Family n k} {W X Y Z : Board n r} {c : Colouring n k r}

/-- After colouring D minus P, it suffices to check cell containment
and the column totals. The row totals follow from regularity of D. -/
theorem Flexible.finish (h : Flexible P W X Y)
    (reg : ∀ x : Fin n, degree D {x} = r) (pd : P ⊆ D) (pq : P ⊆ Q)
    (paint : Paint (D \ P) Z c) (sep : ∀ i, Disjoint (cells c i) (W i))
    (cover : ∀ i, cells c i ∪ W i ∪ X i = univ)
    (col : ∀ i, (cells c i).card + (W i).card + (Y i).card = n) :
    ∃ f : Colouring n k r, Named D f ∧
      Greedy.tickets (D \ Q) f ⊆ Greedy.tickets (D \ Q) c := by
  let J : Board n r := fun i => (cells c i ∪ W i)ᶜ
  have spare (i : Fin r) : J i ⊆ X i := by
    intro x hx
    exact (mem_union.mp (show x ∈ cells c i ∪ W i ∪ X i by rw [cover]; simp)).resolve_left
      (mem_compl.mp hx)
  have dis (i : Fin r) : Disjoint ((cells c ⊔ W) i) (J i) := disjoint_compl_right
  have all (i : Fin r) : (cells c ⊔ W ⊔ J) i = univ := union_compl _
  have cols (i : Fin r) : (J i).card = (Y i).card := by
    have a := col i
    unfold J
    rw [card_compl,card_union_of_disjoint (sep i),Fintype.card_fin]
    omega
  have rows (x : Fin n) : row J x = row Y x := by
    have a := row_full all x
    rw [row_add dis,row_add sep] at a
    have b := degree_union (D := D \ P) (G := P) sdiff_disjoint {x}
    rw [sdiff_union_of_subset pd,reg,h.rows,← paint.row_count] at b
    change r = row (cells c) x + (row W x + row Y x) at b
    omega
  obtain ⟨e,p,eq⟩ := h.change J spare cols rows
  have dj (i : Fin r) : Disjoint (cells c i) (cells e i) := by
    rw [eq]
    exact disjoint_union_right.mpr ⟨sep i,(dis i).mono_left subset_union_left⟩
  have f := paint.combine p sdiff_disjoint dj
  rw [sdiff_union_of_subset pd] at f
  refine ⟨c ⊔ e,f.named (fun i => ?_),?_⟩
  · rw [cells_union,eq]
    change cells c i ∪ (W i ∪ J i) = _
    rw [← union_assoc]
    exact all i
  · intro z hz
    obtain ⟨m,s,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,s,(mem_union.mp b).resolve_right fun a =>
      (mem_sdiff.mp s).2 (pq (p.sub _ a))⟩

end
end Designs.Resolvable
