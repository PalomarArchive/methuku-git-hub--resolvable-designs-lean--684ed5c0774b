module

public import ResolvableDesigns.ReserveColour

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

variable {D P : Family n k} {W X Y Z : Board n r} {c : Colouring n k r}

def row (Y : Board n r) (x : Fin n) := (univ.filter fun i => x ∈ Y i).card

theorem row_add (d : ∀ i, Disjoint (Y i) (Z i)) (x : Fin n) :
    row (Y ⊔ Z) x = row Y x + row Z x := by
  have a : (univ.filter fun i => x ∈ (Y ⊔ Z) i) =
      (univ.filter fun i => x ∈ Y i) ∪ (univ.filter fun i => x ∈ Z i) := by
    ext i
    change i ∈ (univ.filter fun i => x ∈ Y i ∪ Z i) ↔ _
    simp
  rw [row,a,card_union_of_disjoint]
  · rfl
  · exact disjoint_left.mpr fun i h g =>
      disjoint_left.mp (d i) (mem_filter.mp h).2 (mem_filter.mp g).2

theorem row_full (h : ∀ i, Y i = univ) (x : Fin n) : row Y x = r := by simp [row,h]

/-- The freedom required of the embedded family. No colours of the
unseen completion are involved when the family is fixed. -/
structure Flexible (P : Family n k) (W X Y : Board n r) : Prop where
  sub : ∀ i, Y i ⊆ X i
  away : ∀ i, Disjoint (W i) (X i)
  change : ∀ J : Board n r, (∀ i, J i ⊆ X i) →
    (∀ i, (J i).card = (Y i).card) → (∀ x, row J x = row Y x) →
    ∃ e : Colouring n k r, Paint P (W ⊔ J) e ∧ cells e = W ⊔ J

theorem Flexible.base (h : Flexible P W X Y) :
    ∃ e : Colouring n k r, Paint P (W ⊔ Y) e ∧ cells e = W ⊔ Y :=
  h.change Y h.sub (fun _ => rfl) (fun _ => rfl)

theorem Flexible.rows (h : Flexible P W X Y) (x : Fin n) :
    degree P {x} = row W x + row Y x := by
  obtain ⟨e,p,eq⟩ := h.base
  rw [← p.row_count,eq]
  exact row_add (fun i => (h.away i).mono_right (h.sub i)) x

theorem Paint.total (h : Paint D Z c) : ∑ i, (cells c i).card = D.card*k := by
  have a : D.card = ∑ i, (c i).card := by
    rw [← h.covers,card_biUnion]
    exact fun i _ j _ ne => disjoint_left.mpr fun T hi hj => ne (h.unique i j T hi hj)
  rw [a,sum_mul]
  exact sum_congr rfl fun i _ => h.cell_count i

theorem Flexible.total (h : Flexible P W X Y) :
    ∑ i, ((W i).card + (Y i).card) = P.card*k := by
  obtain ⟨e,p,eq⟩ := h.base
  rw [← p.total,eq]
  exact sum_congr rfl fun i _ => (card_union_of_disjoint ((h.away i).mono_right (h.sub i))).symm

end
end Designs.Resolvable
