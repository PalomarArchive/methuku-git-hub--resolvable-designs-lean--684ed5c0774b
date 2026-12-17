module

public import ResolvableDesigns.Correctable
public import ResolvableDesigns.BeforeCompletion

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
open Fractional
variable {W X : Board n r} {D : Family n k} {η : ℝ}

def rest (X : Board n r) : Board n r := fun i => univ \ X i

theorem rest_col (X : Board n r) (i : Fin r) : ((rest X) i).card + (X i).card = n := by
  simpa [rest] using card_sdiff_add_card_eq_card (subset_univ (X i))

theorem rest_row (X : Board n r) (x : Fin n) : row (rest X) x + row X x = r := by
  have e : across (rest X) x = univ \ across X x := by ext;simp [rest,across]
  change (across (rest X) x).card + (across X x).card = r
  rw [e]
  simpa using card_sdiff_add_card_eq_card (subset_univ (across X x))

theorem Lists.apart (h : Lists R Y Z Q p τ) (i : Fin r) : Disjoint (Y i) (Q i) :=
  (h.dis i).mono_right (h.quota.sub i)

theorem Lists.inc (h : Lists R Y Z Q p τ) (i : Fin r) :
    (Y ⊔ Q) i ⊆ (Y ⊔ Z) i := union_subset_union (Subset.refl _) (h.quota.sub i)

theorem Lists.whole (h : Lists R Y Z Q p τ) (f : Flexible D W (Y ⊔ Z) Y) (i : Fin r) :
    Disjoint (W i) ((Y ⊔ Q) i) := (f.away i).mono_right (h.inc i)

theorem Lists.layout (h : Lists R Y Z Q p τ) (f : Flexible D W (Y ⊔ Z) Y) :
    Layout W (Y ⊔ Z) Y (rest (W ⊔ (Y ⊔ Q))) Q := by
  refine ⟨fun i => disjoint_left.mpr ?_,fun i => disjoint_left.mpr ?_,?_,?_⟩
  · intro x z t
    exact (mem_sdiff.mp z).2 (mem_union_left _ t)
  · intro x z t
    exact (mem_sdiff.mp z).2 (mem_union_right _ (mem_union_left _ t))
  · intro i
    apply eq_univ_of_forall
    intro x
    by_cases a : x ∈ W i
    · exact mem_union_left _ (mem_union_right _ a)
    by_cases b : x ∈ (Y ⊔ Q) i
    · exact mem_union_right _ (h.inc i b)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,by
      rw [Pi.sup_apply,sup_eq_union,mem_union]; tauto⟩))
  · intro i
    have z := rest_col (W ⊔ (Y ⊔ Q)) i
    rw [Pi.sup_apply,sup_eq_union,card_union_of_disjoint (h.whole f i),Pi.sup_apply,
      sup_eq_union,card_union_of_disjoint (h.apart i)] at z
    omega

theorem Lists.balance (h : Lists R Y Z Q p τ) (f : Flexible D W (Y ⊔ Z) Y) (x : Fin n) :
    row (rest (W ⊔ (Y ⊔ Q))) x + degree D {x} + degree R {x} = r := by
  have z := rest_row (W ⊔ (Y ⊔ Q)) x
  rw [row_add (h.whole f),row_add h.apart] at z
  have e : row Q x = degree R {x} := h.quota.row x
  rw [f.rows]
  omega

end
end Designs.Resolvable.ArrayPlan
