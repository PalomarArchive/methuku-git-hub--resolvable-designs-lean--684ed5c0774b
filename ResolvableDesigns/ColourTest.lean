module

public import ResolvableDesigns.Preparation

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- Part 3 of the preparation theorem, omitting the restriction on the
lists, which we no longer need once a resolution has been obtained. -/
def ColourTests (r : ℕ) (C : ℝ) (P D : Family n k) : Prop :=
  ∃ A : Finset (Fin r → Family n k), ∃ w : (Fin r → Family n k) → ℝ,
    (∀ c ∈ A, Named D c) ∧ (∀ c ∈ A, 0 ≤ w c) ∧ (∑ c ∈ A, w c = 1) ∧
      ∀ T ⊆ D \ P, ∀ f : T → Fin r,
        (∑ c ∈ A with ∀ x : T, x.val ∈ c (f x), w c) ≤ (C / r)^T.card

/-- Test the colours of every block outside Q at once. -/
theorem ColourTests.law {C : ℝ} {P Q D : Family n k}
    (h : ColourTests r C P D) (sub : P ⊆ Q) : ColourLaw r C Q D := by
  obtain ⟨A,w,ok,pos,total,bound⟩ := h
  refine ⟨A,w,ok,pos,total,?_⟩
  intro c hc
  have owns (x : ↥(D \ Q)) : ∃ i, x.val ∈ c i := by
    have hx := (mem_sdiff.mp x.property).1
    have hx' : x.val ∈ univ.biUnion c := by rw [(ok c hc).2.2]; exact hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx'
    exact ⟨i,hi⟩
  choose f hf using owns
  exact (single_le_sum (f := w) (fun y hy => pos y (mem_filter.mp hy).1)
    (mem_filter.mpr ⟨hc,hf⟩)).trans (bound _ (sdiff_subset_sdiff (Subset.refl D) sub) f)

end
end Designs.Resolvable
