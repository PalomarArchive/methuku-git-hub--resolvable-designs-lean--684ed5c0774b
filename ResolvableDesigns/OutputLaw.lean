module

public import ResolvableDesigns.StageUnion
public import ResolvableDesigns.Preparation

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω β : Type} [DecidableEq β]

/-- Collect all histories that give the same output. -/
theorem collect (G : Finset Ω) (w : Ω → ℝ) (D : Ω → Finset β)
    (P : Finset β → Prop) [DecidablePred P] :
    (∑ z : ↥(G.image D) with P z.val, ∑ x ∈ G with D x = z.val, w x) =
    ∑ x ∈ G with P (D x), w x := by
  simp only [sum_filter,ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  let z : ↥(G.image D) := ⟨D x,mem_image_of_mem D hx⟩
  rw [sum_eq_single z]
  · by_cases p : P (D x) <;> simp [z,p]
  · intro y hy h
    have ne : D x ≠ y.val := fun e => h (Subtype.ext e.symm)
    simp [ne]
  · simp

theorem output_law (G : Finset Ω) (w : Ω → ℝ) (D : Ω → Finset β)
    (pos : ∀ x ∈ G, 0 < w x) (mass : 1 ≤ 2 * ∑ x ∈ G, w x)
    {q : ℝ} (hq : 0 ≤ q) (bound : ∀ T, (∑ x ∈ G with T ⊆ D x, w x) ≤ q^T.card)
    (goal : Finset β → Prop) (ok : ∀ x ∈ G, goal (D x)) :
    ∃ S : Finset (Finset β), ∃ p : S → ℝ,
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ T : Finset β, (∑ i : S with T ⊆ i.val, p i) ≤ (2*q)^T.card) ∧
      ∀ i : S, goal i.val := by
  let u := fun x => w x / ∑ y ∈ G, w y
  have g : 0 < ∑ x ∈ G, w x := by linarith
  have up (x : Ω) (hx : x ∈ G) : 0 < u x := div_pos (pos x hx) g
  refine ⟨G.image D, fun z => ∑ x ∈ G with D x = z.val, u x, ?_,?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx,e⟩ := mem_image.mp i.property
    exact (up x hx).trans_le (single_le_sum
      (fun y hy => (up y (mem_filter.mp hy).1).le) (mem_filter.mpr ⟨hx,e⟩))
  · have a := collect G u D (fun _ => True)
    simp only [filter_true] at a
    rw [a]
    simp only [u,div_eq_mul_inv,← sum_mul, mul_inv_cancel₀ g.ne']
  · intro T
    exact (collect G u D (fun Z => T ⊆ Z)).le.trans (conditioned G w D hq mass bound T)
  · intro i
    obtain ⟨x,hx,e⟩ := mem_image.mp i.property
    exact e ▸ ok x hx

end
end Designs.Resolvable.Batches
