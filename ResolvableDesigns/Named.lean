module

public import ResolvableDesigns.DesignSize
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- The colour classes indexed by their names. -/
def Named (D : Family n k) (c : Fin r → Family n k) : Prop :=
  (∀ i, Parallel (c i)) ∧ (Pairwise fun i j => Disjoint (c i) (c j)) ∧
    univ.biUnion c = D

theorem Named.forget {D : Family n k} {c : Fin r → Family n k} (h : Named D c) :
    Resolution D (univ.image c) := by
  refine ⟨?_,?_,?_⟩
  · intro C hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact h.1 i
  · intro C hc E he ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact h.2.1 (fun e => ne (congrArg c e))
  · rw [← h.2.2]
    ext
    simp

/-- Forgetting class names has cost at most r^r. This weaker bound than r!
suffices since the number of blocks is nr/k. -/
theorem forget_cost {D : Family n k} {A : Finset (Fin r → Family n k)}
    (h : ∀ c ∈ A, Named D c) :
    A.card ≤ resolutionCount D * r^r := by
  let B := A.image (fun c => univ.image c)
  have b : B.card ≤ resolutionCount D := by
    apply card_le_card
    intro R hR
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hR
    exact mem_filter.mpr ⟨mem_univ _, (h c hc).forget⟩
  have sub : A ⊆ B.biUnion (fun R => Fintype.piFinset (fun _ : Fin r => R)) := by
    intro c hc
    exact mem_biUnion.mpr ⟨univ.image c, mem_image_of_mem _ hc,
      Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ (mem_univ _))⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ B, r^r := by
      apply sum_le_sum
      intro R hR
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hR
      rw [Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (card_image_le.trans (by simp)) _
    _ ≤ _ := by simpa only [sum_const,smul_eq_mul] using Nat.mul_le_mul_right (r^r) b

theorem named_count {D : Family n k} {A : Finset (Fin r → Family n k)}
    {w : (Fin r → Family n k) → ℝ} {q : ℝ}
    (h : ∀ c ∈ A, Named D c) (total : ∑ c ∈ A, w c = 1)
    (atom : ∀ c ∈ A, w c ≤ q) (q0 : 0 ≤ q) :
    1 ≤ (resolutionCount D : ℝ) * (r : ℝ)^r * q := by
  rw [← total]
  apply (sum_le_sum atom).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast forget_cost h) q0

end
end Designs.Resolvable
