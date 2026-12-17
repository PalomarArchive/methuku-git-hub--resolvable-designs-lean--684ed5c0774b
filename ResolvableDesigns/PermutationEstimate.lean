module

public import ResolvableDesigns.RowDefect

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {μ : Order q → ℝ} {w : Order q} {σ : ℝ}

theorem Large.permutation (g : Large q σ) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) :
    (1-σ) * (∑ i, kl (row μ i)) ≤ kl μ := by
  have a := cross_entropy g.two h mass
  have b := sum_le_sum (s := univ) fun i _ => row_rebate g h mass i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,rows_defect g.two h mass,base] at b
  simp only [kl,Order,Fintype.card_perm,Fintype.card_fin,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul] at b ⊢
  have hq := g.two
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q from Nat.cast_pos.mpr (by omega))
  linarith only [a,b]

open Filter in
/-- Paper II, §4. For any prescribed positive loss the relative entropy
inequality holds simultaneously for all laws on all sufficiently large
permutation groups. -/
theorem soft (hσ : 0 < σ) : ∀ᶠ n : ℕ in atTop, ∀ ν : Order n → ℝ,
    (∀ w, 0 ≤ ν w) → ∑ w, ν w = 1 →
      (1-σ) * (∑ i, kl (row ν i)) ≤ kl ν := by
  filter_upwards [eventually_large hσ] with n h ν a b
  exact h.permutation a b

theorem Large.cost (g : Large q σ) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) :
    (1-σ) * (∑ i, ∑ j, defect (centre q) (row μ i j)) ≤ kl μ := by
  rw [rows_defect g.two h mass]
  exact g.permutation h mass

end
end Designs.Resolvable.Entropy
