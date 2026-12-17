module

public import ResolvableDesigns.PermutationRows

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {μ : Order q → ℝ} {w : Order q} {σ : ℝ}

theorem order_bound (hq : 2 ≤ q) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1)
    (hw : 0 < μ w) :
    (q.factorial : ℝ) * (q * (∑ i, log (row μ i (w i))) -
      ∑ i, rebate q (row μ i (w i))) ≤
    q * ∑ o : Order q, log (code (row μ) o w) := by
  have a := sum_le_sum (s := univ) fun i _ =>
    offer_bound hq (row_nonneg h) (row_mass mass) (row_pos h hw i)
  rw [← mul_sum,← mul_sum,sum_comm] at a
  simp only [log_code (row_nonneg h) _ (row_pos h hw),sum_sub_distrib,
    sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  linarith

/-- Cross entropy of the row marginals with a correction for the unused
symbols. Both sides are multiplied by q to avoid division. -/
theorem cross_entropy (hq : 2 ≤ q) (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) :
    (q:ℝ) * (∑ i, ∑ j, row μ i j * log (row μ i j)) -
      ∑ i, ∑ j, row μ i j * rebate q (row μ i j) ≤
    q * ∑ w, μ w * log (μ w) := by
  have g (w : Order q) :
      (q.factorial:ℝ) * ((q:ℝ) * (μ w * ∑ i, log (row μ i (w i))) -
        μ w * ∑ i, rebate q (row μ i (w i))) ≤
      q * ∑ o : Order q, μ w * log (code (row μ) o w) := by
    rcases (h w).eq_or_lt with e|e
    · simp [← e]
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (order_bound hq h mass e) e.le]
  have a := sum_le_sum (s := univ) fun w _ => g w
  rw [← mul_sum,sum_sub_distrib,← mul_sum,collect μ log,collect μ (rebate q),
    ← mul_sum,sum_comm (s := (univ : Finset (Order q)))] at a
  have b := sum_le_sum (s := univ) fun o _ => gibbs_code h mass o
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q.factorial by positivity)
  refine a.trans ?_
  rw [mul_left_comm (q.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)

end
end Designs.Resolvable.Entropy
