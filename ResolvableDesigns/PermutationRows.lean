module

public import ResolvableDesigns.OfferLog

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {μ : Order q → ℝ} {w : Order q} {σ : ℝ}

/-- The row marginal of a probability distribution on permutations. -/
def row (μ : Order q → ℝ) (i j : Fin q) := ∑ w with w i = j, μ w

theorem row_nonneg (h : ∀ w, 0 ≤ μ w) (i j : Fin q) : 0 ≤ row μ i j :=
  sum_nonneg fun w _ => h w

theorem row_pos (h : ∀ w, 0 ≤ μ w) (a : 0 < μ w) (i : Fin q) :
    0 < row μ i (w i) :=
  a.trans_le (single_le_sum (fun w _ => h w) (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem row_sum (μ : Order q → ℝ) (i : Fin q) (f : Fin q → ℝ) :
    ∑ j, row μ i j * f j = ∑ w, μ w * f (w i) := by
  simp only [row,sum_mul,sum_filter]
  rw [sum_comm]
  simp

theorem row_mass (mass : ∑ w, μ w = 1) (i : Fin q) : ∑ j, row μ i j = 1 := by
  simpa [mass] using row_sum μ i (fun _ => 1)

theorem collect (μ : Order q → ℝ) (f : ℝ → ℝ) :
    (∑ w, μ w * ∑ i, f (row μ i (w i))) =
      ∑ i, ∑ j, row μ i j * f (row μ i j) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (row_sum μ i (fun j => f (row μ i j))).symm

/-- Cross entropy is an upper bound even for a subprobability code. -/
theorem gibbs {α : Type} [Fintype α] {a b : α → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ma : ∑ i, a i = 1) (hb : ∀ i, 0 ≤ b i) (mb : ∑ i, b i ≤ 1)
    (pos : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, a i * log (b i) ≤ ∑ i, a i * log (a i) := by
  have e (i : α) : a i * log (b i) - a i * log (a i) ≤ b i - a i := by
    rcases (ha i).eq_or_lt with h|h
    · simpa [← h] using hb i
    have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (pos i h) h)) h.le
    rwa [log_div (pos i h).ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at u
  have v := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_sub_distrib,sum_sub_distrib,ma] at v
  exact sub_nonpos.mp (v.trans (sub_nonpos.mpr mb))

theorem gibbs_code (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1) (o : Order q) :
    ∑ w, μ w * log (code (row μ) o w) ≤ ∑ w, μ w * log (μ w) :=
  gibbs h mass (fun _ => prod_nonneg fun _ _ =>
    div_nonneg (row_nonneg h _ _) (sum_nonneg (fun _ _ => row_nonneg h _ _)))
    (code_mass (row_nonneg h) o) (fun _ a => code_pos (row_nonneg h) o (row_pos h a))

end
end Designs.Resolvable.Entropy
