module

public import ResolvableDesigns.LogDefect

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y t σ : ℝ} {a b : ℝ}

/-- The remainder of the tangent approximation to
x log (a + b (x-s)) at s. -/
def rem (s a b x : ℝ) :=
  x * log (a+b*(x-s)) - x * log a - s*(b/a)*(x-s)

theorem rem_small (ha : 0 < a) (hb' : b ≤ 1) (hx : 0 ≤ x)
    (h : 0 < x → 0 < a+b*(x-s)) : rem s a b x ≤ a⁻¹*(x-s)^2 := by
  have le : x * log (a+b*(x-s)) - x * log a ≤ x * (b/a*(x-s)) := by
    rw [← mul_sub]
    rcases hx.eq_or_lt with h₀|h₀
    · simp [← h₀]
    apply mul_le_mul_of_nonneg_left _ h₀.le
    rw [← log_div (h h₀).ne' ha.ne']
    apply (log_le_sub_one_of_pos (div_pos (h h₀) ha)).trans_eq
    field_simp
    ring
  exact (show rem s a b x ≤ b/a*(x-s)^2 from by unfold rem;linarith).trans
    (mul_le_mul_of_nonneg_right (show b/a ≤ a⁻¹ by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr ha.le) hb') (sq_nonneg _))

theorem rem_large (hs : 0 < s) (ha : 0 < a) (hb : 0 ≤ b) (hx : s ≤ x)
    (h : a+b*(x-s) ≤ 1) : rem s a b x ≤ -(x * log a) := by
  have t : 0 ≤ b*(x-s) := mul_nonneg hb (sub_nonneg.mpr hx)
  have e := log_nonpos (show 0 ≤ a+b*(x-s) by linarith) h
  unfold rem
  linarith [mul_nonpos_of_nonneg_of_nonpos (hs.le.trans hx) e,
    mul_nonneg (by positivity : 0 ≤ s*(b/a)) (sub_nonneg.mpr hx)]

theorem charge_small (hs : 0 < s) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (h : 2*(x+s)*t ≤ σ) : t*(x-s)^2 ≤ σ*defect s x := by
  have u := mul_le_mul_of_nonneg_left (square_bound hs hx) ht
  have g := mul_le_mul_of_nonneg_right h (defect_nonneg hs hx)
  linarith

theorem charge_large (hs : 0 < s) (hσ : 0 < σ)
    (h : s*exp (1+1/σ) ≤ x) : x ≤ σ*defect s x := by
  have hx := (mul_pos hs (exp_pos _)).trans_le h
  have le : 1+1/σ ≤ log (x/s) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ hs,mul_comm]
    exact h
  have u := mul_le_mul_of_nonneg_left le (mul_pos hσ hx).le
  have v : σ*x*(1+1/σ) = σ*x+x := by field_simp
  unfold defect
  linarith [mul_pos hσ hs]

end
end Designs.Resolvable.Entropy
