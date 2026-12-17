module

public import ResolvableDesigns.PartitionLower

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {k M a b m r l : ℕ}

def correction (n : ℕ) := log (n.factorial:ℝ) - n*log n + n

theorem correction_mono : Monotone correction := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases e : n = 0
  · simp [e,correction]
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  have u := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) p)) p.le
  rw [log_div (by positivity) p.ne',mul_sub _ (_/_),mul_div_cancel₀ _ p.ne'] at u
  rw [correction,correction,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    log_mul (by positivity) (by positivity)]
  linarith

theorem factorial_ratio_lower (h : b ≤ a) :
    ((a:ℝ)-b)*(log a - 1) ≤ log (a.factorial:ℝ) - log (b.factorial:ℝ) := by
  have t := correction_mono h
  unfold correction at t
  have e : (b:ℝ)*log b ≤ b * log a := by
    by_cases p : b = 0
    · simp [p]
    have u : 0 < (b:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero p)
    exact mul_le_mul_of_nonneg_left (log_le_log u (Nat.cast_le.mpr h)) u.le
  linarith

theorem factorial_ratio_upper (h : b ≤ a) :
    log (a.factorial:ℝ) - log (b.factorial:ℝ) ≤ ((a:ℝ)-b)*log a := by
  induction a, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have u : ((n:ℝ)-b)*log n ≤ ((n:ℝ)-b)*log ((n:ℝ)+1) := by
      by_cases p : n = b
      · simp [p]
      have v : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_le_mul_of_nonneg_left (log_le_log v (le_add_of_nonneg_right zero_le_one))
        (sub_nonneg.mpr (Nat.cast_le.mpr h))
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    linarith

end
end Designs.Resolvable.Omissions
