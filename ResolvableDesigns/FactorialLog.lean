module

public import ResolvableDesigns.PairExpansion

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {a n k M : ℕ}

/-- The two elementary factorial bounds used for the partition count. -/
theorem factorial_lower (n : ℕ) :
    (n:ℝ)*log n-n ≤ log (n.factorial:ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have u := rank_lower (Nat.succ_pos n)
    rw [rank_log (Nat.succ_pos n)] at u
    linarith

theorem factorial_upper (n : ℕ) :
    log (n.factorial:ℝ) ≤ (n:ℝ)*log n-n + 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    by_cases e : n = 0
    · simp [e]
    have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
    have u := one_sub_inv_le_log_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) p)
    rw [log_div (by positivity) p.ne',inv_div] at u
    have g := mul_le_mul_of_nonneg_left u (show 0 ≤ (n:ℝ)+1 by positivity)
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at g
    linarith

theorem factorial_upper_of_le (hn : n ≤ a) (ha : 0 < a) :
    log (n.factorial:ℝ) ≤ (n:ℝ)*log n-n + 1 + log a := by
  refine (factorial_upper n).trans (add_le_add_right ?_ _)
  by_cases e : n = 0
  · rw [e,Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast ha)
  exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)) (by exact_mod_cast hn)

end
end Designs.Resolvable.Omissions
