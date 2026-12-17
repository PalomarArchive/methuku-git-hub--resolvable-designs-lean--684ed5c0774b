module

public import ResolvableDesigns.SmallPacking
public import ResolvableDesigns.Named
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- The three losses in the exponent are the constant in the spread bound,
the blocks where the bound is unavailable, and the names of the classes. -/
theorem remove_names {M l : ℕ} {C γ a : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hr : (1 : ℝ) ≤ r) (constant : C ≤ (r : ℝ) ^ (γ / 3))
    (names : (r : ℝ) ≤ γ / 3 * M)
    (loss : (M : ℝ) - γ / 3 * M ≤ l) (upper : l ≤ M) (hg : 0 < γ)
    (count : 1 ≤ a * (r : ℝ) ^ r * (C / r) ^ l) :
    (r : ℝ) ^ ((1-γ)*M) ≤ a := by
  have pos : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have hq : C / (r : ℝ) ≤ (r : ℝ) ^ (γ / 3 - 1) := by
    rw [Real.rpow_sub pos, Real.rpow_one]
    exact div_le_div_of_nonneg_right constant pos.le
  have aux := count.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hq l) (by positivity))
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_natCast,mul_assoc,← Real.rpow_add pos] at aux
  have e : (r : ℝ) + (γ / 3 - 1) * l ≤ -((1-γ)*M) := by
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr upper) hg.le]
  have b := aux.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr e) ha)
  rw [Real.rpow_neg pos.le,← div_eq_mul_inv] at b
  simpa using (le_div_iff₀ (by positivity)).mp b

theorem name_budget {D : Family n k} {δ : ℝ} (h : IsDesign t v D) (ht : 1 ≤ t)
    (hk : t ≤ k) (hδ : 0 < δ) (hn : (k : ℝ) / δ ≤ n) :
    (classes n k t v : ℝ) ≤ δ * blocks n k t v := by
  have c : (n : ℝ) * classes n k t v = (blocks n k t v : ℝ) * k := by
    exact_mod_cast count_cells h hk ht
  have kp : 0 < k := by omega
  have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hn)
    (Nat.cast_nonneg (classes n k t v) (α := ℝ))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr kp : (0 : ℝ) < k)
  calc
    _ = (classes n k t v : ℝ) * k := mul_comm _ _
    _ ≤ _ := b
    _ = δ * ((n : ℝ) * classes n k t v) := by ring
    _ = _ := by rw [c]; ring

end
end Designs.Resolvable
