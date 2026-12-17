module

public import ResolvableDesigns.DesignSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- The lower bound needed in Section 3.1, uniform in the index. -/
theorem codim_one {D : Family n k} (h : IsDesign t v D) (ht : 1 ≤ t)
    (hn : 2*t ≤ n) (U : Face n (t-1)) : n ≤ 2 * k * degree D U.val := by
  have a := flags D U (t := t) (Nat.sub_le _ _)
  rw [sum_congr rfl (fun e _ => h.2 e),sum_const,smul_eq_mul] at a
  have b := full_degree U (show t-1 ≤ t by omega)
  unfold degree at b
  rw [b,show t-(t-1) = 1 by omega,Nat.choose_one_right,Nat.choose_one_right] at a
  calc
    _ ≤ 2 * (n - (t-1)) := by omega
    _ ≤ 2 * ((n-(t-1)) * v) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.1)
    _ ≤ _ := by
      rw [a,mul_comm (degree _ _),← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem small_packing {P D : Family n k} {δ : ℝ}
    (h : IsDesign t v D) (ht : 1 ≤ t) (hk : t ≤ k) (hn : 2*t ≤ n) (hδ : 0 ≤ δ)
    (small : (delta (t-1) P : ℝ) ≤ δ / (2*k) * n) :
    (P.card : ℝ) ≤ δ * blocks n k t v := by
  have pos : 0 < (2 : ℝ) * k := by have kp : 0 < k := by omega
                                   positivity
  have each (U : Face n (t-1)) : (degree P U.val : ℝ) ≤ δ * degree D U.val := by
    apply (Nat.cast_le.mpr (degree_le_delta P U)).trans
    apply small.trans
    calc
      _ ≤ δ / (2*k) * (2*k * (degree D U.val : ℝ)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast codim_one h ht hn U) (by positivity)
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
  have s := sum_le_sum (s := univ) (fun U _ => each U)
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum,degree_sum,degree_sum,Nat.cast_mul,
    Nat.cast_mul,card_design h hk,← mul_assoc] at s
  exact le_of_mul_le_mul_right s (by exact_mod_cast Nat.choose_pos (by omega : t-1 ≤ k))

theorem classes_large (c : ℕ) (ht : 2 ≤ t) (hk : t ≤ k) (hv : 1 ≤ v)
    (hn : c * (k-1).choose (t-1) + t ≤ n) :
    c ≤ classes n k t v := by
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos (Nat.sub_le_sub_right hk 1))).mpr
  exact (choose_grows _ (t-1) (by omega)).trans
    ((Nat.choose_le_choose _ (by omega)).trans (Nat.le_mul_of_pos_left _ hv))

end
end Designs.Resolvable
