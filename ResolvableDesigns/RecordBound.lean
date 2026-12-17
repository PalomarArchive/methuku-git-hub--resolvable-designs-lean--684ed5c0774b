module

public import ResolvableDesigns.SmallRecords

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
variable {ε : ℝ}

theorem tilted_bound (q : ℕ) (V : Finset (Fin n)) (t : ℝ) :
    (∑ Z ∈ records q V, exp (-t*area Z)) ≤ exp (q*exp (-t)*V.card) := by
  rw [record_tilt, mul_right_comm (q:ℝ),mul_assoc,exp_nat_mul,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm];exact add_one_le_exp _) _) _

theorem small_count (q : ℕ) (V : Finset (Fin n)) (ε : ℝ) (ht : 0 ≤ t) :
    ((smallRecords q V ε).card:ℝ) ≤ exp ((t*ε + q*exp (-t))*V.card) := by
  have e (Z : Board n q) (h : Z ∈ smallRecords q V ε) :
      (1:ℝ) ≤ exp (t*ε*V.card)*exp (-t*area Z) := by
    rw [← exp_add,one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left (mem_filter.mp h).2 ht]
  have u := sum_le_sum e
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at u
  rw [add_mul,exp_add]
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)).trans
    (tilted_bound q V t)

end
end Designs.Resolvable.Omissions
