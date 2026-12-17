module

public import ResolvableDesigns.FewChoices
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real
variable {X Y : Type} {S : Finset X} {W : Finset Y} {n : X → Y → ℝ}
  {b a B L t : ℝ}

theorem few_exp (size : (W.card:ℝ) ≤ L)
    (few : ∀ x ∈ S, ((W.filter fun y => n x y ≠ 0).card:ℝ) ≤ L * exp (-a))
    (count : ∀ y ∈ W, S.card * (∑ x ∈ S, (n x y)^2) ≤ exp B) :
    (∑ x ∈ S, ∑ y ∈ W, n x y) ≤ L * exp ((B-a)/2) := by
  have p := (Nat.cast_nonneg W.card).trans size
  have e := few_choices (mul_nonneg p (exp_pos _).le) few count
  have u := e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right size (exp_pos B).le) (mul_nonneg p (exp_pos _).le))
  have v : L*exp (-a)*(L*exp B) = (L*exp ((B-a)/2))^2 := by
    rw [mul_mul_mul_comm,← exp_add,mul_pow,← exp_nat_mul]
    congr 1
    · ring
    · congr 1;push_cast;ring
  rw [v] at u
  exact le_of_sq_le_sq u (mul_nonneg p (exp_pos _).le)

theorem discard (size : (W.card:ℝ) ≤ L) (hl : 0 < L)
    (few : ∀ x ∈ S, ((W.filter fun y => n x y ≠ 0).card:ℝ) ≤ L * exp (-a))
    (count : ∀ y ∈ W, S.card * (∑ x ∈ S, (n x y)^2) ≤ exp B)
    {w : X → Y → ℝ} (atom : ∀ x ∈ S, ∀ y ∈ W, w x y ≤ exp t / L * n x y) :
    ∑ x ∈ S, ∑ y ∈ W, w x y ≤ exp (t+(B-a)/2) := by
  have e := sum_le_sum fun x hx => sum_le_sum (atom x hx)
  simp only [← mul_sum] at e
  have u := mul_le_mul_of_nonneg_left (few_exp size few count)
    (div_nonneg (exp_pos t).le hl.le)
  refine (e.trans u).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hl.ne',exp_add]

end
end Designs.Resolvable.Omissions
