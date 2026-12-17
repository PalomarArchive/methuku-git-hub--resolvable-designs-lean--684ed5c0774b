module

public import ResolvableDesigns.FiniteDraw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real
variable {X Y : Type} {S : Finset X} {W : Finset Y} {n : X → Y → ℝ}
  {b a B L t : ℝ}

theorem square_sum (S : Finset X) (f : X → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ S.card * ∑ x ∈ S, (f x)^2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

theorem support_bound (f : X → ℝ) (h : ((S.filter fun x => f x ≠ 0).card:ℝ) ≤ t) :
    (∑ x ∈ S, f x)^2 ≤ t * ∑ x ∈ S, (f x)^2 := by
  let G := S.filter fun x => f x ≠ 0
  have e : ∑ x ∈ G, f x = ∑ x ∈ S, f x := by
    apply sum_subset (filter_subset _ _)
    intro x m u
    exact by_contra fun r => u (mem_filter.mpr ⟨m,r⟩)
  rw [← e]
  refine (square_sum G f).trans (mul_le_mul h ?_ (sum_nonneg (fun _ _ => sq_nonneg _))
    ((Nat.cast_nonneg _).trans h))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- Cauchy–Schwarz first within every family and then over the families.
W may omit the words whose omissions would meet the recorded leftovers. -/
theorem few_choices (ht : 0 ≤ t)
    (few : ∀ x ∈ S, ((W.filter fun y => n x y ≠ 0).card:ℝ) ≤ t)
    (count : ∀ y ∈ W, S.card * (∑ x ∈ S, (n x y)^2) ≤ B) :
    (∑ x ∈ S, ∑ y ∈ W, n x y)^2 ≤ t * (W.card * B) := by
  refine (square_sum S _).trans ?_
  have l := sum_le_sum fun x m => support_bound (n x) (few x m)
  have u := sum_le_sum count
  rw [← mul_sum,sum_comm] at l
  rw [← mul_sum,sum_const,nsmul_eq_mul] at u
  refine (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg S.card)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left u ht

end
end Designs.Resolvable.Omissions
