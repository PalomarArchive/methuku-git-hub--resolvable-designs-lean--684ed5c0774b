module

public import ResolvableDesigns.OfferMean
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}
  {p : Fin q → Fin q → ℝ} {o w : Order q} {m : ℕ}

theorem row_upper (h : ∀ i j, 0 ≤ p i j) (mass : ∀ i, ∑ j, p i j = 1) (i j : Fin q) :
    p i j ≤ 1 :=
  (single_le_sum (f := p i) (fun _ _ => h _ _) (mem_univ j)).trans_eq (mass i)

theorem expected_pos (hq : 2 ≤ q) {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) (a : ℕ) :
    0 < expected q z a := by
  have u : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  exact add_pos_of_pos_of_nonneg hz (mul_nonneg (sub_nonneg.mpr hu) (by positivity))

/-- Jensen for the logarithm, summed over the ranks of the exposed row. -/
theorem log_average (hq : 2 ≤ q) (h : ∀ i j, 0 ≤ p i j) (mass : ∀ i, ∑ j, p i j = 1)
    (hi : 0 < p i (w i)) :
    (∑ o : Order q, log (offer p o w i)) ≤
      ∑ o : Order q, log (expected q (p i (w i)) (o i).val) := by
  let E := fun a : Fin q => expected q (p i (w i)) a.val
  have pe (a : Fin q) : 0 < E a := expected_pos hq hi (row_upper h mass i (w i)) _
  have e := offer_average hq mass w i (fun a => (E a)⁻¹)
  change (∑ o : Order q, (E (o i))⁻¹*offer p o w i) =
    ∑ o : Order q, (E (o i))⁻¹*E (o i) at e
  have u (o : Order q) : log (offer p o w i) - log (E (o i)) ≤
      (E (o i))⁻¹ * offer p o w i - (E (o i))⁻¹ * E (o i) := by
    rw [inv_mul_cancel₀ (pe _).ne',← log_div (offer_pos h o hi).ne' (pe _).ne',
      mul_comm,← div_eq_mul_inv]
    exact log_le_sub_one_of_pos (div_pos (offer_pos h _ hi) (pe _))
  have g := sum_le_sum (s := univ) fun o _ => u o
  rw [sum_sub_distrib,sum_sub_distrib,e,sub_self,sub_nonpos] at g
  exact g

theorem offer_bound (hq : 2 ≤ q) (h : ∀ i j, 0 ≤ p i j) (mass : ∀ i, ∑ j, p i j = 1)
    (hi : 0 < p i (w i)) :
    q * (∑ o : Order q, log (offer p o w i)) ≤ q.factorial * rebate q (p i (w i)) := by
  refine (mul_le_mul_of_nonneg_left (log_average hq h mass hi) (Nat.cast_nonneg q)).trans_eq ?_
  have e := uniform i (fun a => log (expected q (p i (w i)) a.val))
  rw [e,rebate,Fin.sum_univ_eq_sum_range (fun a => log (expected q (p i (w i)) a))]

end
end Designs.Resolvable.Entropy
