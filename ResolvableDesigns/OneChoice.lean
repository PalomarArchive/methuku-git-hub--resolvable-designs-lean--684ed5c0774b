module

public import ResolvableDesigns.FiniteDraw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {β : Type} [DecidableEq β]

/-- Each test block can be paid for at the present step or later. Only
one block is chosen now, even when several are eligible. -/
theorem one_choice (s : Finset β) (ne : s.Nonempty) (p q : β → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, 0 ≤ q b)
    (cost : ∀ b ∈ s, (s.card : ℝ)⁻¹ ≤ p b) (T : Finset β) :
    (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∏ b ∈ T.erase i, q b) ≤ ∏ b ∈ T, (p b + q b) := by
  have sn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  induction T using Finset.induction_on with
  | empty => simp [sn.ne']
  | @insert b T hb ih =>
    let z := ∏ y ∈ T, q y
    have z0 : 0 ≤ z := prod_nonneg (fun i _ => hq i)
    have step (i : β) (_ : i ∈ s) :
        (∏ y ∈ (insert b T).erase i, q y) ≤
          (if b = i then z else 0) + q b * ∏ y ∈ T.erase i, q y := by
      by_cases h : b = i
      · subst i
        rw [erase_insert hb,ite_eq_left rfl]
        exact le_add_of_nonneg_right (mul_nonneg (hq _) (prod_nonneg (fun i _ => hq i)))
      · rw [erase_insert_of_ne h,prod_insert (fun m => hb (mem_of_mem_erase m)),
          ite_eq_right h,zero_add]
    have pay : (s.card : ℝ)⁻¹ * (∑ i ∈ s, if b = i then z else 0) ≤ p b * z := by
      by_cases h : b ∈ s
      · rw [sum_ite_eq_of_mem s b (fun _ => z) h]
        exact mul_le_mul_of_nonneg_right (cost b h) z0
      · simp [h]
        exact mul_nonneg (hp b) z0
    have later : z ≤ ∏ i ∈ T, (p i + q i) :=
      prod_le_prod₀ (fun i _ => hq i) (fun i _ => le_add_of_nonneg_left (hp i))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum step) (inv_nonneg.mpr sn.le)).trans ?_
    rw [sum_add_distrib,← mul_sum,mul_add,mul_left_comm _ (q b),prod_insert hb,add_mul]
    exact add_le_add (pay.trans (mul_le_mul_of_nonneg_left later (hp b)))
      (mul_le_mul_of_nonneg_left ih (hq b))

end
end Designs.Resolvable.Greedy
