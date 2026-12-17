module

public import ResolvableDesigns.AuxiliaryLaw
public import ResolvableDesigns.TwoStages

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling
variable {ι α β : Type} [DecidableEq ι] [DecidableEq β]
  {n k l m t : ℕ} {a b c p u z : ℝ} {A : Finset ι}
  {d : Draw α} {V : α → ι → Finset (Fin n)} {B : ι → Finset (Fin n)}

/-- A test pays for the entire collection of points it needs, counted
separately in each batch. -/
def PointCost (d : Draw α) (V : α → ι → Finset (Fin n)) (a : ℝ) :=
  ∀ I : Finset ι, ∀ U : Finset (Fin n),
    d.prob (fun x => ∀ i ∈ I, U ⊆ V x i) ≤ (a^U.card)^I.card

theorem large_hits {d : Draw (Finset β)} (s : d.Spread p) (hp : 0 ≤ p)
    (A : Finset β) (m : 4*p*A.card ≤ b) :
    d.prob (fun x => b < ((A ∩ x).card:ℝ)) ≤ exp (-(b/4)) := by
  have low (j : ℕ) (v : b < j) : exp (b/2) ≤ (2:ℝ)^j := by
    have l : (1:ℝ)/2 ≤ log 2 := by
      have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at h
      linarith
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    linarith only [v,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg j : (0:ℝ) ≤ _)]
  have l : exp (b/2)*d.prob (fun x => b < ((A ∩ x).card:ℝ)) ≤
      Omissions.mean d (fun x => (2:ℝ)^(A ∩ x).card) := by
    rw [Draw.prob,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (d.pos i).le (by positivity)))
    intro i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (low _ (mem_filter.mp hi).2) (d.pos i).le
  apply le_of_mul_le_mul_left _ (exp_pos (b/2))
  rw [← exp_add]
  exact (l.trans (Exchange.spread_moment s hp A)).trans (exp_le_exp.mpr (by linarith))

theorem PointCost.tail (h : PointCost d V a) (ha : 0 ≤ a)
    (I : Finset ι) (U : Finset (Fin n)) (g : 4*(I.card:ℝ) ≤ b) :
    d.prob (fun x => a^U.card*b < ((I.filter fun i => U ⊆ V x i).card:ℝ)) ≤
      exp (-(a^U.card*b/4)) := by
  let f := fun x : α => I.filter fun i => U ⊆ V x i
  have t : (liftDraw d f).Spread (a^U.card) := by
    intro J
    refine le_trans ?_ (h J U)
    change d.prob (fun x => J ⊆ f x) ≤ _
    exact Draw.prob_le _ _ _ (fun _ m i v => (mem_filter.mp (m v)).2)
  have u := large_hits t (pow_nonneg ha _) I (b := a^U.card*b) (by
    linarith only [mul_le_mul_of_nonneg_left g (pow_nonneg ha U.card)])
  have e (x : α) : I ∩ f x = I.filter (fun i => U ⊆ V x i) := by unfold f; rw [inter_eq_right.mpr (filter_subset _ _)]
  change d.prob (fun x => a^U.card*b < ((I ∩ f x).card:ℝ)) ≤ _ at u
  simp_rw [e] at u
  exact u

end
end Designs.Resolvable.Batches
