module

public import ResolvableDesigns.LogRanks

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y t σ : ℝ}

def cost (q : ℕ) (x : ℝ) :=
  ∑ i ∈ range q, rem (centre q) (rank q i) (slope q i) x

theorem cost_small (hq : 2 ≤ q) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    cost q x ≤ (q : ℝ)*(1+log q)*(x-centre q)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rank_sum (by omega : 1 ≤ q)) (sq_nonneg _))
  unfold cost
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply rem_small (rank_pos (by omega) _) (slope_bound hq hi).2 hx
  intro e
  rw [rank_eq hq]
  have hp : 0 < (q : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  exact add_pos_of_pos_of_nonneg e (mul_nonneg (sub_nonneg.mpr hx') (by positivity))

theorem cost_large (hq : 2 ≤ q) (h : centre q ≤ x) (hx' : x ≤ 1) :
    cost q x ≤ x*q := by
  have hs : 0 < centre q := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have b (i : ℕ) (hi : i ∈ range q) :
      rem (centre q) (rank q i) (slope q i) x ≤ -(x*log (rank q i)) := by
    apply rem_large hs (rank_pos (by omega) _) (slope_bound hq hi).1 h
    rw [rank_eq hq]
    have u := (slope_bound hq hi).1
    unfold slope at u
    linarith [mul_nonneg (sub_nonneg.mpr hx') u]
  apply (sum_le_sum b).trans
  rw [sum_neg_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (rank_lower (by omega : 1 ≤ q)) (hs.le.trans h)]

def threshold (σ : ℝ) := exp (1+1/σ)

theorem rank_estimate (hq : 2 ≤ q) (hσ : 0 < σ)
    (large : 2*(threshold σ + 1) * ((1+log q)/q) ≤ σ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    cost q x ≤ q*σ*defect (centre q) x := by
  have qp : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hp : 0 < (q : ℝ) := by linarith
  have hs : 0 < centre q := inv_pos.mpr hp
  rcases le_total x (centre q * threshold σ) with small|big
  · refine (cost_small hq hx hx').trans (charge_small hs hx (by
      have := log_nonneg qp
      positivity) ?_)
    have h := mul_le_mul_of_nonneg_right small
      (show 0 ≤ (q : ℝ)*(1+log q) by have := log_nonneg qp; positivity)
    have e : 2*(centre q*threshold σ+centre q)*((q : ℝ)*(1+log q)) =
        q * (2*(threshold σ+1)*((1+log q)/q)) := by
      unfold centre
      field_simp
    linarith [mul_le_mul_of_nonneg_left large hp.le]
  · have s : 1 ≤ threshold σ := one_le_exp_iff.mpr (by positivity)
    apply (cost_large hq ((le_mul_of_one_le_right hs.le s).trans big) hx').trans
    linarith [mul_le_mul_of_nonneg_left (charge_large hs hσ big) hp.le]

end
end Designs.Resolvable.Entropy
