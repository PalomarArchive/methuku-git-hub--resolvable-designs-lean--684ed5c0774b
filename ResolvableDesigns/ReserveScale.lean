module

public import ResolvableDesigns.ReserveDraw
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L : ℕ} {δ ν ε : ℝ} {F : Family n k}

/-- Half the leading term is a lower bound after rounding. -/
theorem round_half {x : ℝ} (h : 2 ≤ x) :
    1 ≤ ⌊x⌋₊ ∧ x/2 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := by
  have a := Nat.lt_floor_add_one x
  exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ ⌊x⌋₊ by linarith),
    by linarith, Nat.floor_le (by linarith)⟩

/-- The estimates allow any sufficiently small fixed density δ. -/
theorem scaled_plan (hk : t < k) (ht : 2 ≤ t) (hn : 2*k ≤ n)
    (hnν : 2 ≤ ν * n) (hnδ : 2 ≤ δ * (n : ℝ)^(t-1))
    (rows : (overhead k : ℝ)*δ ≤ 1)
    (links : (overhead k : ℝ)*δ ≤ ν/2)
    (host : (delta 1 F : ℝ) ≤ (factor k : ℝ)⁻¹ * (n : ℝ)^(k-1)) :
    Plan t ⌊δ * (n : ℝ)^(t-1)⌋₊ ⌊ν * n⌋₊ F := by
  obtain ⟨mp,_,mu⟩ := round_half hnδ
  obtain ⟨lp,ll,_⟩ := round_half hnν
  refine ⟨hn,ht,hk,mp,lp,?_,?_,?_⟩
  · have fp : (0 : ℝ) < factor k := Nat.cast_pos.mpr (factor_pos _)
    exact_mod_cast (le_inv_mul_iff₀ fp).mp host
  · have c := mul_le_mul_of_nonneg_left mu (Nat.cast_nonneg (overhead k))
    rw [← mul_assoc] at c
    exact_mod_cast c.trans (mul_le_of_le_one_left (by positivity) rows)
  · have c := mul_le_mul_of_nonneg_left mu (Nat.cast_nonneg (overhead k))
    rw [← mul_assoc] at c
    have pow : (n : ℝ)^(t-1) = (n : ℝ)^(t-1-1) * n := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have d := (mul_le_mul_of_nonneg_right links (pow_nonneg (Nat.cast_nonneg n) (t-1)))
    have e : ν/2 * (n : ℝ)^(t-1) ≤ (n : ℝ)^(t-1-1) * (⌊ν*n⌋₊ : ℝ) := by
      rw [pow]
      exact (show ν/2 * ((n : ℝ)^(t-1-1)*n) = (n : ℝ)^(t-1-1)*(ν*n/2) by ring).le.trans
        (mul_le_mul_of_nonneg_left ll (by positivity))
    exact_mod_cast c.trans (d.trans e)

theorem scaled_price (hk : t ≤ k) (ht : 1 ≤ t) (hn : 0 < n)
    (hm : (m : ℝ) ≤ δ * (n : ℝ)^(t-1)) (small : (k : ℝ)*factor k*δ ≤ ε) :
    (k : ℝ)*m*unitCost n k ≤ ε / (n : ℝ)^d k t := by
  have pn : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold unitCost
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (k : ℝ)*(δ*(n : ℝ)^(t-1))*factor k * (n : ℝ)^d k t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)) (by positivity)
    _ = ((k : ℝ)*factor k*δ) * ((n : ℝ)^(t-1) * (n : ℝ)^d k t) := by ring
    _ ≤ _ := by
      rw [← pow_add,show t-1 + d k t = k-1 by unfold d;omega]
      exact mul_le_mul_of_nonneg_right small (by positivity)

end
end Designs.Resolvable.Greedy
