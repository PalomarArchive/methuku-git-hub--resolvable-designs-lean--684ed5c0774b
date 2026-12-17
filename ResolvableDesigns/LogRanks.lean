module

public import ResolvableDesigns.LogRemainder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y t σ : ℝ}

theorem harmonic (q : ℕ) (hq : 1 ≤ q) :
    ∑ i ∈ range q, (((i : ℝ)+1)⁻¹) ≤ 1+log q := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have v := one_sub_inv_le_log_of_pos (by positivity : 0 < ((n : ℝ)+1)/n)
    rw [log_div (by positivity) hp.ne',inv_div] at v
    have e : 1-(n : ℝ)/(n+1) = ((n : ℝ)+1)⁻¹ := by field_simp;ring
    rw [sum_range_succ,Nat.cast_succ]
    linarith

/-- The unused mass in a uniform order with i later rows. -/
def rank (q i : ℕ) := ((i : ℝ)+1)/q
def slope (q i : ℕ) := 1-(i : ℝ)/((q : ℝ)-1)
def centre (q : ℕ) := (q : ℝ)⁻¹

theorem rank_pos (hq : 1 ≤ q) (i : ℕ) : 0 < rank q i :=
  div_pos (by positivity) (Nat.cast_pos.mpr hq)

theorem rank_sum (hq : 1 ≤ q) :
    ∑ i ∈ range q, (rank q i)⁻¹ ≤ (q : ℝ)*(1+log q) := by
  simp only [rank,inv_div]
  simp only [div_eq_mul_inv,← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic q hq) (Nat.cast_nonneg _)

theorem rank_log (hq : 1 ≤ q) :
    ∑ i ∈ range q, log (rank q i) = log (q.factorial : ℝ) - q*log q := by
  have p : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have e (i : ℕ) : log (rank q i) = log ((i : ℝ)+1)-log q :=
    log_div (by positivity) p.ne'
  simp only [e,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [← log_prod (fun _ _ => by positivity)]
  have g : (∏ i ∈ range q, ((i : ℝ)+1)) = (q.factorial : ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial q
  rw [g]

theorem rank_lower (hq : 1 ≤ q) :
    -(q : ℝ) ≤ ∑ i ∈ range q, log (rank q i) := by
  have p : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have z := Real.pow_div_factorial_le_exp _ p.le q
  have e := log_le_log (by positivity) z
  rw [log_div (by positivity) (by positivity), log_pow,log_exp] at e
  rw [rank_log hq]
  linarith

theorem slope_bound (hq : 2 ≤ q) {i : ℕ} (hi : i ∈ range q) :
    0 ≤ slope q i ∧ slope q i ≤ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ)-1 := by linarith
  have u : (i : ℝ)+1 ≤ q := by exact_mod_cast (mem_range.mp hi : i+1 ≤ q)
  unfold slope
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith)),sub_le_self _ (by positivity)⟩

theorem rank_eq (hq : 2 ≤ q) (i : ℕ) (x : ℝ) :
    rank q i + slope q i * (x-centre q) =
      x + (1-x)*((i : ℝ)/((q : ℝ)-1)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ)-1 := by linarith
  have qp : 0 < (q : ℝ) := by linarith
  unfold rank slope centre
  field_simp
  ring

end
end Designs.Resolvable.Entropy
