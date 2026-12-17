module

public import ResolvableDesigns.PairDefect

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {M D f c χ C J σ : ℝ}
  {A : Fin q → Fin q → ℝ} {μ : Order q → ℝ}

/-- The loss from perturbing the matrix of permutation marginals
is quadratic in the total number of missing cells. -/
def error (q : ℕ) (C : ℝ) := 1+(q:ℝ)^2*C

theorem Parameters.pair_bound (g : Parameters q σ C) (p : 0 < M) (a : ∀ i j, 0 ≤ A i j)
    (tot : ∑ i, ∑ j, A i j = D) (e : D + f = q*M)
    (h : ∀ w, 0 ≤ μ w) (mass : ∑ w, μ w = 1)
    (close : ∀ i j, |A i j/M - row μ i j| ≤ f/M)
    (hp : 0 ≤ J) (hj : (1-σ/2)*M ≤ J) (hc : 0 ≤ c) (eq : c = 1-2*σ) :
    c*(term M D + ∑ i, ∑ j, term M (A i j)) ≤
      -2*c*f + J * kl μ + error q C*(f^2/M) := by
  have hq : 1 ≤ q := le_trans (by decide) g.large.two
  have d : 0 ≤ D := tot ▸ sum_nonneg fun i _ => sum_nonneg fun j _ => a i j
  have u := first_order hq p d e
  have v := second_order hq p a tot e
  have t := g.total p a h mass close
  have z := g.large.cost h mass
  have s : 0 ≤ ∑ i, ∑ j, defect (centre q) (row μ i j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      defect_nonneg (inv_pos.mpr (Nat.cast_pos.mpr hq)) (row_nonneg h _ _)
  have r : c*(M*(1+σ/2)) ≤ J*(1-σ) := eq ▸ room p (by linarith) hj
  have y : 0 ≤ error q C := add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) g.pos.le)
  have l := mul_le_of_le_one_left (mul_nonneg y (div_nonneg (sq_nonneg f) p.le))
    (show c ≤ 1 by linarith [g.large.pos])
  unfold error at l ⊢
  rw [v]
  linarith only [mul_le_mul_of_nonneg_left u hc,mul_le_mul_of_nonneg_left t hc,
    mul_le_mul_of_nonneg_right r s,mul_le_mul_of_nonneg_left z hp,l]

end
end Designs.Resolvable.Entropy
