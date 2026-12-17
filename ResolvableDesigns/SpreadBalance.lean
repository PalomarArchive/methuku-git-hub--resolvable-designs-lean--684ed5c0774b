module

public import ResolvableDesigns.RealisedBound

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {g a b d k : ℕ} {p q M : ℝ}

theorem balance (h : 1 ≤ M) (u : 0 ≤ p) (v : 0 ≤ q)
    (hg : g ≤ d) (hb : b ≤ d) (e : k*d+g ≤ a+b) :
    (p*M)^g/M^a * (q/M)^b ≤ ((1+p)*(1+q)/M^k)^d := by
  have z : 0 < M := zero_lt_one.trans_le h
  have x : p^g ≤ (1+p)^d :=
    (pow_le_pow_left₀ u (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right u) hg)
  have y : q^b ≤ (1+q)^d :=
    (pow_le_pow_left₀ v (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right v) hb)
  have w := mul_le_mul x y (pow_nonneg v _) (by positivity)
  have l := mul_le_mul w (pow_le_pow_right₀ h e) (pow_nonneg z.le _) (by positivity)
  rw [pow_add,pow_add, pow_mul] at l
  rw [mul_pow,div_pow,div_pow,mul_pow,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [l]

def extraFactor (k : ℕ) (ρ : ℝ) := (1+groundFactor k)*(1+48/ρ)

theorem extra_pos (k : ℕ) {ρ : ℝ} (h : 0 < ρ) : 0 < extraFactor k ρ := by
  have := Omissions.factor_pos (2*k)
  unfold extraFactor groundFactor
  positivity

end
end Designs.Resolvable.Exchange
