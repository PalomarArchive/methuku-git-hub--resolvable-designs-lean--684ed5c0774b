module

public import ResolvableDesigns.Perturbation
public import ResolvableDesigns.PermutationEstimate

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {M D f c χ C J σ : ℝ}
  {A : Fin q → Fin q → ℝ} {μ : Order q → ℝ}

def term (M x : ℝ) := x*log (x/M)

theorem term_expansion (p : 0 < M) {z x : ℝ} (hz : 0 < z) (hx : 0 ≤ x) :
    term M x = M*defect z (x/M) + x*log z + x-M*z := by
  rcases hx.eq_or_lt with h|h
  · rw [← h];simp [term,defect]
  rw [term,defect,log_div (div_pos h p).ne' hz.ne']
  field_simp
  ring

theorem first_order (hq : 1 ≤ q) (p : 0 < M) (d : 0 ≤ D) (e : D + f = q * M) :
    term M D ≤ D*log q - f + f^2/M := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have u : (0:ℝ) < q := by linarith
  have t := defect_upper u (div_nonneg d p.le)
  have a := t.trans (div_le_self (sq_nonneg _) hq')
  have b : D/M-(q:ℝ) = -f/M := by
    rw [div_sub' p.ne']
    congr 1
    linarith
  rw [b,div_pow,neg_sq] at a
  have y := mul_le_mul_of_nonneg_left a p.le
  rw [show M*(f^2/M^2)=f^2/M from by field_simp] at y
  rw [term_expansion p u d]
  linarith only [e,y]

theorem second_order (hq : 1 ≤ q) (p : 0 < M) (a : ∀ i j, 0 ≤ A i j)
    (tot : ∑ i, ∑ j, A i j = D) (e : D + f = q*M) :
    (∑ i, ∑ j, term M (A i j)) =
      M*(∑ i, ∑ j, defect (centre q) (A i j/M)) - D*log q - f := by
  have u : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have z : 0 < centre q := inv_pos.mpr u
  simp only [fun i j => term_expansion p z (a i j),sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_mul,tot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,centre,log_inv]
  rw [mul_inv_cancel₀ u.ne',mul_one]
  linarith only [e]

end
end Designs.Resolvable.Entropy
