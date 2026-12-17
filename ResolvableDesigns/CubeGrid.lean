module

public import ResolvableDesigns.LayoutScale
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open ArrayPlan Sampling Filter Real Rectangles
variable {n r t g j k v : ℕ} {α β δ ε η p : ℝ}

/-- Dimension j gives 2^j groups. An inverse polynomial in j can
absorb the cubic factor in the rectangle price. -/
def density (j : ℕ) := 1 / (j:ℝ)^4

theorem power_cut (a : ℝ) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, a*(j:ℝ)^k ≤ 2^j := by
  filter_upwards [large_cut a k (log_pos (by norm_num : (1:ℝ) < 2))] with j u
  rwa [mul_comm _ (j:ℝ),exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)] at u

theorem mesh_identity (k : ℕ) (a : 1 ≤ j) :
    mesh k (density j)*(j:ℝ)^(4*k*3) = mesh k 1 := by
  have b : (0:ℝ) < j := by positivity
  unfold mesh density tolerance
  rw [pow_mul,pow_mul,div_pow,one_pow,one_pow]
  field_simp

theorem radius_identity (k : ℕ) (a : 1 ≤ j) :
    (radius k (density j))^2*(j:ℝ)^(4*k*3*2) = (radius k 1)^2 := by
  rw [pow_mul,← mul_pow,radius,radius,div_mul_eq_mul_div,mesh_identity k a]

theorem mesh_scale (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, 4*(k:ℝ)^2 ≤ mesh k (density j)*2^j := by
  have e : 0 < mesh k 1 := by unfold mesh tolerance;positivity
  filter_upwards [eventually_ge_atTop 1,power_cut (4*(k:ℝ)^2 / mesh k 1) (4*k*3)]
    with j a b
  have d : 0 < (j:ℝ)^(4*k*3) := by positivity
  have z := (div_le_iff₀ e).mp (show (4*(k:ℝ)^2*(j:ℝ)^(4*k*3))/mesh k 1 ≤ 2^j by
    rw [← div_mul_eq_mul_div];exact b)
  apply le_of_mul_le_mul_right _ d
  rw [mul_right_comm (mesh _ _) (2^j),mesh_identity _ a,mul_comm (mesh _ _)]
  exact z

theorem radius_scale (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ j : ℕ in atTop, 8*((k:ℝ)+1)*(2^j)^k ≤ exp ((radius k (density j))^2*2^j) := by
  let A := 8*((k:ℝ)+1)
  have y : 0 < A := by unfold A;positivity
  have e : 0 < (radius k 1)^2 := by unfold radius mesh tolerance; positivity
  filter_upwards [eventually_ge_atTop 1,
    power_cut ((A+k*log 2)/(radius k 1)^2) (4*k*3*2+1)] with j a b
  rw [pow_succ (j:ℝ),← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ e] at b
  have p : (A+k*log 2)*j ≤ (radius k (density j))^2*2^j := by
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)^(4*k*3*2) by positivity)
    rw [mul_right_comm _ (2^j),radius_identity _ a]
    linarith only [b]
  change A * ((2:ℝ)^j)^k ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul y.ne' (by positivity),log_pow,log_pow]
  apply le_trans _ p
  have m : (1:ℝ) ≤ j := by exact_mod_cast a
  linarith only [log_le_sub_one_of_pos y,le_mul_of_one_le_right y.le m]

theorem eventual_grid (hk : 2 ≤ k) : ∀ᶠ j : ℕ in atTop, Grid k (2^j) (density j) := by
  filter_upwards [mesh_scale k,radius_scale k hk] with j a b
  exact ⟨by positivity,by simpa using a,by simpa using b⟩

end
end Designs.Resolvable.Layout
