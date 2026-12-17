module

public import ResolvableDesigns.QuotaPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

@[expose] public section
namespace Designs.Resolvable.Quota
open Finset
open scoped Classical
noncomputable section

variable {p r m d a z w l E M : ℝ}

/-- p is the available fraction of colours, denoted by p^k in Section 12. -/
theorem cost_shortfall (hp : 0 < p) (p1 : p ≤ 1) (pm : 0 < m)
    (pM : 0 ≤ M)
    (size : l ≤ (1+p/1024)*p*r)
    (cap : M*r ≤ (1+p/1024)*m)
    (col : (1-p/1024)*p*m ≤ z) :
    l*M - z ≤ p^2*m/256 := by
  have e : (1+p/1024)^2 - (1-p/1024) ≤ p/256 := by
    nlinarith [mul_le_mul_of_nonneg_left p1 hp.le]
  calc
    _ ≤ (1+p/1024)*p*r*M - (1-p/1024)*p*m := by gcongr
    _ = (1+p/1024)*p*(M*r) - (1-p/1024)*p*m := by ring
    _ ≤ (1+p/1024)*p*((1+p/1024)*m) - (1-p/1024)*p*m := by gcongr
    _ = ((1+p/1024)^2 - (1-p/1024)) * (p*m) := by ring
    _ ≤ p/256 * (p*m) := by gcongr
    _ = _ := by ring

theorem margins (hp : 0 < p) (p1 : p ≤ 1) (pr : 0 < r) (pm : 0 < m)
    (pd : 0 ≤ d) (pa : 0 ≤ a) (pe : 0 ≤ E) (pM : 0 ≤ M)
    (degree : d ≤ p^2*r/1024)
    (small : a ≤ p*r/4) (large : p*r/8 ≤ a)
    (size : l ≤ (1+p/1024)*p*r)
    (cap : M*r ≤ (1+p/1024)*m)
    (col : (1-p/1024)*p*m ≤ z)
    (pair : p^2*m/2 ≤ w)
    (err : E ≤ p^2*m/256) :
    a+d ≤ p*r/2 ∧ (a+d)*M < z ∧ 2*l*(2*(m*d)+r*E) < a*r*w := by
  have dh : d ≤ p*r/1024 := degree.trans (by gcongr; nlinarith)
  have ad : a+d ≤ p*r/3 := by linarith [mul_pos hp pr]
  have u : M*r ≤ 2*m := cap.trans (by gcongr; linarith)
  have v : l ≤ 2*p*r := size.trans (by gcongr; linarith)
  refine ⟨by linarith [mul_pos hp pr],?_,?_⟩
  · calc
      _ ≤ p*r/3*M := by gcongr
      _ = p/3*(M*r) := by ring
      _ ≤ p/3*(2*m) := by gcongr
      _ < (1-p/1024)*p*m := by
        rw [show p/3*(2*m) = 2/3*p*m by ring]
        gcongr
        linarith
      _ ≤ _ := col
  · calc
      _ ≤ 2*(2*p*r)*(2*(m*(p^2*r/1024))+r*(p^2*m/256)) := by gcongr
      _ = (3/128)*(p^3*r^2*m) := by ring
      _ < (1/16)*(p^3*r^2*m) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (p*r/8)*r*(p^2*m/2) := by ring
      _ ≤ _ := by gcongr

end
end Designs.Resolvable.Quota
