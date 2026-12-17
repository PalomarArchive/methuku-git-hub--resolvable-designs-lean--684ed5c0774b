module

public import ResolvableDesigns.FiniteDraw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {s x y t : ℝ}

/-- The relative entropy summand from the manuscript. -/
def defect (s x : ℝ) := x*log (x/s)-x+s

theorem defect_nonneg (hs : 0 < s) (hx : 0 ≤ x) : 0 ≤ defect s x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa [defect] using hs.le
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hs h)) h.le
  rw [log_div hs.ne' h.ne',mul_sub x (s/x),mul_div_cancel₀ _ h.ne'] at a
  rw [defect,log_div h.ne' hs.ne']
  linarith

theorem change_base (hs : 0 < s) (ht : 0 < t) (hx : 0 ≤ x) :
    defect s x = defect t x + x*log (t/s)-t+s := by
  rcases hx.eq_or_lt with h|h
  · subst x
    unfold defect
    ring
  simp only [defect,log_div h.ne' hs.ne',log_div h.ne' ht.ne',log_div ht.ne' hs.ne']
  ring

/-- Compare first with the midpoint. This elementary lower bound will
let us estimate the entropy loss without differentiating at zero. -/
theorem square_bound (hs : 0 < s) (hx : 0 ≤ x) :
    (x-s)^2 ≤ 2*(x+s)*defect s x := by
  let t := (x+s)/2
  have ht : 0 < t := by unfold t;positivity
  have a := log_le_sub_one_of_pos (div_pos hs ht)
  rw [log_div hs.ne' ht.ne'] at a
  have u : 1-s/t ≤ log (t/s) := by rw [log_div ht.ne' hs.ne'];linarith
  have l : x*(1-s/t)-t+s ≤ defect s x := by
    rw [change_base hs ht hx]
    linarith [defect_nonneg ht hx,mul_le_mul_of_nonneg_left u hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by positivity))
  have eq : x+s = 2*t := by unfold t;ring
  rw [eq]
  field_simp
  dsimp [t]
  exact le_of_eq (by ring)

theorem defect_log (hs : 0 < s) (hx : 0 ≤ x) : x-s ≤ x*log (x/s) := by
  have h := defect_nonneg hs hx
  unfold defect at h
  linarith

end
end Designs.Resolvable.Entropy
