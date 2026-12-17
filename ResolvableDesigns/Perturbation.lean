module

public import ResolvableDesigns.DefectUpper
public import ResolvableDesigns.LogRemainder

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {s x y z a χ θ : ℝ}

theorem smooth_square (hθ : 0 < θ) (hu : θ ≤ 1) (e : z = (1-θ)*y+θ*s) :
    (x-z)^2 + |x-y| * |z-s| ≤ (2+1/θ^2)*(x-y)^2 + 3*θ^2*(y-s)^2 := by
  have h : |z-s| ≤ |y-s| := by
    rw [show z-s=(1-θ)*(y-s) by rw [e];ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hθ.le)
  have g : |x-y| * |y-s| ≤ 1/θ^2*(x-y)^2+θ^2*(y-s)^2 := by
    have t := sq_nonneg (|x-y| - θ^2*|y-s|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at t
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [t,mul_nonneg (sq_nonneg θ)
      (mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (y-s)))]
  have u := (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans g
  rw [e] at u ⊢
  linarith only [u,sq_nonneg (x-y-θ*(y-s))]

theorem perturb_bound (hs : 0 < s) (hs' : s ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (ht : 0 < θ) (ht' : θ ≤ 1)
    (size : 12*θ ≤ χ*s) :
    defect s x ≤ (1+χ)*defect s y + (2+1/θ^2)/(θ*s)*(x-y)^2 := by
  let z := (1-θ)*y+θ*s
  have u := intermediate hs hx hy (mul_pos ht hs)
    (mul_le_of_le_one_left hs.le ht')
    (show θ*s ≤ z from le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht') hy))
  have v := u.trans (add_le_add_right
    (div_le_div_of_nonneg_right (smooth_square ht ht' rfl) (mul_pos ht hs).le) _)
  have small : 2*(y+s)*(3*θ/s) ≤ χ := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    linarith only [size,mul_le_mul_of_nonneg_right (add_le_add hy' hs') ht.le]
  have r := charge_small hs hy (by positivity : 0 ≤ 3*θ/s) small
  refine v.trans ?_
  rw [add_div,div_mul_eq_mul_div,show 3*θ^2*(y-s)^2/(θ*s)=3*θ/s*(y-s)^2 by field_simp]
  linarith only [r]

/-- A uniform, quadratic perturbation estimate for the entropy summand,
including the boundary y = 0. -/
theorem perturb (hs : 0 < s) (hs' : s ≤ 1) (hχ : 0 < χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 →
       defect s x ≤ (1+χ)*defect s y + C*(x-y)^2 := by
  let θ := min 1 (χ*s/12)
  have p : 0 < θ := by unfold θ;positivity
  refine ⟨(2+1/θ^2)/(θ*s),by positivity,fun _ _ hx hy hu =>
    perturb_bound hs hs' hx hy hu p (min_le_left _ _) ?_⟩
  linarith only [show θ ≤ χ*s/12 from min_le_right _ _]

end
end Designs.Resolvable.Entropy
