module

public import ResolvableDesigns.CorrectionScale

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Greedy Sampling Filter Patch
variable {n k t r v m u w : ℕ} {a p ρ β δ τ ξ : ℝ}
  {F R A : Family n k} {Y Z Q : Board n r} {x : Fin n} {i : Fin r} {T : Face n k}
variable {P : ℝ} {b c z l j : ℕ}

theorem Correction.work (_h : Correction k a P ρ β ξ)
    (w₁ : (w:ℝ) ≤ ξ*n) (z₁ : (z:ℝ) ≤ ξ*r) :
    ((r*w+n*z:ℕ):ℝ) ≤ 2*ξ*n*r := by
  push_cast
  linarith only [mul_le_mul_of_nonneg_left w₁ (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left z₁ (Nat.cast_nonneg (α := ℝ) n)]

theorem Correction.products (h : Correction k a P ρ β ξ) (hk : 1 ≤ k)
    (b₁ : β*r/2 ≤ b) (c₁ : β*n/2 ≤ c) (w₁ : (w:ℝ) ≤ ξ*n) (z₁ : (z:ℝ) ≤ ξ*r) :
    (r*w+n*z)*k ≤ c*b ∧ r*w+n*z ≤ b*c := by
  have := h.pos
  have e : (r*w+n*z)*k ≤ c*b := by
    have f : ((r*w+n*z:ℕ):ℝ)*k ≤ (c:ℝ)*b := by
      linarith only [mul_le_mul_of_nonneg_right (h.work w₁ z₁) (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_right h.cost (by positivity : 0 ≤ (n:ℝ)*r),
        mul_le_mul c₁ b₁ (by positivity) (by positivity)]
    exact_mod_cast f
  exact ⟨e,by rw [mul_comm b];exact (Nat.le_mul_of_pos_right _ hk).trans e⟩

theorem Correction.loss (h : Correction k a P ρ β ξ)
    (c₁ : (c:ℝ) ≤ β*n) (w₁ : (w:ℝ) ≤ ξ*n) (z₁ : (z:ℝ) ≤ ξ*r)
    (deg : j ≤ r) (total : ρ*n*r ≤ m) :
    ((r*w+n*z:ℕ):ℝ) + 2*((2*c*k:ℕ):ℝ)*j ≤ P^2*m/8192 := by
  have := h.pos
  push_cast
  have s := h.work w₁ z₁
  push_cast at s
  linarith only [s,mul_le_mul_of_nonneg_right h.below (by positivity : 0 ≤ (n:ℝ)*r),
    mul_le_mul_of_nonneg_right h.lost (by positivity : 0 ≤ (n:ℝ)*r),
    mul_le_mul_of_nonneg_left total (sq_nonneg P),
    mul_le_mul_of_nonneg_right (mul_le_mul c₁ (Nat.cast_le (α := ℝ) |>.mpr deg)
      (by positivity) (by positivity)) (Nat.cast_nonneg (α := ℝ) k)]

theorem Correction.link_load (h : Correction k a P ρ β ξ) (ha : 0 < a)
    (b₁ : (b:ℝ) ≤ β*r) (c₁ : (c:ℝ) ≤ β*n) (scale : a*n*j ≤ r) :
    ((b+(3*b+(2*c*k+c)*j):ℕ):ℝ) ≤ P*ρ/2*r := by
  have := h.pos
  have d : (n:ℝ)*j ≤ r/a := (le_div_iff₀' ha).mpr (by rwa [← mul_assoc])
  have e := mul_le_mul_of_nonneg_right h.links (Nat.cast_nonneg (α := ℝ) r)
  rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at e
  push_cast
  have f : (c:ℝ)*j ≤ β*(r/a) := (mul_le_mul_of_nonneg_right c₁ (Nat.cast_nonneg (α := ℝ) j)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d (by positivity))
  have l := mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 2*(k:ℝ)+1)
  rw [← mul_div_assoc,div_mul_eq_mul_div] at l
  rw [mul_comm (β*(r:ℝ)),mul_assoc] at l
  rw [mul_assoc (2*(k:ℝ)+1) β (r:ℝ)] at e
  linarith only [b₁,e,l]

end
end Designs.Resolvable.ArrayPlan
