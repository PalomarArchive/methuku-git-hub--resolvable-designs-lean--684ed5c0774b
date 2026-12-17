module

public import ResolvableDesigns.CellError
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ} {z : Matrix n r}

/-- Pointwise bound on the inverse, using a global maximum. -/
theorem Dense.inverse_estimate (a : Dense D A B h δ) (zero : z ∈ zeroRows B)
    (hc : 0 ≤ c) (b : Bounded (mass A B (change B z)) (r*c)) :
    Bounded z (8*c) := by
  intro i x
  obtain ⟨⟨j,y⟩,_,top⟩ := exists_max_image (univ : Finset (Fin r × Fin n))
    (fun u => |z u.1 u.2|) ⟨(i,x),mem_univ _⟩
  let m := |z j y|
  have hm : 0 ≤ m := abs_nonneg _
  have le : Bounded z m := fun l u => top (l,u) (mem_univ _)
  apply (le i x).trans
  have e : ((r : ℝ)-h) * m ≤ 2*((r : ℝ)*m/16+r*c) := by
    have q : 0 ≤ (r : ℝ)-h := by linarith [a.half,Nat.cast_nonneg (α := ℝ) h]
    refine column_bound q (Nat.cast_nonneg h) (by positivity) (z j) (B j) (zero.1 j) ?_ y
    intro u hu
    have v := a.correction_error le zero hm hu
    have u₁ := (abs_sub_abs_le_abs_sub _ _).trans v
    linarith [b j u]
  have g := mul_le_mul_of_nonneg_right a.half hm
  apply le_of_mul_le_mul_left _ a.pos
  linarith [show 0 ≤ (r : ℝ)*m by positivity]

theorem Dense.injective (a : Dense D A B h δ) : Function.Injective (adjust a) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have eq : mass A B (change B z.val) = 0 := congrArg Subtype.val hz
  have le := a.inverse_estimate z.property (le_refl 0) (by rw [eq]; simp [Bounded])
  apply Subtype.ext
  funext i x
  have u := le i x
  simpa using u

theorem Dense.solve (a : Dense D A B h δ) {w : Matrix n r}
    (zero : w ∈ zeroRows B) (hc : 0 ≤ c) (b : Bounded w (r*c)) :
    ∃ z : Matrix n r, z ∈ zeroRows B ∧ Bounded z (8*c) ∧
      mass A B (change B z) = w := by
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective a.injective ⟨w,zero⟩
  have eq : mass A B (change B z.val) = w := congrArg Subtype.val hz
  exact ⟨z.val,z.property,a.inverse_estimate z.property hc (eq.symm ▸ b),eq⟩

end
end Designs.Resolvable.Fractional
