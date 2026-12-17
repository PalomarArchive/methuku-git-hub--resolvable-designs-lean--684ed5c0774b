module

public import ResolvableDesigns.CellMass
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace Designs.Resolvable.Fractional
open Finset Designs.Resolvable.Patch
open scoped Classical
noncomputable section

variable {n k r t v h : ℕ} {D A : Family n k} {B : Board n r}
  {x y : Fin n} {i : Fin r} {T : Face n k}
  {δ m c : ℝ}

/-- A matrix supported on the available cells with sum zero at each point. -/
def zeroRows (B : Board n r) : Submodule ℝ (Matrix n r) where
  carrier := {z | (∀ i x, x ∉ B i → z i x = 0) ∧ (∀ x, ∑ i, z i x = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨z₁,z₂⟩ ⟨w₁,w₂⟩
    exact ⟨fun i x hx => by simp [z₁ i x hx,w₁ i x hx],fun x => by
      simp [sum_add_distrib,z₂ x,w₂ x]⟩
  smul_mem' := by
    rintro a z ⟨z₁,z₂⟩
    exact ⟨fun i x hx => by simp [z₁ i x hx],fun x => by simp [← mul_sum,z₂ x]⟩

def score (z : Matrix n r) (T : Face n k) (i : Fin r) := ∑ x ∈ T.val, z i x

def avg (B : Board n r) (z : Matrix n r) (T : Face n k) :=
  (∑ i ∈ palette B T, score z T i) / (palette B T).card

def change (B : Board n r) (z : Matrix n r) : Weights n k r :=
  fun T i => score z T i - avg B z T

theorem Dense.change_sum (a : Dense D A B h δ) (z : Matrix n r) (t : T ∈ A) :
    ∑ i ∈ palette B T, change B z T i = 0 := by
  simp only [change,sum_sub_distrib,sum_const,nsmul_eq_mul,avg]
  rw [mul_div_cancel₀ _ (a.palette_pos t).ne',sub_self]

theorem Dense.invariant (a : Dense D A B h δ) (z : Matrix n r) :
    mass A B (change B z) ∈ zeroRows B :=
  ⟨fun _ _ hi => mass_off A _ hi,fun x =>
    (total_mass _ (fun _ m => a.change_sum z m) x).trans (mul_zero _)⟩

def adjust (a : Dense D A B h δ) : zeroRows B →ₗ[ℝ] zeroRows B where
  toFun z := ⟨mass A B (change B z.val), a.invariant z.val⟩
  map_add' z w := by
    apply Subtype.ext
    funext i x
    change mass A B (change B (z.val + w.val)) i x =
      mass A B (change B z.val) i x + mass A B (change B w.val) i x
    simp only [mass,change,score,avg,Pi.add_apply,sum_add_distrib,add_div,sum_sub_distrib]
    ring
  map_smul' c z := by
    apply Subtype.ext
    funext i x
    change mass A B (change B (c • z.val)) i x = c * mass A B (change B z.val) i x
    simp only [mass,change,score,avg,Pi.smul_apply,smul_eq_mul,← mul_sum,
      mul_div_assoc,← mul_sub]

end
end Designs.Resolvable.Fractional
