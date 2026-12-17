module

public import ResolvableDesigns.IntegralFlow
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Designs.Resolvable.Routing.Graph
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E]
variable {G : Graph V E} {s : Finset V} {x y v : V} {i : E} {f g l u : E → ℤ} {b : V → ℤ}
variable [Fintype V]
variable {a c : ℤ} {m : ℕ}

omit [Fintype V] in
theorem cut_scale (G : Graph V E) (l u : E → ℤ) (s : Finset V) (a : ℤ) :
    G.cut (fun i => a*l i) (fun i => a*u i) s = a*G.cut l u s := by
  rw [cut,cut,mul_sum]
  exact sum_congr rfl fun _ _ => by split_ifs <;> simp

/-- Rounding from a common positive denominator. The bounds can be
chosen separately on each edge, including equality on a zero edge. -/
theorem round_flow (pos : 0 < a) (v : ∀ i, a*l i ≤ f i ∧ f i ≤ a*u i)
    (e : ∀ x, G.div f x = a*b x) :
    ∃ g, Inside l u g ∧ G.div g = b := by
  have sub : Inside (fun i => a*l i) (fun i => a*u i) f := v
  apply integral
  · intro s
    apply le_of_mul_le_mul_left _ pos
    rw [← cut_scale,mul_sum]
    exact (sum_congr rfl (fun x _ => (e x).symm)).le.trans (G.covers sub s)
  · apply mul_left_cancel₀ pos.ne'
    rw [mul_zero,mul_sum]
    exact (sum_congr rfl (fun x _ => (e x).symm)).trans (G.total f)
  · exact fun i => le_of_mul_le_mul_left ((v i).1.trans (v i).2) pos

omit [Fintype V] in
theorem parts {z : ℤ} (p : 0 < a)
    (le : -(a*c) ≤ z ∧ z ≤ a*c) :
    a*max (-c) (z-(a-1)*c) ≤ z ∧ z ≤ a*min c (z+(a-1)*c) := by
  have b : 0 ≤ a-1 := by omega
  have h₁ := mul_nonneg b (sub_nonneg.mpr le.2)
  have h₂ := mul_nonneg b (show 0 ≤ z+a*c by omega)
  constructor
  · rcases le_total (-c) (z-(a-1)*c) with h|h
    · rw [max_eq_right h];linarith only [h₁]
    · rw [max_eq_left h];linarith only [le.1]
  · rcases le_total c (z+(a-1)*c) with h|h
    · rw [min_eq_left h];exact le.2
    · rw [min_eq_right h];linarith only [h₂]

theorem piece {C : E → ℤ} (p : 0 < a) (size : ∀ i, -(a*C i) ≤ f i ∧ f i ≤ a*C i)
    (e : ∀ x, G.div f x = a*b x) :
    ∃ g, (∀ i, -C i ≤ g i ∧ g i ≤ C i) ∧ G.div g = b ∧
      ∀ i, -((a-1)*C i) ≤ f i-g i ∧ f i-g i ≤ (a-1)*C i := by
  obtain ⟨g,h,d⟩ := round_flow (l := fun i => max (-C i) (f i-(a-1)*C i))
    (u := fun i => min (C i) (f i+(a-1)*C i)) p (fun i => parts p (size i)) e
  refine ⟨g,?_,d,?_⟩
  · intro i
    exact ⟨(le_max_left _ _).trans (h i).1,(h i).2.trans (min_le_left _ _)⟩
  · intro i
    have l := (le_max_right _ _).trans (h i).1
    have u := (h i).2.trans (min_le_right _ _)
    omega

end
end Designs.Resolvable.Routing.Graph
