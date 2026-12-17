module

public import ResolvableDesigns.ReserveSize

@[expose] public section
namespace Designs.Resolvable.ArrayPlan
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Filter
variable {n k t g r : ℕ} {p σ γ δ : ℝ} {H : Fin g → Option Bool} {u : Fin g} {s : Bool}
  {U : Finset (Fin g)} {R : Family n k} {X : Fin n → Fin g} {I : Fin r → Fin g}
  {x : Fin n} {i j : Fin r} {T : Face n k}
variable {F : Family n k} {ν : ℝ} {v : ℕ}

theorem Regular.suitable (h : Regular t δ R) (hσ : 0 < σ) (hγ : 0 < γ)
    (small : γ ≤ 1) (s : 4*γ*rowFactor k ≤ σ) (u : 4*γ ≤ σ*δ) :
    Suitable t R γ σ := by
  have a : 1 ≤ rowFactor k := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have d := h.pos
  have npos := h.order
  refine ⟨npos,h.strength,h.block,h.pack,hγ,small,by nlinarith only [a,s,hγ],h.active,?_,?_⟩
  · have t₁ := mul_le_mul_of_nonneg_left h.point (by positivity : 0 ≤ 2*γ*n)
    have t₂ := mul_le_mul_of_nonneg_left h.lower hσ.le
    have t₃ := mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ δ*(n:ℝ)^(t-1)*n)
    linarith only [t₁,t₂,t₃]
  · intro x
    rw [mul_assoc (2*γ),← pow_succ',show t-2+1=t-1 by have := h.strength;omega]
    linarith only [mul_le_mul_of_nonneg_left (h.root x) hσ.le,
      mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)^(t-1))]

theorem groups [NeZero g] (k t : ℕ) (hσ : 0 < σ) (hd : 0 < δ)
    (scale : 4*(k:ℝ)^2 ≤ σ*g) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Family n k, Regular t δ R →
      ∃ X : Fin n → Fin g, Balanced X R σ ∧ Even X (1/(2*(g:ℝ))) := by
  have gp : (0:ℝ) < g := Nat.cast_pos.mpr (NeZero.pos g)
  let γ := min (min 1 (1/(2*(g:ℝ))/2)) (min (σ/(4*rowFactor k)) (σ*δ/4))
  have z : 0 < rowFactor k := by unfold rowFactor;positivity
  have v : 0 < γ := by unfold γ;positivity
  have m : γ ≤ min (σ/(4*rowFactor k)) (σ*δ/4) := min_le_right _ _
  have b := (le_div_iff₀ (by positivity : 0 < 4*rowFactor k)).mp (m.trans (min_le_left _ _))
  have u := m.trans (min_le_right _ _)
  filter_upwards [large_cut (16*2^g) 1 (sq_pos_of_pos v)] with n e R h
  have a : γ ≤ min 1 (1/(2*(g:ℝ))/2) := min_le_left _ _
  have small : γ ≤ 1 := a.trans (min_le_left _ _)
  have le : 2*γ ≤ 1/(2*(g:ℝ)) := by linarith only [a.trans (min_le_right _ _)]
  suffices 4*((n:ℝ)+3)*2^g ≤ exp (γ^2*n) by
    obtain ⟨X,q,z⟩ := balanced (h.suitable hσ v small (by linarith) (by linarith)) hσ
      h.nonempty scale this
    exact ⟨X,q,fun U => (z U).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩
  rw [pow_one] at e
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.order
  linarith only [e,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (2:ℝ)^g)]

theorem colour_groups (g : ℕ) [NeZero g] (hσ : 0 < σ) (ht : 2 ≤ t) (hk : t ≤ k)
    (hv : 1 ≤ v) :
    ∀ᶠ n : ℕ in atTop, ∃ I : Fin (classes n k t v) → Fin g, Even I σ := by
  obtain ⟨c,h⟩ := eventually_atTop.1 (even_groups g hσ)
  filter_upwards [eventually_ge_atTop (c * (k-1).choose (t-1) + t)] with n e
  exact h _ (classes_large c ht hk hv e)

end
end Designs.Resolvable.ArrayPlan
