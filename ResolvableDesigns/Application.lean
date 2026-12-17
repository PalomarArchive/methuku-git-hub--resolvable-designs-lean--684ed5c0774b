module

public import ResolvableDesigns.Rounding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Designs.Resolvable
noncomputable section
variable {n k t h : ℕ}

/-- Paper II (1.4). The quotients are integers on the admissible orders. -/
def classes (n k t v : ℕ) := (v * (n-1).choose (t-1)) / (k-1).choose (t-1)
def blocks (n k t v : ℕ) := v * N n t / b k t

/-- The bound counts partitions, so relabelling the classes adds no resolutions. -/
def Many (t v : ℕ) (γ : ℝ) (D : Family n k) : Prop :=
  ResolvableDesign t v D ∧
  (classes n k t v : ℝ) ^ ((1 - γ) * blocks n k t v : ℝ) ≤ (resolutionCount D : ℝ)

/-- At strength ≥ 2, supply the forcing laws at the value of J returned by
Paper I, and then choose K. This is the schedule step of Section 2.2. -/
def ScheduledResolutions : Prop :=
  ∀ k t h : ℕ, k > t → t ≥ 2 → h ≥ 1 →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ J : ℕ, J ≥ 2 ∧ ∀ K u : ℕ, K ≥ 1 → u ≥ 1 →
      ∃ n₀ : ℕ, n₀ ≥ k ∧ ∀ n ≥ n₀, k ∣ n →
        ∀ a : Schedule h, Valid n k t a →
        ∀ F : Family n k, J * K * delta t F ≤ B n k t →
        (∀ i, ForcingLaws t (step a i) J K (Many (n := n) (k := k) t (step a i) γ)) →
        ∃ Φ : Rules n k a, Except u F (Success t a (fun i => Many t (step a i) γ) Φ)

theorem scheduled_of_prescribing (lemmaI2 : Prescribing) : ScheduledResolutions := by
  intro k t h hkt ht hh γ _ _
  obtain ⟨J, hj, l⟩ := apply_forcing lemmaI2 k t h hkt (by omega) hh
  refine ⟨J, hj, ?_⟩
  intro K u hk hu
  obtain ⟨n₀, hn₀, ok⟩ := l K u hk hu
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn _ a va F hf laws
  exact ok n hn a va F hf _ (fun i => packing_hyp_of_laws ht (laws i))

end
end Designs.Resolvable
