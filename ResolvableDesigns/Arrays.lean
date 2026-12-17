module

public import ResolvableDesigns.NearColouring

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section



/-- Choose all the arrays before the completion. The last condition of
each prepared array asks for an almost complete matching for every
design containing the prescribed blocks. -/
def Arrays : Prop :=
  ∀ k t v : ℕ, k > t → 2 ≤ t → 1 ≤ v →
    ∀ ν ε δ₀ : ℝ, 0 < ν → 0 < ε → 0 < δ₀ →
    ∃ δ C η : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < C ∧ 0 < η ∧ ∃ n₀ : ℕ,
      ∀ n ≥ n₀, k ∣ n → Admissible n k t v →
      ∀ F : Family n k, (delta 1 F : ℝ) ≤ η * (n : ℝ)^(k-1) →
      ∀ R : Family n k, Base t ν δ F R →
        ∃ p : Draw (Family n k), p.Spread (ε / (n : ℝ)^d k t) ∧
          ∀ i, PreparedArray t v ν C F R (p.value i)

theorem proposition_of_arrays (arrays : Arrays) : PropositionTwo := by
  apply proposition_of_boards
  intro k t v hk ht hv ν ε δ₀ hn he hd
  obtain ⟨δ,C,η,a,b,c,d,n₀,ok⟩ := arrays k t v hk ht hv ν ε δ₀ hn he hd
  refine ⟨δ,C,η,a,b,c,d,n₀,?_⟩
  intro n h dvd adm F host R res
  obtain ⟨p,cost,stage⟩ := ok n h dvd adm F host R res
  exact ⟨p,cost,fun i => (stage i).stage hk ht dvd⟩

end
end Designs.Resolvable.Patch
