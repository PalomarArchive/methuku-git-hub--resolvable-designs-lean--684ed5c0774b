module

public import ResolvableDesigns.PointForbidden

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} {n k q : ℕ} {V F : Finset (Fin n)}
  {U : Fin n → Finset (Fin q)} {c : Colouring n k q} {D : Family n k}
  {Z A : Board n q} {W : Finset X} {Y : X → Board n q} {ω C : ℝ}
  {a t : ℝ} {w : X}
open Greedy
variable {B : Family n k} {η ε : ℝ}
  {β ρ : ℝ} {M : ℕ}
open Filter

/-- The prescribed-omissions lemma with the point-degree hypothesis
on the forbidden family. For an arbitrary nonempty set of words use
the words themselves as indices, and their colour fibres as Y. -/
theorem prescribed_omissions (hk : 2 ≤ k) :
    ∃ q ≥ 3, ∀ ω : ℝ, 0 < ω →
    ∃ β : ℝ, 0 < β ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ β →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (V F : Finset (Fin n)), V.card = M → F ⊆ V →
      ρ*M ≤ (F.card:ℝ) → (F.card:ℝ) ≤ β*M →
      ∀ (X : Type) (W : Finset X) (Y : X → Board n q),
      W.Nonempty → (∀ w ∈ W, Prescribes F (Y w)) →
      ∀ B : Family n k, (delta 1 B : ℝ) ≤ η*(M:ℝ)^(k-1) →
      ∃ d : Draw (Family n k), d.Spread (spreadFactor k q / (M:ℝ)^(k-1)) ∧
        ∀ i, Supports W Y V F B ω ε (d.value i) := by
  obtain ⟨q,hq,h⟩ := masks hk
  refine ⟨q,hq,?_⟩
  intro ω hw
  obtain ⟨β,hβ,l⟩ := h ω hw
  refine ⟨β,hβ,?_⟩
  intro ρ a b
  obtain ⟨ε₀,pe,u⟩ := l ρ a b
  refine ⟨ε₀,pe,?_⟩
  intro ε e f
  obtain ⟨η₀,pη,v⟩ := u ε e f
  refine ⟨η₀,pη,?_⟩
  intro η x y
  filter_upwards [v η x y] with M z n V F eq sub lo hi X W Y ne rows B bd
  subst M
  obtain ⟨d,g,r⟩ := z n V F rfl ⟨sub,lo,hi⟩ X W Y ne rows (B ∩ within k V)
    (restricted_forbidden (le_trans (by decide) hk) bd)
  exact ⟨d,g,fun i => (r i).full_avoid⟩

end
end Designs.Resolvable.Omissions
