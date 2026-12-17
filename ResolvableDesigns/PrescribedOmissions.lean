module

public import ResolvableDesigns.MaskParameters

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

def spreadFactor (k q : ℕ) := 2*(q*factor k)

/-- Paper II, §4, prescribed omissions. The words may be arbitrarily
indexed, even with repetitions. The bound on the forbidden family is
on its total size. The bound on leftovers is also on their total size. -/
theorem masks (hk : 2 ≤ k) :
    ∃ q ≥ 3, ∀ ω : ℝ, 0 < ω →
    ∃ β : ℝ, 0 < β ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ β →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (V F : Finset (Fin n)), V.card = M →
      Range V F β ρ → ∀ (X : Type) (W : Finset X) (Y : X → Board n q),
      W.Nonempty → (∀ w ∈ W, Prescribes F (Y w)) →
      ∀ B : Family n k, (B.card:ℝ) ≤ η*(M:ℝ)^k →
      ∃ d : Draw (Family n k), d.Spread (spreadFactor k q / (M:ℝ)^(k-1)) ∧
        ∀ i, Supports W Y V F B ω ε (d.value i) := by
  obtain ⟨q,hq,C,h⟩ := choose_parameters (le_trans (by decide) hk)
  refine ⟨q,hq,?_⟩
  intro ω hw
  obtain ⟨β,hβ,l⟩ := tune hk h hw
  refine ⟨β,hβ,?_⟩
  intro ρ a b
  obtain ⟨ε₀,pe,u⟩ := l ρ a b
  refine ⟨ε₀,pe,?_⟩
  intro ε e f
  obtain ⟨η₀,pη,v⟩ := u ε e f
  refine ⟨η₀,pη,?_⟩
  intro η x y
  obtain ⟨t,g⟩ := v η x y
  filter_upwards [g] with M z n V F eq r X W Y ne rows B bd
  subst M
  rw [spreadFactor,mul_div_assoc,mul_div_assoc]
  exact retained_masks z r ne rows bd

end
end Designs.Resolvable.Omissions
