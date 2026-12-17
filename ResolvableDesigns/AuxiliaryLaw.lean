module

public import ResolvableDesigns.AuxiliarySet

@[expose] public section
namespace Designs.Resolvable.Sampling
open Finset
open scoped Classical
noncomputable section

open Real Greedy Omissions Exchange
variable {n k m : ℕ} {p b u a γ η : ℝ} {A V : Finset (Fin n)}
    {B : Family n k} {x y : Fin n} {X : Fin n → Bool}
    {hp : 0 < p} {lt : p < 1}
open Filter

def AuxiliaryLaw (k n m : ℕ) (a η : ℝ) : Prop :=
  ∀ A : Finset (Fin n), n ≤ 2*A.card →
    ∀ B : Family n k, (delta 1 B:ℝ) ≤ auxiliaryTolerance k η * (n:ℝ)^(k-1) →
    ∃ d : Draw (Finset (Fin n)), d.Spread (8*a) ∧
      ∀ i, d.value i ⊆ A ∧ (d.value i).card = m ∧ Host B (d.value i) η

theorem auxiliary_law (hk : 2 ≤ k) (he : 0 < η) (ha : 0 < a) (sa : 8*a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a/2*n ≤ m → (m:ℝ) ≤ a*n → AuxiliaryLaw k n m a η := by
  let γ := min (a/2) (η*(a/2)^(k-1)/4)
  have pos : 0 < γ := by unfold γ;positivity
  have u : γ ≤ a/2 := min_le_left _ _
  have v : γ ≤ η*(a/2)^(k-1)/4 := min_le_right _ _
  filter_upwards [eventually_ge_atTop 1,large_cut 8 1 (sq_pos_of_pos pos)]
    with n p c m hm lo A z B h
  have b : (1:ℝ) ≤ n := by exact_mod_cast p
  rw [pow_one] at c
  have t : (n:ℝ) ≤ 2*A.card := by exact_mod_cast z
  have q : m + 2*γ*n ≤ A.card*(4*a) := by
    linarith only [lo,mul_le_mul_of_nonneg_left t ha.le,
      mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) n)]
  rw [show 8*a = 2*(4*a) by ring]
  exact auxiliary A B (by positivity) (by linarith) p pos (by linarith) (by linarith) q
    (host_scale hk ha he hm v h)

theorem auxiliary_floor (hk : 2 ≤ k) (he : 0 < η) (ha : 0 < a) (sa : 8*a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, a/2*n ≤ (⌊a*n⌋₊:ℝ) ∧ AuxiliaryLaw k n ⌊a*n⌋₊ a η := by
  filter_upwards [auxiliary_law hk he ha sa,eventually_constant 2 ha] with n h l
  have lo : a/2*n ≤ (⌊a*n⌋₊:ℝ) := by linarith only [l,Nat.lt_floor_add_one (a*n)]
  exact ⟨lo,h _ lo (Nat.floor_le (by positivity))⟩

end
end Designs.Resolvable.Sampling
