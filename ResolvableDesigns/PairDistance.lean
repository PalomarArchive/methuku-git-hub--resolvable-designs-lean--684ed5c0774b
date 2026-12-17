module

public import ResolvableDesigns.PairCells
public import ResolvableDesigns.FullRows

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

theorem Inside.pair_sub (g : Inside U V) (f : Maps U) (i j : Fin q) :
    pair f i j ⊆ V := fun x hx => g x ⟨i,((pair_mem _ _ _ _).mp hx).1⟩

theorem Inside.outside_full (g : Inside U V) (f : Maps U) (i j : Fin q) :
    (pair f i j).card ≤ (pair f i j ∩ full U).card + missing U V := by
  rw [← card_inter_add_card_sdiff (pair f i j) (full U)]
  exact Nat.add_le_add_left ((card_le_card
    (sdiff_subset_sdiff (g.pair_sub f i j) (Subset.refl _))).trans g.not_full) _

theorem Inside.close (g : Inside U V) (f : Maps U) (hq : 1 ≤ q)
    (ne : (full U).Nonempty) (i j : Fin q) :
    |(pair f i j).card/(V.card:ℝ) - Entropy.row (law U f) i j| ≤
      missing U V / (V.card:ℝ) := by
  let p := Entropy.row (law U f) i j
  have a : 0 ≤ p := row_nonneg (law_nonneg f) i j
  have b : p ≤ 1 := row_upper (row_nonneg (law_nonneg f)) (row_mass (law_mass ne f)) i j
  have v : (0:ℝ) < V.card := Nat.cast_pos.mpr (card_pos.mpr (ne.mono (g.full_sub hq)))
  have l : ((full U).card:ℝ) ≤ V.card := by exact_mod_cast card_le_card (g.full_sub hq)
  have u : (V.card:ℝ) ≤ (full U).card + (missing U V:ℝ) := by exact_mod_cast g.lower_full hq
  have q₁ : (full U).card * p ≤ ((pair f i j).card:ℝ) := by
    unfold p
    rw [row_frequency f ne]
    exact_mod_cast card_le_card inter_subset_left
  have q₂ : ((pair f i j).card:ℝ) ≤ (full U).card * p + missing U V := by
    unfold p
    rw [row_frequency f ne]
    exact_mod_cast g.outside_full f i j
  change |(pair f i j).card/(V.card:ℝ) - p| ≤ _
  rw [div_sub' v.ne',abs_div,abs_of_pos v,div_le_div_iff_of_pos_right v,abs_le]
  constructor
  · linarith only [q₁,mul_le_mul_of_nonneg_right u a,
      mul_le_of_le_one_right (Nat.cast_nonneg (missing U V) : (0:ℝ) ≤ _) b]
  · linarith only [q₂,mul_le_mul_of_nonneg_right l a]

end
end Designs.Resolvable.Omissions
