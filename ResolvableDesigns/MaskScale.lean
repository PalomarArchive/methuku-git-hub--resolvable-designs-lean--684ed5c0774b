module

public import ResolvableDesigns.PairDistance

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

def loss (k : ℕ) := 1/(2*(k:ℝ))
def coeff (k : ℕ) := ((k:ℝ)-1)/k

theorem coeff_eq (hk : 1 ≤ k) : coeff k = 1-2*loss k := by
  have p : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold coeff loss
  field_simp

theorem coeff_nonneg (hk : 1 ≤ k) : 0 ≤ coeff k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (Nat.cast_nonneg _)

theorem loss_le (hk : 1 ≤ k) : loss k ≤ 1/2 := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<2)
  linarith

structure Sparse (k : ℕ) (U : Fin n → Finset (Fin q)) (V : Finset (Fin n)) (C : ℝ) : Prop where
  order : 1 ≤ k
  setup : Parameters q (loss k) C
  pos : 0 < V.card
  inside : Inside U V
  small : (missing U V:ℝ) ≤ loss k/2*V.card

theorem choose_parameters (hk : 1 ≤ k) : ∃ q ≥ 3, ∃ C, Parameters q (loss k) C := by
  have p : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have l : 0 < loss k := by unfold loss;positivity
  obtain ⟨q,h,g⟩ := ((Filter.eventually_ge_atTop 3).and (eventually_large l)).exists
  exact ⟨q,h,parameters g⟩

namespace Sparse

theorem qpos (g : Sparse k U V C) : 1 ≤ q := le_trans (by decide) g.setup.large.two

theorem nonempty (g : Sparse k U V C) : (full U).Nonempty := by
  have z : (0:ℝ) < V.card := Nat.cast_pos.mpr g.pos
  have e : 0 < 1-loss k/2 := by linarith [loss_le g.order]
  exact card_pos.mp (Nat.cast_pos.mp
    ((mul_pos e z).trans_le (g.inside.enough g.qpos g.small)))

theorem cost (g : Sparse k U V C) (f : Maps U) :
    coeff k * (term V.card (total U) + ∑ i, ∑ j, term V.card (pair f i j).card) ≤
      -2*coeff k*missing U V + (full U).card * kl (law U f) +
        error q C*((missing U V:ℝ)^2/V.card) := by
  apply g.setup.pair_bound (Nat.cast_pos.mpr g.pos)
    (A := fun i j => ((pair f i j).card:ℝ)) (fun _ _ => Nat.cast_nonneg _)
    _ _ (law_nonneg f) (law_mass g.nonempty f) (g.inside.close f g.qpos g.nonempty)
    (Nat.cast_nonneg _) (g.inside.enough g.qpos g.small) (coeff_nonneg g.order)
    (coeff_eq g.order)
  · exact_mod_cast pair_total f
  · exact_mod_cast g.inside.add_missing

end Sparse

end
end Designs.Resolvable.Omissions
