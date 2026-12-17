module

public import ResolvableDesigns.PairEncoding

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

/-- Sum of the squared numbers of colourings with fixed omissions. -/
def squares (k : ℕ) (U : Fin n → Finset (Fin q)) :=
  ∑ D ∈ families k U, (ways D U).card^2

def choices (k : ℕ) (f : Maps U) :=
  ∏ i, ∏ j, (partitions k (pair f i j)).card

theorem twins_card (k : ℕ) (U : Fin n → Finset (Fin q)) :
    Fintype.card (Twins k U) = squares k U := by
  simp only [Twins,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,squares,pow_two]
  exact sum_attach (families k U) (fun D => (ways D U).card * (ways D U).card)

theorem data_card (k : ℕ) (U : Fin n → Finset (Fin q)) :
    Fintype.card (Data k U) = ∑ f : Maps U, choices k f := by
  simp only [Data,Fintype.card_sigma,Fintype.card_pi,Fintype.card_coe,choices]

theorem count_pairs (k : ℕ) (U : Fin n → Finset (Fin q)) :
    squares k U ≤ ∑ f : Maps U, choices k f := by
  rw [← twins_card,← data_card]
  exact Fintype.card_le_of_injective _ encode_injective

theorem Sparse.choices_bound (g : Sparse k U V C) (f : Maps U) :
    (choices k f:ℝ) ≤ exp ((∑ i, ∑ j, Omissions.cost k V.card (pair f i j).card) +
      (q:ℝ)^2*(1 + log (q*V.card:ℕ))) := by
  have h (i j : Fin q) := partition_bound g.order g.pos
    ((card_le_card (g.inside.pair_sub f i j)).trans (Nat.le_mul_of_pos_left _ g.qpos))
    (Nat.mul_pos g.qpos g.pos)
  unfold choices
  simp only [Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    (fun i _ => prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h i j))).trans_eq ?_
  simp only [← exp_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  ring

end
end Designs.Resolvable.Omissions
