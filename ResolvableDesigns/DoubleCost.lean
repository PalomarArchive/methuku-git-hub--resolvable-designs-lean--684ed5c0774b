module

public import ResolvableDesigns.CountingPairs

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

def price (k M : ℕ) (U : Fin n → Finset (Fin q)) :=
  (total U:ℝ)/k * scale k M

theorem partition_sum (k M : ℕ) (f : Maps U) :
    (∑ i, ∑ j, cost k M (pair f i j).card) =
    price k M U + coeff k*(∑ i, ∑ j, term M (pair f i j).card) := by
  simp only [cost,sum_add_distrib,← sum_mul,div_eq_mul_inv,← mul_sum,price,← Nat.cast_sum,
    pair_total]

def mainTerm (k : ℕ) (V : Finset (Fin n)) (U : Fin n → Finset (Fin q)) (C : ℝ) :=
  2*price k V.card U - 2*coeff k*missing U V +
    error q C*((missing U V:ℝ)^2/V.card) +
    (1+(q:ℝ)^2)*(1 + log (q*V.card:ℕ))

theorem Sparse.each_bound (g : Sparse k U V C) (f : Maps U) :
    ((families k U).card:ℝ) * multiplicity U * choices k f ≤
    exp (mainTerm k V U C) * exp ((full U).card * kl (law U f)) := by
  have h := mul_le_mul g.family_bound (g.choices_bound f)
    (Nat.cast_nonneg _) (exp_pos _).le
  refine h.trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,partition_sum,Omissions.cost,mainTerm,price]
  linarith only [g.cost f]

theorem mult_pos (U : Fin n → Finset (Fin q)) : 0 < (multiplicity U:ℝ) :=
  Nat.cast_pos.mpr (prod_pos (fun _ _ => Nat.factorial_pos _))

theorem Sparse.double_bound (g : Sparse k U V C) :
    ((families k U).card:ℝ) * squares k U ≤
    exp (mainTerm k V U C) * (((full U).card:ℝ)+1)^q.factorial := by
  have a := sum_le_sum (s := univ) fun f _ => g.each_bound f
  rw [← mul_sum,← mul_sum] at a
  have y := a.trans (mul_le_mul_of_nonneg_left (map_count g.nonempty) (exp_pos _).le)
  have z : (squares k U:ℝ) ≤ ∑ f : Maps U, (choices k f:ℝ) := by
    exact_mod_cast count_pairs k U
  have h := (mul_le_mul_of_nonneg_left z
    (mul_nonneg (Nat.cast_nonneg (families k U).card) (mult_pos U).le)).trans y
  apply le_of_mul_le_mul_right _ (mult_pos U)
  rw [mul_right_comm ((families k U).card:ℝ),mul_assoc (exp _)]
  exact h

end
end Designs.Resolvable.Omissions
