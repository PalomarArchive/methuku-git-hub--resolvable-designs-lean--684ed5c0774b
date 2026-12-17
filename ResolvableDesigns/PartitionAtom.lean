module

public import ResolvableDesigns.PartitionExtension

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {n k m r M : ℕ} {S R : Finset (Fin n)} {D E : Family n k}
  {T A : Face n k}

theorem cost_upper (hk : 1 ≤ k) (hp : 0 < M) (u : R.card ≤ M) (h : R.card = r*k) :
    cost k M R.card ≤ r*scale k M := by
  have p : (0:ℝ) < M := Nat.cast_pos.mpr hp
  have t : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have e : (R.card:ℝ)/k = r := by rw [h,Nat.cast_mul,mul_div_cancel_right₀ _ t.ne']
  have l := log_nonpos (div_nonneg (Nat.cast_nonneg R.card) p.le)
    ((div_le_one p).mpr (Nat.cast_le.mpr u))
  rw [cost,e,term]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg hk)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg R.card) l))

def charge (k M : ℕ) (s l : ℕ) :=
  -(l:ℝ)*scale k M + coeff k*((M:ℝ)-s) + 2*(1+log M)

/-- A bound on the probability of retaining a specified set of blocks
after arbitrary deletions from a uniform partition. -/
theorem uniform_atom (hk : 1 ≤ k) (hp : 0 < M) (u : S.card ≤ M)
    (h : S.card = m*k) (E : Family n k) :
    ((extensions S E).card:ℝ) ≤ (perfect k S).card * exp (charge k M S.card E.card) := by
  rcases (extensions S E).eq_empty_or_nonempty with e|v
  · rw [e,card_empty,Nat.cast_zero];positivity
  obtain ⟨r,g,e⟩ := rest_size hk h v
  have z := (card_le_card (sdiff_subset (s := S) (t := points E))).trans u
  refine (Nat.cast_le.mpr (extension_bound S E)).trans ?_
  rw [perfect_count,perfect_count]
  refine (partition_bound hk hp z hp).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (partition_price hk hp u h) (exp_pos _).le))
  rw [← exp_add,exp_le_exp,charge]
  have a : (m:ℝ) = r+E.card := by exact_mod_cast e.symm
  rw [a]
  linarith only [cost_upper hk hp z g]

end
end Designs.Resolvable.Omissions
