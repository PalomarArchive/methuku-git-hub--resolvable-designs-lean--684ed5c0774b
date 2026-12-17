module

public import ResolvableDesigns.PartitionExact

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

theorem partition_lower (hk : 1 ≤ k) (hp : 0 < M) (le : S.card ≤ M)
    (h : S.card = m*k) :
    exp (cost k M S.card - (1 + log M)) ≤ ((partitions k S).card:ℝ) := by
  have p : 0 < ((partitions k S).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (partitions_nonempty h))
  have e : ((partitions k S).card:ℝ)*m.factorial*(k.factorial:ℝ)^m = S.card.factorial :=
    by exact_mod_cast partition_card hk h
  have t := congrArg log e
  rw [log_mul (by positivity) (by positivity),log_mul p.ne' (by positivity),log_pow] at t
  have v := (Nat.le_mul_of_pos_right m hk).trans (h ▸ le : m*k ≤ M)
  rw [← le_log_iff_exp_le p]
  linarith only [t,factorial_lower S.card,factorial_upper_of_le v hp,cost_eq hk hp h]

theorem partition_price (hk : 1 ≤ k) (hp : 0 < M) (le : S.card ≤ M)
    (h : S.card = m*k) :
    exp ((m:ℝ)*scale k M - coeff k*(M-(S.card:ℝ)) - (1+log M)) ≤
    ((partitions k S).card:ℝ) := by
  have p : (0:ℝ) < M := Nat.cast_pos.mpr hp
  have l := defect_log p (Nat.cast_nonneg S.card)
  have t : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have e : (S.card:ℝ)/k = m := by rw [h,Nat.cast_mul,mul_div_cancel_right₀ _ t.ne']
  refine le_trans (exp_le_exp.mpr ?_) (partition_lower hk hp le h)
  rw [cost,term,e]
  linarith only [mul_le_mul_of_nonneg_left l (coeff_nonneg hk)]

end
end Designs.Resolvable.Omissions
