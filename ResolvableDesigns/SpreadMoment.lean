module

public import ResolvableDesigns.SpreadSteps
public import ResolvableDesigns.DropMean
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {X : Type} [DecidableEq X] {d : Draw (Finset X)} {p t : ℝ} {B : Finset X}

theorem subset_sum (B : Finset X) (p : ℝ) :
    ∑ S ∈ B.powerset, p^S.card = (1+p)^B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B h ih =>
    have e (R : Finset X) (u : R ∈ B.powerset) :
        p^(insert x R).card = p^R.card*p := by
      have s : x ∉ R := fun y => h (mem_powerset.mp u y)
      rw [card_insert_of_notMem s,pow_succ]
    rw [sum_powerset_insert h,card_insert_of_notMem h,sum_congr rfl e,← sum_mul,ih,pow_succ]
    ring

theorem subsets_inside (B G : Finset X) :
    (B.powerset.filter fun S => S ⊆ G) = (B ∩ G).powerset := by
  ext S
  simp [subset_inter_iff]

theorem spread_moment (h : d.Spread p) (hp : 0 ≤ p) (B : Finset X) :
    Omissions.mean d (fun G => (2:ℝ)^(B ∩ G).card) ≤ exp (p * B.card) := by
  have z := sum_le_sum (s := B.powerset) fun S _ => h S
  rw [subset_sum] at z
  simp only [Draw.prob,sum_filter] at z
  rw [sum_comm] at z
  have u (i : d.Ω) :
      (∑ S ∈ B.powerset, if S ⊆ d.value i then d.w i else 0) =
      d.w i * 2^(B ∩ d.value i).card := by
    rw [← sum_filter,subsets_inside,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat,mul_comm]
  rw [sum_congr rfl (fun i _ => u i)] at z
  refine z.trans ?_
  rw [mul_comm p,exp_nat_mul,add_comm]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

end
end Designs.Resolvable.Exchange
