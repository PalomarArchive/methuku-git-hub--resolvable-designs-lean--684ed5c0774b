module

public import ResolvableDesigns.Empirical
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
  {Z : X → Type} [∀ x, Fintype (Z x)] {s : Finset X}
  {r : ∀ x, Z x → Y} {u : Y → ℝ}

def pointWeight (s : Finset X) (r : ∀ x, Z x → Y) (u : Y → ℝ) (x : X) (w : Z x) :=
  if x ∈ s then (Fintype.card Y:ℝ)*u (r x w) else 1

def weight (s : Finset X) (r : ∀ x, Z x → Y) (u : Y → ℝ) (f : ∀ x, Z x) :=
  ∏ x, pointWeight s r u x (f x)

omit [Nonempty Y] [∀ x, Fintype (Z x)] in
theorem weight_nonneg (hu : ∀ y, 0 ≤ u y) (f : ∀ x, Z x) : 0 ≤ weight s r u f := by
  apply prod_nonneg
  intro x _
  unfold pointWeight
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (hu _)
  · exact zero_le_one

omit [Nonempty Y] in
theorem weight_sum [DecidableEq X] (bij : ∀ x ∈ s, Function.Bijective (r x)) (mass : ∑ y, u y = 1) :
    ∑ f, weight s r u f = (Fintype.card (∀ x, Z x) : ℝ) := by
  have g (x : X) : (∑ w, pointWeight s r u x w) = (Fintype.card (Z x):ℝ) := by
    by_cases h : x ∈ s
    · let e := Equiv.ofBijective (r x) (bij x h)
      have t := Fintype.sum_equiv e (fun w => u (r x w)) u (fun w => rfl)
      simp only [pointWeight,h,ite_true,← mul_sum,t,mass,mul_one,Fintype.card_congr e]
    · simp [pointWeight,h]
  unfold weight
  rw [← Fintype.prod_sum (pointWeight s r u),prod_congr rfl (fun x _ => g x),
    Fintype.card_pi,Nat.cast_prod]

omit [∀ x, Fintype (Z x)] in
theorem weight_eq (hs : s.Nonempty) (r : ∀ x, Z x → Y) (f : ∀ x, Z x) :
    let u := freq s (fun x => r x (f x))
    exp (s.card * kl u) = weight s r u f := by
  dsimp only
  rw [empirical_product hs,weight]
  simp only [pointWeight,← prod_filter,filter_mem_eq_inter,univ_inter]

end
end Designs.Resolvable.Entropy
