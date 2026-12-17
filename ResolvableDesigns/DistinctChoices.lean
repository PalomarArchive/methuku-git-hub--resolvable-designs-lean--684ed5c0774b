module

public import ResolvableDesigns.GroundTail
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Greedy
variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
  {d : Draw (Finset X)} {p : ℝ}

theorem distinct_bound (h : d.Spread p) (hp : 0 ≤ p) (A : I → Finset X)
    (P : Finset X → Prop) [DecidablePred P]
    (sub : ∀ S, P S → ∃ f : I ↪ X, ∀ i, f i ∈ S ∧ f i ∈ A i) :
    d.prob P ≤ ∏ i, ((A i).card*p) := by
  let Q (f : I → X) (x : d.Ω) := Function.Injective f ∧ univ.image f ⊆ d.value x
  have a (x : d.Ω) (_ : x ∈ univ) (b : P (d.value x)) :
      ∃ f ∈ Fintype.piFinset A, Q f x := by
    obtain ⟨f,l⟩ := sub _ b
    exact ⟨f,Fintype.mem_piFinset.mpr (fun i => (l i).2),f.injective,
      image_subset_iff.mpr (fun i _ => (l i).1)⟩
  have e (f : I → X) : (∑ x with Q f x, d.w x) ≤ p^(Fintype.card I) := by
    by_cases inj : Function.Injective f
    · have v := h (univ.image f)
      rw [card_image_of_injective _ inj,card_univ] at v
      exact le_trans (sum_le_sum_of_subset_of_nonneg
        (fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.2⟩)
        (fun x _ _ => (d.pos x).le)) v
    · rw [filter_false_of_mem (fun x _ h => inj h.1),sum_empty]
      exact pow_nonneg hp _
  have v := Batches.cover univ d.w (fun i _ => (d.pos i).le) (Fintype.piFinset A)
    (fun x => P (d.value x)) Q a
  refine v.trans ((sum_le_sum (fun f _ => e f)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod,prod_mul_distrib,
    prod_const,card_univ]

end
end Designs.Resolvable.Exchange
