module

public import ResolvableDesigns.Assignment

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {ι α : Type} [DecidableEq α]

/-- Charge a slot according to the intersection of its internal set with T.
The loss is at most one term for each subset of T. -/
theorem visit_cost (A : Finset ι) (V : ι → Finset α) (T : Finset α)
    {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ U ⊆ T, ((A.filter (fun i => U ⊆ V i)).card : ℝ) ≤ a^U.card * b) :
    (∑ i ∈ A, a^(T \ V i).card) ≤ 2^T.card * a^T.card * b := by
  let w (i : ι) := a^(T \ V i).card
  have s := cover A w (by intro i _; unfold w; positivity) T.powerset
    (fun _ => True) (fun U i => T ∩ V i = U)
    (fun i _ _ => ⟨_,mem_powerset.mpr inter_subset_left,rfl⟩)
  rw [filter_true] at s
  refine s.trans ?_
  calc
    _ ≤ ∑ _ ∈ T.powerset, a^T.card * b := by
      apply sum_le_sum
      intro U hU
      have sub := mem_powerset.mp hU
      have eq (i : ι) (hi : i ∈ A.filter (fun i => T ∩ V i = U)) :
          w i = a^(T.card - U.card) := by
        unfold w
        rw [← (mem_filter.mp hi).2,card_sdiff, inter_comm (V i)]
      refine (sum_congr rfl eq).le.trans ?_
      rw [sum_const,nsmul_eq_mul]
      have le : A.filter (fun i => T ∩ V i = U) ⊆ A.filter fun i => U ⊆ V i := by
        intro i hi
        obtain ⟨hi,eq⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi, eq ▸ inter_subset_right⟩
      apply (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card le)).trans (h U sub)) (by positivity)).trans_eq
      rw [mul_right_comm,← pow_add,Nat.add_sub_of_le (card_le_card sub)]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

end
end Designs.Resolvable.Batches
