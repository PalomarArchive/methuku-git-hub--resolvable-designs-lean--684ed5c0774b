module

public import ResolvableDesigns.VisitCounts

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {ι α : Type} [DecidableEq α] {k : ℕ}

/-- At most one point of a tested block may have been prescribed in a batch. -/
def slots (A : Finset ι) (B : ι → Finset α) (T : Finset α) :=
  A.filter fun i => (T ∩ B i).card ≤ 1

/-- Uniform visit counts, with and without a specified root. -/
structure Visits (k : ℕ) (A : Finset ι) (B V : ι → Finset α) (a b c : ℝ) : Prop where
  ordinary : ∀ U : Finset α, U.card ≤ k →
    ((A.filter (fun i => U ⊆ V i)).card : ℝ) ≤ a^U.card * b
  rooted : ∀ x : α, ∀ U : Finset α, U.card ≤ k →
    (((A.filter (fun i => x ∈ B i)).filter (fun i => U ⊆ V i)).card : ℝ) ≤ a^U.card * c

theorem Visits.bound {A : Finset ι} {B V : ι → Finset α} {a b c : ℝ}
    (s : Visits k A B V a b c) (ha : 0 ≤ a)
    (T : Finset α) (size : T.card = k) :
    (∑ i ∈ slots A B T, a^((T \ B i) \ V i).card) ≤
      2^k * a^k * b + k * (2^(k-1) * a^(k-1) * c) := by
  let R (x : α) := A.filter fun i => x ∈ B i
  have ord := visit_cost A V T ha fun U hU => s.ordinary U ((card_le_card hU).trans_eq size)
  have root (x : α) (hx : x ∈ T) :
      (∑ i ∈ R x, a^((T.erase x) \ V i).card) ≤ 2^(k-1) * a^(k-1) * c := by
    have e := visit_cost (R x) V (T.erase x) ha fun U hU =>
      s.rooted x U ((card_le_card (hU.trans (erase_subset _ _))).trans_eq size)
    rwa [card_erase_of_mem hx,size] at e
  have all := sum_le_sum root
  rw [sum_const,nsmul_eq_mul,size] at all
  rw [size] at ord
  refine le_trans ?_ (add_le_add ord all)
  simp only [slots,R,sum_filter]
  rw [sum_comm (s := T),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have nonneg (x : α) (_ : x ∈ T) :
      0 ≤ if x ∈ B i then a^((T.erase x) \ V i).card else 0 := by
    split <;> positivity
  split
  next h =>
    by_cases d : T ∩ B i = ∅
    · rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr d)]
      exact le_add_of_nonneg_right (sum_nonneg nonneg)
    · obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm h (card_pos.mpr (nonempty_iff_ne_empty.mpr d)))
      have pair := mem_inter.mp (show x ∈ T ∩ B i by simp [hx])
      have eq : T \ B i = T.erase x := by
        ext y
        rw [mem_sdiff,mem_erase]
        have iff : y ∈ T ∧ y ∈ B i ↔ y = x := by rw [← mem_inter,hx,mem_singleton]
        tauto
      rw [eq]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      simpa only [ite_eq_left pair.2] using single_le_sum nonneg pair.1
  next => exact add_nonneg (by positivity) (sum_nonneg nonneg)

end
end Designs.Resolvable.Batches
