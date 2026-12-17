module

public import ResolvableDesigns.LocalOrders
public import ResolvableDesigns.CellTotals

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {σ C : ℝ}

/-- Points using colour i in the first colouring and colour j on
the corresponding block in the second. -/
def pair (f : Maps U) (i j : Fin q) :=
  univ.filter fun x => i ∈ U x ∧ extend (U x) (f x) i = j

@[simp] theorem pair_mem (f : Maps U) (i j : Fin q) (x : Fin n) :
    x ∈ pair f i j ↔ i ∈ U x ∧ extend (U x) (f x) i = j := by simp [pair]

theorem pair_total (f : Maps U) :
    ∑ i, ∑ j, (pair f i j).card = total U := by
  have e (i j : Fin q) :
      (pair f i j).card =
      ∑ x, if i ∈ U x then (if extend (U x) (f x) i = j then 1 else 0) else 0 := by
    rw [show (pair f i j).card = ∑ _ ∈ pair f i j, (1:ℕ) by simp,pair,sum_filter]
    simp only [ite_and]
  simp only [e]
  have t (i : Fin q) :
      (∑ j, ∑ x, if i ∈ U x then (if extend (U x) (f x) i = j then 1 else 0) else 0) =
      ∑ x, if i ∈ U x then (1:ℕ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases h : i ∈ U x <;> simp [h]
  rw [sum_congr rfl (fun i _ => t i),sum_comm]
  simp [total]

theorem row_frequency (f : Maps U) (ne : (full U).Nonempty) (i j : Fin q) :
    (full U).card * Entropy.row (law U f) i j =
      ((pair f i j ∩ full U).card:ℝ) := by
  have e := freq_sum ne (fun x => extend (U x) (f x))
    (fun w => if w i = j then (1:ℝ) else 0)
  have a : (full U).filter (fun x => extend (U x) (f x) i = j) = pair f i j ∩ full U := by
    ext x
    simp only [mem_filter,mem_inter,pair_mem]
    by_cases h : x ∈ full U
    · simp [h,(mem_filter.mp h).2]
    · simp [h]
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,a,sum_const,nsmul_eq_mul,
    Entropy.row,law] using e

end
end Designs.Resolvable.Omissions
