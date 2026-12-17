module

public import ResolvableDesigns.CodeMass

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}
  {p : Fin q → Fin q → ℝ} {o w : Order q} {m : ℕ}

/-- Weighted count of orders in which j is still available after i.
The arbitrary weight sees only the rank of i. -/
def later (i j : Fin q) (f : Fin q → ℝ) :=
  ∑ o : Order q, if o j < o i then f (o i) else 0

theorem later_same (f : Fin q → ℝ) (a : j ≠ i) (b : x ≠ i) :
    later i j f = later i x f := by
  symm
  simpa [later,change,Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm b)]
    using sum_change j x (fun o => if o j < o i then f (o i) else 0)

theorem later_sum (i : Fin q) (f : Fin q → ℝ) :
    ∑ j, later i j f = ∑ o : Order q, f (o i) * (o i).val := by
  unfold later
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  have e : (univ.filter (fun j => o j < o i)) = (remaining o i).erase i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_erase,remain_iff]
    rw [lt_iff_le_and_ne,and_comm]
    simp
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_erase_of_mem ((remain_iff _).mpr le_rfl),
    remain_card,Nat.add_sub_cancel,mul_comm]

theorem later_value (hq : 2 ≤ q) (f : Fin q → ℝ) (a : j ≠ i) :
    later i j f = ∑ o : Order q, f (o i) * ((o i).val / ((q : ℝ)-1)) := by
  have p : 0 < (q : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < q))
  have u (x : Fin q) (h : x ∈ (univ.erase i)) : later i x f = later i j f :=
    later_same f (ne_of_mem_erase h) a
  have h := later_sum i f
  rw [← add_sum_erase _ _ (mem_univ i),sum_congr rfl u,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at h
  have e : later i i f = 0 := by simp [later]
  rw [e,zero_add,mul_comm] at h
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,← h]
  rw [mul_assoc,mul_inv_cancel₀ p.ne',mul_one]

end
end Designs.Resolvable.Entropy
