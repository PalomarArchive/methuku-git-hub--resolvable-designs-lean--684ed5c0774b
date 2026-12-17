module

public import ResolvableDesigns.OrderSymmetry

@[expose] public section
namespace Designs.Resolvable.Entropy
open Finset
open scoped Classical
noncomputable section

open Real
variable {q : ℕ} {i j x : Fin q}
  {p : Fin q → Fin q → ℝ} {o w : Order q} {m : ℕ}

theorem offer_expand (p : Fin q → Fin q → ℝ) (o w : Order q) (i : Fin q) :
    offer p o w i = p i (w i) +
      ∑ j, if o j < o i then p i (w j) else 0 := by
  have e : (remaining o i).erase i = univ.filter (fun j => o j < o i) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_erase,remain_iff]
    rw [lt_iff_le_and_ne,and_comm]
    simp
  rw [offer,← add_sum_erase _ _ ((remain_iff o).mpr le_rfl),e,sum_filter]

theorem later_mul (hq : 2 ≤ q) (g : Fin q → ℝ) (w : Order q) (i j : Fin q) :
    (∑ o : Order q, g (o i) * (if o j < o i then p i (w j) else 0)) =
    (∑ o : Order q, g (o i) * ((o i).val / ((q : ℝ)-1))) *
      (if j = i then 0 else p i (w j)) := by
  by_cases e : j = i
  · simp [e]
  rw [ite_eq_right e,← later_value hq _ e]
  simp [later,sum_mul,mul_ite,ite_mul]

theorem offer_average (hq : 2 ≤ q) (mass : ∀ i, ∑ j, p i j = 1)
    (w : Order q) (i : Fin q) (g : Fin q → ℝ) :
    (∑ o : Order q, g (o i)*offer p o w i) =
      ∑ o : Order q, g (o i)*expected q (p i (w i)) (o i).val := by
  have e : (∑ j, if j = i then 0 else p i (w j)) = 1-p i (w i) := by
    have v := Fintype.sum_equiv w (fun j => p i (w j)) (p i) (fun _ => rfl)
    rw [mass,← add_sum_erase _ _ (mem_univ i)] at v
    rw [← add_sum_erase _ _ (mem_univ i),ite_eq_left rfl,zero_add,
      sum_congr rfl (fun j h => ite_eq_right (ne_of_mem_erase h))]
    exact eq_sub_of_add_eq' v
  simp only [offer_expand,mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset (Order q))) (t := (univ : Finset (Fin q))),
    sum_congr rfl (fun j _ => later_mul (p := p) hq g w i j),← mul_sum,e,sum_mul,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro o _
  unfold expected
  ring

end
end Designs.Resolvable.Entropy
