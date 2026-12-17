module

public import ResolvableDesigns.Incidence
public import ResolvableDesigns.Application

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

/-- Double count flags U ⊆ e ⊆ T. -/
theorem flags (D : Family n k) (U : Face n j) (hj : j ≤ t) :
    ∑ e : Face n t with U.val ⊆ e.val, degree D e.val =
    degree D U.val * (k-j).choose (t-j) := by
  simp only [degree, card_filter, sum_filter, ite_sum_zero]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  by_cases hU : U.val ⊆ T.val
  · rw [ite_eq_left hU, one_mul]
    simp only [← ite_and, ← card_filter]
    rw [interval_card U T.val hj hU,T.property]
  · rw [ite_eq_right hU, zero_mul]
    exact sum_eq_zero fun e _ => by
      split_ifs with s u
      · exact (hU (s.trans u)).elim
      all_goals rfl

theorem degree_sum (D : Family n k) (j : ℕ) :
    ∑ U : Face n j, degree D U.val = D.card * k.choose j := by
  simpa [degree] using flags (t := j) D (⟨∅,rfl⟩ : Face n 0) (Nat.zero_le _)

theorem card_design {D : Family n k} (h : IsDesign t v D) (hk : t ≤ k) :
    D.card = blocks n k t v := by
  have a := degree_sum D t
  simp only [h.2, sum_const, card_univ, face_count, smul_eq_mul] at a
  unfold blocks b
  rw [mul_comm v, a, Nat.mul_div_cancel _ (Nat.choose_pos hk)]

theorem point_design {D : Family n k} (h : IsDesign t v D) (hk : t ≤ k) (ht : 1 ≤ t)
    (x : Fin n) : degree D {x} = classes n k t v := by
  have a := flags D (⟨{x},card_singleton _⟩ : Face n 1) ht
  rw [sum_congr rfl (fun e _ => h.2 e),sum_const,smul_eq_mul] at a
  have b := full_degree (⟨{x},card_singleton _⟩ : Face n 1) ht
  unfold degree at b
  rw [b,mul_comm] at a
  unfold classes
  rw [a, Nat.mul_div_cancel _ (Nat.choose_pos (Nat.sub_le_sub_right hk 1))]

theorem count_cells {D : Family n k} (h : IsDesign t v D) (hk : t ≤ k) (ht : 1 ≤ t) :
    n * classes n k t v = blocks n k t v * k := by
  have f (U : Face n 1) : degree D U.val = classes n k t v := by
    obtain ⟨x,hx⟩ := card_eq_one.mp U.property
    rw [hx,point_design h hk ht]
  simpa [f,face_count,N,card_design h hk] using degree_sum D 1

end
end Designs.Resolvable
