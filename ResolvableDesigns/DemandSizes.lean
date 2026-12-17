module

public import ResolvableDesigns.StableBounds

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}

theorem count_tasks (T : Tasks n k r) :
    T.card = (∑ i : Fin r, (univ.filter fun x : Fin n => Sum.inl (x,i) ∈ T).card) +
      (univ.filter fun U : Face n k => Sum.inr U ∈ T).card := by
  have e : (∑ z : Task n k r, if z ∈ T then 1 else 0) = T.card := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [← e,Fintype.sum_sum_type,Fintype.sum_prod_type,sum_comm]
  simp only [card_filter]

theorem task_total (H : Board n r) (E : Family n k) :
    (demands H E).card = (∑ i, (H i).card) + E.card := by
  rw [count_tasks]
  simp only [hole,block,filter_mem_eq_inter,univ_inter]

theorem task_row (H : Board n r) (E : Family n k) (x : Fin n) :
    ((demands H E).filter (atRow x)).card = row H x + degree E {x} := by
  rw [count_tasks]
  simp only [mem_filter,hole,block,atRow]
  congr 1
  · unfold row
    conv_rhs => rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases m : x ∈ H i
    · rw [ite_eq_left m]
      have e : (univ.filter fun y => y ∈ H i ∧ x = y) = {x} := by ext y;simp [eq_comm];grind
      rw [e,card_singleton]
    · have none : (univ.filter fun y => y ∈ H i ∧ x = y) = ∅ := by ext y;simp;grind
      rw [ite_eq_right m,none,card_empty]
  · unfold degree
    congr 1
    ext
    simp

theorem task_col (H : Board n r) (E : Family n k) (i : Fin r) :
    ((demands H E).filter (atCol i)).card = (H i).card := by
  rw [count_tasks]
  simp only [mem_filter,hole,block,atCol,and_false,filter_false,card_empty,add_zero]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

end
end Designs.Resolvable.Patch
