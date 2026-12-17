module

public import ResolvableDesigns.CellSource

@[expose] public section
namespace Designs.Resolvable.Inputs
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V A B : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {X Y : Board n r} {D : Frame (Fin n) (Fin r)} {C : Rect (Fin n) (Fin r)}

def chosen (x : Fin n) (i : Fin r) (J : Target X Y) := decide (x ∈ J.board i)

theorem selected_sum (J : Target X Y) :
    (∑ i, ∑ x ∈ X i, if chosen x i J then dot x i else 0) = mark J.board := by
  apply Eq.trans _ (mark_sum _)
  refine sum_congr rfl fun i _ => ?_
  simp only [chosen,decide_eq_true_eq,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (J.sub i)]

theorem marked_supply (X Y : Board n r) (e : ∀ i, Near L q i i) (p : 2 ≤ h) :
    Supply q L h (fun J : Target X Y => mark J.board)
      (fun J => -mark J.board) (mark X) := by
  have r (i : Fin r) := Supply.sum (S := X i)
    (fun x _ => cell_supply x (chosen (X := X) (Y := Y) x i) (e i) p)
  have s := Supply.sum (S := univ) (fun i _ => r i)
  apply s.eq
  · exact selected_sum
  · intro J
    simp only [sum_neg_distrib,selected_sum]
  · exact (mark_sum X).le

theorem target_matrix (sub : ∀ i, Y i ⊆ X i) (J : Target X Y) :
    Routing.Balanced (mark J.board - mark Y) ∧ Routing.Bounded 1 (mark J.board - mark Y) ∧
      ∀ x i, mark X x i ≠ 1 → (mark J.board - mark Y) x i = 0 := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    simp only [Pi.sub_apply,sum_sub_distrib,mark_row,J.rows,sub_self]
  · intro y
    simp only [Pi.sub_apply,sum_sub_distrib,mark_col,J.col,sub_self]
  · intro x y
    have := Select.bit J.board x y
    have := Select.bit Y x y
    simp only [Pi.sub_apply]
    omega
  · intro x y m
    have a : x ∉ X y := fun h => m (unit_occupied h)
    have b : x ∉ J.board y := fun t => a (J.sub y t)
    have c : x ∉ Y y := fun t => a (sub y t)
    simp [mark,b,c]

end
end Designs.Resolvable.Inputs
