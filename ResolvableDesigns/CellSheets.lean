module

public import ResolvableDesigns.RectangleList
public import ResolvableDesigns.LocalBounds
import Mathlib.Tactic.Abel

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}

abbrev Sheet (n r : ℕ) := Fin n → Fin r → ℤ

def dot (x : Fin n) (i : Fin r) : Sheet n r := fun y j =>
  if x = y ∧ i = j then 1 else 0

def block (T : Face n k) (i : Fin r) : Sheet n r := ∑ x ∈ T.val, dot x i

def diag (x z : Fin n) (i j : Fin r) (b : Bool) : Sheet n r :=
  if b then dot x j + dot z i else dot x i + dot z j

def reply (R : Request n r) (b : Bool) := diag R.x R.z R.i R.j b

theorem mark_dot (x : Fin n) (i : Fin r) : mark (onlyAt {x} i) = dot x i := by
  funext a b
  simp [mark,dot,eq_comm,and_comm]

theorem mark_block (T : Face n k) (i : Fin r) : mark (onlyAt T.val i) = block T i := by
  funext a b
  by_cases h : i = b
  · subst b
    simp [mark,block,dot,Finset.sum_apply]
  · simp [mark,block,dot,Finset.sum_apply,h,Ne.symm h]

theorem mark_join (s : ∀ i, Disjoint (X i) (Y i)) :
    mark (X ⊔ Y) = mark X + mark Y := by
  funext x i
  have d : x ∈ X i → x ∉ Y i := fun h => disjoint_left.mp (s i) h
  simp only [mark,Pi.sup_apply,sup_eq_union,mem_union,Pi.add_apply]
  split_ifs <;> first | decide | tauto

theorem mark_reply (R : Request n r) (b) : mark (R.cells b) = reply R b := by
  cases b
  · rw [Request.plain,mark_join,mark_dot,mark_dot]
    · rfl
    · intro i
      exact disjoint_left.mpr fun x a b =>
        R.diff ((mem_onlyAt.mp a).1.symm.trans (mem_onlyAt.mp b).1)
  · rw [Request.flip,mark_join,mark_dot,mark_dot]
    · rfl
    · intro i
      exact disjoint_left.mpr fun x a b =>
        R.diff ((mem_onlyAt.mp b).1.symm.trans (mem_onlyAt.mp a).1)

theorem mark_sum (K : Board n r) : ∑ y, ∑ x ∈ K y, dot x y = mark K := by
  funext a b
  simp only [Finset.sum_apply,dot,mark]
  rw [sum_eq_single b]
  · simp
  · intro c _ h; simp [h]
  · simp

theorem mark_col (K : Board n r) (i : Fin r) : ∑ x, mark K x i = ((K i).card:ℤ) := by
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp

theorem mark_row (K : Board n r) (x : Fin n) : ∑ i, mark K x i = (row K x:ℤ) := by
  simp only [mark,row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem mark_inj : Function.Injective (mark (n := n) (r := r)) := by
  intro A B h
  funext i
  ext x
  have s := congrFun (congrFun h x) i
  unfold mark at s
  split_ifs at s <;> tauto

theorem bit (K : Board n r) (x i) : 0 ≤ mark K x i ∧ mark K x i ≤ 1 := by
  unfold mark;split <;> decide

end
end Designs.Resolvable.Select
