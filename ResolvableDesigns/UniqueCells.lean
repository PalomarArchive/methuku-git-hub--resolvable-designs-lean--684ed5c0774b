module

public import ResolvableDesigns.Offers

@[expose] public section
namespace Designs.Resolvable.Select
open Finset
open scoped Classical
noncomputable section

open Requests Exchange Rectangles
variable {n k r t H : ℕ} {Ω I : Type} {x z : Fin n} {i j : Fin r}
  {L : Fin r → Finset (Fin r)} {K X Y W : Board n r}
variable {f g : Ω → Sheet n r} {S : Finset I}

def Count (S : Finset I) (A : I → Board n r) := ∑ i ∈ S, mark (A i)

variable {A : I → Board n r}

theorem count_nonneg (S : Finset I) (A : I → Board n r) : 0 ≤ Count S A :=
  sum_nonneg fun _ _ x y => (bit _ x y).1

theorem count_ge {i : I} (A : I → Board n r) (h : i ∈ S) : mark (A i) ≤ Count S A :=
  single_le_sum (f := fun j => mark (A j)) (fun _ _ x y => (bit _ x y).1) h

theorem unit_occupied (h : x ∈ K j) : mark K x j = 1 := ite_eq_left h

theorem count_sep {i j : I} (a : Count S A ≤ mark K) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (y : Fin r) : Disjoint (A i y) (A j y) := by
  apply disjoint_left.mpr
  intro x u v
  have f : Count (S.erase i) A + mark (A i) = Count S A := sum_erase_add _ _ hi
  have c := (show Count (S.erase i) A + mark (A i) ≤ mark K from f.le.trans a) x y
  have d := count_ge A (mem_erase.mpr ⟨ne.symm,hj⟩) x y
  simp only [Pi.add_apply,unit_occupied u,unit_occupied v] at c d
  have := (bit K x y).2
  omega

theorem count_union (a : Count S A ≤ mark K) :
    mark (unionBoard S A) = Count S A := by
  funext x y
  by_cases u : x ∈ unionBoard S A y
  · obtain ⟨i,z,h⟩ := mem_biUnion.mp u
    rw [unit_occupied u]
    have v := count_ge A z x y
    rw [unit_occupied h] at v
    exact le_antisymm v ((a x y).trans (bit K x y).2)
  · rw [mark,ite_eq_right u]
    unfold Count
    simp only [Finset.sum_apply]
    exact (sum_eq_zero fun i hi => ite_eq_right (fun v => u (mem_biUnion.mpr ⟨i,hi,v⟩))).symm

theorem of_mark_le (a : mark X ≤ mark K) : ∀ y, X y ⊆ K y := by
  intro y x h
  have z := a x y
  rw [unit_occupied h] at z
  by_contra no
  simp [mark,no] at z

theorem join_split (a : mark X + mark Y = mark K) :
    (∀ y, Disjoint (X y) (Y y)) ∧ X ⊔ Y = K := by
  have s (y) : Disjoint (X y) (Y y) := by
    apply disjoint_left.mpr
    intro x u v
    have z := congrFun (congrFun a x) y
    simp only [Pi.add_apply,unit_occupied u,unit_occupied v] at z
    have := (bit K x y).2
    omega
  exact ⟨s,mark_inj ((mark_join s).trans a)⟩

end
end Designs.Resolvable.Select
