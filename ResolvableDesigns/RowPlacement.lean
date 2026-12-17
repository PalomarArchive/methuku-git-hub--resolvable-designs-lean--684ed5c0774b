module

public import ResolvableDesigns.ChoosePoint

@[expose] public section
namespace Designs.Resolvable.Layout
open Finset
open scoped Classical
noncomputable section

open Select Rectangles Requests Network
variable {n r h l : ℕ} {Ω V U : Type} {x : Fin n} {i : Fin r}
  {q : Fin r → Fin l} {L : Fin r → Finset (Fin r)} {K X Y : Board n r}
  {a b : Ω → Sheet n r} {M : Sheet n r}
variable {m g : ℕ} {p : Fin n → Fin m} {D : Frame (Fin n) (Fin r)} {E : Labels U n r}
  {α β δ ε η : ℝ}
variable {R : U → Finset (Fin r)} {s : Finset U} {W Z : Board n r}

def band (x : Fin n) (S : Finset (Fin r)) : Board n r :=
  fun i => if i ∈ S then {x} else ∅

theorem in_band {S : Finset (Fin r)} {y} : y ∈ band x S i ↔ i ∈ S ∧ y = x := by
  by_cases h : i ∈ S <;> simp [band,h]

theorem band_eq (x : Fin n) (S : Finset (Fin r)) : mark (band x S) = spreadRow x S := by
  funext y i
  by_cases h : x = y
  · subst y
    simp [mark,spreadRow,Finset.sum_apply,dot,in_band]
  · simp [mark,spreadRow,Finset.sum_apply,dot,in_band,h,Ne.symm h]

theorem band_row (x y : Fin n) (S : Finset (Fin r)) :
    row (band x S) y = if y = x then S.card else 0 := by
  by_cases h : y = x
  · simp [row,in_band,h]
  · simp [row,in_band,h]

theorem column_sum (x : Fin n) (S : Finset (Fin r)) (i : Fin r) :
    ∑ y, spreadRow x S y i = tab S i := by
  rw [← band_eq,mark_col,tab_apply]
  by_cases z : i ∈ S <;> simp [band,z]

structure Placement (s : Finset U) (R : U → Finset (Fin r)) (K W : Board n r)
    (z : U → Fin n) (α : ℝ) : Prop where
  rows : perRow W α
  free : ∀ i, Disjoint (W i) (K i)
  mark_eq : mark W = ∑ u ∈ s, spreadRow (z u) (R u)
  on : ∀ u ∈ s, ∀ i ∈ R u, z u ∈ W i

variable {z : U → Fin n}

theorem Placement.columns (a : Placement s R K W z α) (i) :
    ((W i).card:ℤ) = (∑ u ∈ s, tab (R u)) i := by
  rw [← mark_col,a.mark_eq]
  simp only [Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => column_sum _ _ _

theorem Placement.add (a : Placement s R K W z α) {u : U} (m : u ∉ s)
    (w : (R u).card ≤ h) (l : (row W x:ℝ) + h ≤ α*r)
    (p : ∀ i ∈ R u, x ∉ K i ∪ W i) :
    Placement (insert u s) R K (band x (R u) ⊔ W) (Function.update z u x) α := by
  have b (i) : Disjoint (band x (R u) i) (K i ∪ W i) := by
    apply disjoint_left.mpr
    intro y t
    obtain ⟨d,rfl⟩ := in_band.mp t
    exact p i d
  have e (v) (t : v ∈ s) : Function.update z u x v = z v :=
    Function.update_of_ne (ne_of_mem_of_not_mem t m) _ _
  refine ⟨?_,fun i => disjoint_union_left.mpr
    ⟨(b i).mono_right subset_union_left,a.free i⟩,?_,?_⟩
  · intro y
    rw [row_add (fun i => (b i).mono_right subset_union_right),band_row,Nat.cast_add]
    by_cases c : y = x
    · subst y
      rw [ite_eq_left rfl,add_comm]
      exact (add_le_add le_rfl (Nat.cast_le.mpr w)).trans l
    · simpa [c] using a.rows y
  · rw [mark_join (fun i => (b i).mono_right subset_union_right),band_eq,
      sum_insert m,Function.update_self,a.mark_eq]
    exact congrArg (_ + ·) (sum_congr rfl fun v t => by rw [e v t])
  · intro v t i d
    rcases mem_insert.mp t with rfl|h
    · rw [Function.update_self]
      exact mem_union_left _ (in_band.mpr ⟨d,rfl⟩)
    · rw [e _ h]
      exact mem_union_right _ (a.on _ h _ d)

end
end Designs.Resolvable.Layout
