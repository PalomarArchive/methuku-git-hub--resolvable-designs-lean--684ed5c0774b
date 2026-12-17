module

public import ResolvableDesigns.AssignPoints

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
variable [Fintype U] {P : U → Wire n r} {A : U → Fin r} {z : U → Fin n}
namespace Labels


def topBoard (E : Labels U n r) (A : U → Fin r) : Board n r :=
  fun y => (fibre A y).image E.x

theorem top_mem {u : U} : E.x u ∈ topBoard E A (A u) :=
  mem_image_of_mem _ (in_fibre.mpr rfl)

theorem top_clear (a : ∀ u, E.x u ∉ X (A u)) (y) : Disjoint (topBoard E A y) (X y) := by
  apply disjoint_left.mpr
  intro x u
  obtain ⟨i,t,rfl⟩ := mem_image.mp u
  rw [← in_fibre.mp t]
  exact a i

theorem top_mark (d : E.Private q A) :
    mark (topBoard E A) = ∑ u, dot (E.x u) (A u) := by
  funext x y
  simp only [Finset.sum_apply]
  by_cases h : x ∈ topBoard E A y
  · rw [unit_occupied h]
    obtain ⟨u,a,rfl⟩ := mem_image.mp h
    have e := in_fibre.mp a
    rw [sum_eq_single u]
    · simp [dot,e]
    · intro v _ ne
      exact ite_eq_right fun t => d.inj _ _ t.1 ne (t.2.trans e.symm)
    · simp
  · rw [mark,ite_eq_right h]
    symm
    exact sum_eq_zero fun u _ => ite_eq_right fun t =>
      h (mem_image.mpr ⟨u,in_fibre.mpr t.2,t.1⟩)

theorem top_rows (d : E.Private q A) (x) : row (topBoard E A) x = (E.line x).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [← mark_row,top_mark d]
  simp only [Finset.sum_apply]
  rw [sum_comm]
  have e (u : U) : ∑ y, dot (E.x u) (A u) x y =
      if E.x u = x then (1:ℤ) else 0 := by
    by_cases a : E.x u = x <;> simp [dot,a]
  rw [sum_congr rfl (fun u _ => e u),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold line fibre
  congr 3

theorem uses_eq (A : U → Fin r) (y) : uses univ A y = (fibre A y).card := by
  unfold uses fibre
  congr 2

theorem top_cols (E : Labels U n r) (z : ∀ i, (uses univ A i:ℝ) ≤ ε*n) :
    perCol (topBoard E A) ε :=
  fun i => (Nat.cast_le.mpr card_image_le).trans (by rw [← uses_eq];exact z i)

theorem demand_eq (E : Labels U n r) (P : U → Wire n r) (y) :
    E.demand P y = ((E.column y).card:ℤ) + uses univ (colours P) y := by
  simp only [demand,bundle,Finset.sum_apply,Pi.add_apply,sum_add_distrib,tick]
  have s (f : U → Fin r) : (∑ u, if y = f u then (1:ℤ) else 0) = (uses univ f y:ℤ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp [uses,eq_comm]
  rw [column,← uses_eq]
  exact congrArg₂ (·+·) (s E.y) (s (colours P))

theorem demand_bound (w : Width E X p q g δ) (p : 0 ≤ δ)
    (z : ∀ i, (uses univ (colours P) i:ℝ) ≤ ε*n) :
    budget (E.demand P) (δ+ε) n := by
  intro i
  rw [demand_eq,Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_mul]
  exact add_le_add ((le_add_of_nonneg_right (by positivity)).trans (w.vertical p i)) (z i)

end Labels

end
end Designs.Resolvable.Layout
