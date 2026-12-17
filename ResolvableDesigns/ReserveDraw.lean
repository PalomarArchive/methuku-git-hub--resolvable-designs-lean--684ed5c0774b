module

public import ResolvableDesigns.RootPrice

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L j : ℕ} {F G : Family n k}
  {r : Fin n → ℕ} {x : Fin n} {T : Face n k}

/-- The reserve has exactly m chosen blocks per root. Additional occurrences
as an auxiliary point are bounded separately. -/
structure Reserve (t m L : ℕ) (F R : Family n k) : Prop where
  size : R.card = n*m
  away : Disjoint R F
  packing : IsPacking t R
  links : delta (t-1) R ≤ L
  lower : ∀ x : Fin n, m ≤ degree R {x}
  upper : ∀ x : Fin n, degree R {x} ≤ (auxCap k+1)*m

theorem State.finish (h : State t m L F 0 r G) : Reserve t m L F G := by
  refine ⟨by simpa using h.size,h.away,
    Finset.sup_le fun U _ => h.rows U,Finset.sup_le fun U _ => h.links U,?_,?_⟩
  · intro x
    have d : r x ≤ ∑ y, r y := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have a := h.todo
    have b := h.paid x
    omega
  · intro x
    exact (Nat.le_add_left _ _).trans (h.room x)

/-- A rooted alternative to uniform sequential choices in Section 7.
No conditioning on a concentration event is necessary. -/
theorem Plan.draw (p : Plan t m L F) :
    ∃ d : Draw (Family n k), (∀ i, Reserve t m L F (d.value i)) ∧
      ∀ T : Family n k, d.prob (T ⊆ ·) ≤ ((k : ℝ) * m * unitCost n k)^T.card := by
  obtain ⟨d,good,bound⟩ := run (State t m L F) price price_nonneg
    (fun _ _ _ s => p.picks s) _ _ _ (start t m L F)
  refine ⟨d,?_,?_⟩
  · intro i
    obtain ⟨r',s⟩ := good i
    rw [empty_union] at s
    exact s.finish
  · intro T
    simpa only [price_start,prod_const] using bound T

end
end Designs.Resolvable.Greedy
