module

public import ResolvableDesigns.RowPlacement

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
variable [Fintype U] {z : U → Fin n}

def budget (a : Bill r) (β : ℝ) (n : ℕ) := ∀ y, (a y:ℝ) ≤ β*n

theorem budget.weaken {a b : Bill r} (p : budget a β n) (s : b ≤ a) : budget b β n :=
  fun i => (Int.cast_le.mpr (s i)).trans (p i)

theorem Placement.cols (a : Placement s R K W z α)
    (b : budget (∑ u, tab (R u)) β n) : perCol W β := by
  have t : (∑ u ∈ s, tab (R u)) ≤ ∑ u, tab (R u) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _ j
    rw [tab_apply]
    change (0:ℤ) ≤ _
    split <;> decide
  intro i
  have e := b.weaken t i
  rw [← a.columns] at e
  simpa using e

theorem assign (c : Capacity n r h α β) (k : perCol K β) (w : ∀ u, (R u).card ≤ h)
    (b : budget (∑ u, tab (R u)) β n) :
    ∃ (z : U → Fin n) (W : Board n r), Placement univ R K W z α ∧ perCol W β := by
  have e (s) : ∃ (z : U → Fin n) (W : Board n r), Placement s R K W z α := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0,c.pos⟩,⊥,⟨?_,by simp,?_,by simp⟩⟩
      · intro x
        simpa [row] using c.cells.le
      · funext x i
        simp [mark]
    | @insert u s m ih =>
      obtain ⟨z,W,p⟩ := ih
      obtain ⟨x,f,g⟩ := c.next k (p.cols b) (w u)
      exact ⟨_,_,p.add m (w u) f g⟩
  obtain ⟨z,W,s⟩ := e univ
  exact ⟨z,W,s,s.cols b⟩

omit [Fintype U] in
/-- The final call implements every deferred row simultaneously. -/
theorem finish_rows {a : Bill r} {f : Ω → Sheet n r}
    (c : Capacity n r h α β) (k : perCol K β)
    (b : budget a β n) (v : Fresh K L h f a) :
    ∃ W, perRow W α ∧ perCol W β ∧ (∀ i, Disjoint (W i) (K i)) ∧
      Makes L h (fun ω => f ω + mark W) := by
  obtain ⟨I,t,R,p,m,l⟩ := v
  obtain ⟨z,W,g,y⟩ := assign c k p (b.weaken m)
  refine ⟨W,g.rows,y,g.free,?_⟩
  have u := l z (fun i y d =>
    disjoint_left.mp (g.free y) (g.on i (mem_univ i) y d))
  exact u.eq fun ω => by rw [g.mark_eq]

end
end Designs.Resolvable.Layout
