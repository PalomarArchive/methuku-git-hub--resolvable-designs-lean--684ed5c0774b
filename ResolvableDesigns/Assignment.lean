module

public import ResolvableDesigns.Application
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

variable {Ω ι α β : Type}

/-- A union bound for weighted tests on the retained outcomes. -/
theorem cover (G : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ G, 0 ≤ w x)
    (A : Finset ι) (P : Ω → Prop) (Q : ι → Ω → Prop)
    [DecidablePred P] [∀ i, DecidablePred (Q i)]
    (sub : ∀ x ∈ G, P x → ∃ i ∈ A, Q i x) :
    (∑ x ∈ G with P x, w x) ≤ ∑ i ∈ A, ∑ x ∈ G with Q i x, w x := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have pos (i : ι) (_hi : i ∈ A) : 0 ≤ if Q i x then w x else 0 := by
    split
    · exact hw x hx
    · exact le_rfl
  split
  next hp =>
    obtain ⟨i,hi,hq⟩ := sub x hx hp
    simpa only [ite_eq_left hq] using single_le_sum pos hi
  next => exact sum_nonneg pos

/- Required internal points are tagged by the batch.
Taking the union counts each point only once within a batch. -/
variable [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def need (U : β → ι → Finset α) (H : Finset (β × ι)) : Finset α :=
  H.biUnion fun b => U b.1 b.2

theorem need_size (U : β → ι → Finset α) (H : Finset (β × ι)) (T : β) (i : ι) :
    (need U (insert (T,i) H)).card = (need U H).card + (U T i \ need U H).card := by
  have e : need U (insert (T,i) H) = (U T i \ need U H) ∪ need U H := by
    rw [sdiff_union_self_eq_union]
    simp [need]
  rw [e,card_union_of_disjoint sdiff_disjoint,add_comm]

/-- H is a partial assignment of test blocks to batches. -/
def event (B : Ω → Finset (β × ι)) (H : Finset (β × ι)) (T : Finset β) (x : Ω) :=
  H ⊆ B x ∧ T ⊆ (B x).image Prod.fst

end
end Designs.Resolvable.Batches
