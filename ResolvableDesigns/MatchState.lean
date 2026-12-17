module

public import ResolvableDesigns.GreedyDrift

@[expose] public section
namespace Designs.Resolvable.Nibble
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {V β : Type} [DecidableEq V] {b : ℕ} {c : ℝ}

namespace Graph
variable {H : Graph V β} {M : Finset β} {A T : Finset V} {v : V}

/-- A matching is a set of pairwise disjoint selected edges. -/
def Matching (H : Graph V β) (M : Finset β) : Prop :=
  M ⊆ H.E ∧ ∀ f ∈ M, ∀ g ∈ M, f ≠ g → Disjoint (H.pts f) (H.pts g)

def rest (H : Graph V β) (M : Finset β) := H.U \ M.biUnion H.pts

@[simp] theorem rest_empty (H : Graph V β) : H.rest ∅ = H.U := by simp [rest]

theorem rest_insert [DecidableEq β] (H : Graph V β) (M : Finset β) (f : β) :
    H.rest (insert f M) = H.rest M \ H.pts f := by
  ext x
  simp only [rest,biUnion_insert,mem_sdiff,mem_union]
  tauto

theorem Matching.next [DecidableEq β] (a : H.Matching M) {f : β} (hf : f ∈ H.edges (H.rest M)) :
    H.Matching (insert f M) := by
  obtain ⟨e,h⟩ := mem_filter.mp hf
  have dis (g : β) (m : g ∈ M) : Disjoint (H.pts f) (H.pts g) :=
    disjoint_left.mpr fun x h₁ h₂ => (mem_sdiff.mp (h h₁)).2 (mem_biUnion.mpr ⟨g,m,h₂⟩)
  refine ⟨insert_subset e a.1,?_⟩
  intro g m i u ne
  rcases mem_insert.mp m with rfl|g'
  · exact dis i ((mem_insert.mp u).resolve_left (Ne.symm ne))
  rcases mem_insert.mp u with rfl|i'
  · exact (dis g g').symm
  exact a.2 g g' i i' ne

def target (p : ℝ) (q j : ℕ) := (1-(q : ℝ)*p)^j

def deviation (H : Graph V β) (p : ℝ) (j : ℕ) (M : Finset β) (F : Sets V) :=
  F.value (H.rest M) - F.mass * target p F.rank j

theorem Unit.close (a : H.Unit b c) {e p : ℝ} {j : ℕ}
    (low : ∀ v ∈ H.U, |H.deviation p j M (H.link b v)| < e) :
    ∀ v ∈ H.rest M, |H.through (H.rest M) v - target p (b-1) j| ≤ e := by
  intro x hx
  have g := low x (mem_sdiff.mp hx).1
  rw [deviation,a.mass (mem_sdiff.mp hx).1,one_mul,link_value _ _ hx] at g
  exact g.le

end Graph

end
end Designs.Resolvable.Nibble
