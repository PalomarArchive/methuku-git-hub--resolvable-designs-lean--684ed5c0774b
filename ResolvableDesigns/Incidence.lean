module

public import ResolvableDesigns.Process
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
namespace Designs.Resolvable
open Finset

variable {n k t j v : ℕ}

theorem degree_union {D G : Family n k} (disj : Disjoint D G) (U : Finset (Fin n)) :
    degree (D ∪ G) U = degree D U + degree G U := by
  unfold degree
  rw [filter_union, card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))]

theorem delta_union (j : ℕ) (D G : Family n k) :
    delta j (D ∪ G) ≤ delta j D + delta j G := by
  apply Finset.sup_le
  intro U _
  unfold degree
  rw [filter_union]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (degree_le_delta D U) (degree_le_delta G U))

/-- Count intermediate t-sets through U inside V by deleting U. -/
theorem interval_card (U : Face n j) (V : Finset (Fin n)) (hj : j ≤ t)
    (sub : U.val ⊆ V) :
    ((univ : Family n t).filter fun e => U.val ⊆ e.val ∧ e.val ⊆ V).card =
      (V.card - j).choose (t-j) := by
  have hv : (V \ U.val).card = V.card - j := by
    rw [card_sdiff_of_subset sub, U.property]
  rw [← hv, ← card_powersetCard]
  apply card_bij (fun e _ => e.val \ U.val)
  · intro e he
    obtain ⟨_, h1,h2⟩ := mem_filter.mp he
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · exact fun _ h => mem_sdiff.mpr ⟨h2 (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    · rw [card_sdiff_of_subset h1, e.property, U.property]
  · intro e he f hf eq
    apply Subtype.ext
    rw [← sdiff_union_of_subset (mem_filter.mp he).2.1,
        ← sdiff_union_of_subset (mem_filter.mp hf).2.1, eq]
  · intro W hw
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hw
    have dj : Disjoint W U.val := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hsub h)).2
    have c : (W ∪ U.val).card = t := by
      rw [card_union_of_disjoint dj, hcard, U.property, Nat.sub_add_cancel hj]
    refine ⟨⟨W ∪ U.val,c⟩, mem_filter.mpr ⟨mem_univ _, subset_union_right,
      union_subset (hsub.trans sdiff_subset) sub⟩, ?_⟩
    change (W ∪ U.val) \ U.val = W
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.mp dj h⟩⟩

theorem full_degree (U : Face n j) (hj : j ≤ k) :
    degree (univ : Family n k) U.val = (n-j).choose (k-j) := by
  simpa [degree] using interval_card (t := k) U univ hj (subset_univ _)

theorem face_count (n t : ℕ) : Fintype.card (Face n t) = N n t := by
  simp [N]

theorem allowed_degree (F : Family n k) (e : Face n t) (ht : t ≤ k) :
    degree (allowed F) e.val = B n k t - degree F e.val := by
  have dj : Disjoint (allowed F) F :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have eq := degree_union dj e.val
  rw [allowed, sdiff_union_of_subset (subset_univ _), full_degree e ht] at eq
  unfold B d allowed
  omega

end Designs.Resolvable
