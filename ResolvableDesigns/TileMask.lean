module

public import ResolvableDesigns.TileForbidden
public import ResolvableDesigns.WordThreshold
public import ResolvableDesigns.OmissionLemma

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q : ℕ} {V : Finset (Fin n)} {T : Tiles k m V}
  {x : Fin n} {i : Fin m} {j : Fin q} {f : Fin 3 → Fin q} {w : Word m}
  {D B : Family n k} {C Z : Board n q} {ε η β ρ : ℝ}

namespace Tiles

theorem prescribes (T : Tiles k m V) (f : Fin 3 → Fin q) (w : Word m) :
    Omissions.Prescribes T.ground (T.holes f w) := by
  constructor
  intro x
  by_cases h : x ∈ T.ground
  · rw [ite_eq_left h]
    obtain ⟨i,_,t⟩ := mem_biUnion.mp h
    obtain ⟨a,_,u⟩ := mem_biUnion.mp t
    apply card_eq_one.mpr
    refine ⟨f (tone (w i) a),?_⟩
    ext j
    rw [Omissions.mem_colours,mem_singleton,hole_colour u]
  · rw [ite_eq_right h,card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun _ m =>
      h (hole_ground (Omissions.mem_colours.mp m))

theorem supports_core (hk : 2 ≤ k) (h : Omissions.Supports univ (T.holes f)
    V T.ground (B ∪ T.exceptions) (wordLoss k) ε D) :
    IsPacking 2 D ∧ Disjoint D B ∧
      ∃ C : Board n q, T.Core f D C ∧ ∀ j, ((V \ C j).card:ℝ) ≤ 2*ε*V.card := by
  have a := disjoint_union_right.mp h.avoids
  obtain ⟨Z,b,u⟩ := h.unfolded
  let C : Board n q := fun i => V \ Z i
  refine ⟨h.linear,a.1,C,⟨fun _ => sdiff_subset,?_,h.internal,
    small_intersection a.2 h.internal⟩,?_⟩
  · refine ((T.words_enough (by omega)).trans u).trans ?_
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨_,l,t⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,t,l⟩
  · intro i
    unfold C
    rw [Finset.sdiff_sdiff_eq_self (b i).1]
    exact (b i).2

end Tiles

end
end Designs.Resolvable.Exchange
