module

public import ResolvableDesigns.DegreeTail

@[expose] public section
namespace Designs.Resolvable.Batches
open Finset
open scoped Classical
noncomputable section

open Real Greedy Sampling Exchange
variable {n k t m q r l : ℕ} {a p η κ C ε : ℝ}
  {R : Roots n l} {A V : Finset (Fin n)}
  {F D G : Family n k} {T : Face n k} {f : Fin 3 → Fin q} {x : Fin n}

/-- Every candidate containing a covered row is forbidden. -/
def forbidden (t : ℕ) (F G : Family n k) :=
  F ∪ (saturated t 1 G).biUnion fun U => completions k U.val

theorem disjoint_host (s : Disjoint D (forbidden t F G)) : Disjoint D F :=
  s.mono_right subset_union_left

theorem free_row (s : Disjoint D (forbidden t F G)) (m : T ∈ D)
    (U : Face n t) (u : U.val ⊆ T.val) : degree G U.val = 0 := by
  by_contra ne
  exact disjoint_left.mp s m (mem_union.mpr (Or.inr (mem_biUnion.mpr
    ⟨U,mem_filter.mpr ⟨mem_univ _,Nat.one_le_iff_ne_zero.mpr ne⟩,
      mem_filter.mpr ⟨mem_univ _,u⟩⟩)))

theorem fresh (hk : t ≤ k) (s : Disjoint D (forbidden t F G)) : Disjoint G D := by
  apply disjoint_left.mpr
  intro T a b
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq (hk.trans_eq T.property.symm)
  have z := free_row s b ⟨U,c⟩ sub
  exact (card_pos.mpr ⟨T,mem_filter.mpr ⟨a,sub⟩⟩).ne' z

theorem packing_extend (hk : t ≤ k) (g : IsPacking t G) (p : IsPacking t D)
    (s : Disjoint D (forbidden t F G)) : IsPacking t (G ∪ D) := by
  apply Finset.sup_le
  intro U _
  rw [degree_union (fresh hk s)]
  by_cases e : degree D U.val = 0
  · rw [e,add_zero]
    exact (degree_le_delta G U).trans g
  obtain ⟨T,m⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  obtain ⟨v,sub⟩ := mem_filter.mp m
  rw [free_row s v U sub,zero_add]
  exact (degree_le_delta D U).trans p

theorem lift_packing (h : IsPacking 2 D) (ht : 2 ≤ t) : IsPacking t D := by
  apply Finset.sup_le
  intro U _
  obtain ⟨X,u,s⟩ := exists_subset_card_eq (ht.trans_eq U.property.symm)
  apply le_trans _ ((degree_le_delta D (⟨X,s⟩ : Face n 2)).trans h)
  apply card_le_card
  intro T m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,u.trans (mem_filter.mp m).2⟩

theorem delta_one (g : ∀ x, degree G {x} ≤ m) : delta 1 G ≤ m := by
  apply Finset.sup_le
  intro X _
  obtain ⟨x,e⟩ := card_eq_one.mp X.property
  rw [e]
  exact g x

end
end Designs.Resolvable.Batches
