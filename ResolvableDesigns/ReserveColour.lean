module

public import ResolvableDesigns.PaintUnion

@[expose] public section
namespace Designs.Resolvable
open Finset
open scoped Classical
noncomputable section

variable {n k t j v r : ℕ}

variable {R : Family n k} {Y : Board n r} {q : Fin r → ℕ}

/-- The conflict neighbourhood includes the block itself. -/
def conflicts (R : Family n k) (T : R) : Finset R :=
  univ.filter fun U => ¬ Disjoint T.val.val U.val.val

theorem conflicts_symm (T U : R) (h : U ∈ conflicts R T) : T ∈ conflicts R U :=
  mem_filter.mpr ⟨mem_univ _, fun e => (mem_filter.mp h).2 e.symm⟩

theorem conflicts_bound (T : R) :
    (conflicts R T).card ≤ k * delta 1 R := by
  let A (x : Fin n) := R.filter fun U => {x} ⊆ U.val
  have sub : (conflicts R T).image Subtype.val ⊆ T.val.val.biUnion A := by
    intro U hu
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp (mem_filter.mp hV).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨V.property,singleton_subset_iff.mpr h⟩⟩
  have a := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ Subtype.val_injective] at a
  exact a.trans (by
    apply (sum_le_sum (fun x _ => degree_le_delta R (⟨{x},card_singleton x⟩ : Face n 1))).trans
    rw [sum_const,smul_eq_mul,T.val.property])

theorem reserve_colour {A : R → Finset (Fin r)} {p : ℝ}
    (h : Quota.Regular (fun T : R => palette Y T.val) A (conflicts R) q p)
    (total : ∑ i, q i = R.card) (ne : R.Nonempty) :
    ∃ c : Colouring n k r, Paint R Y c ∧ ∀ i, (c i).card = q i := by
  obtain ⟨d,v,all,size⟩ := h.colour conflicts_symm (by simpa using total)
    (by simpa using card_pos.mpr ne)
  refine ⟨fun i => (d i).image Subtype.val,?_,?_⟩
  · constructor
    · ext T
      constructor
      · intro ht
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
        obtain ⟨U,_,rfl⟩ := mem_image.mp hi
        exact U.property
      · intro ht
        obtain ⟨i,hi⟩ := Quota.used.mp (show (⟨T,ht⟩ : R) ∈ Quota.occupied d by simp [all])
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hi⟩
    · intro i j T hi hj
      obtain ⟨U,a,rfl⟩ := mem_image.mp hi
      obtain ⟨V,b,e⟩ := mem_image.mp hj
      exact v.unique _ _ U a (Subtype.ext e ▸ b)
    · intro i T ht U hu ne
      obtain ⟨T,a,rfl⟩ := mem_image.mp ht
      obtain ⟨U,b,rfl⟩ := mem_image.mp hu
      by_contra bad
      exact v.proper _ T a U b (fun e => ne (congrArg Subtype.val e)) (mem_filter.mpr ⟨mem_univ _,bad⟩)
    · intro i T ht
      obtain ⟨U,a,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp (v.allowed _ _ a)).2
  · intro i
    rw [card_image_of_injective _ Subtype.val_injective,size]

end
end Designs.Resolvable
