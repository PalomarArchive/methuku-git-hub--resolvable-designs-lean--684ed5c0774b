module

public import ResolvableDesigns.FillBlock

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}

def reject (G : Record n k r) (R : Family n k) (b : ℕ) (x : Fin n) (i : Fin r) :=
  used G x ∪ ((busy G i ∪ fullRows b G).erase x).biUnion (both R x)

theorem Supply.reject_count (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (x : Fin n) (i : Fin r) :
    (reject G R b x i).card ≤ u + (v*k+a)*d := by
  refine (card_union_le _ _).trans (Nat.add_le_add ((used_le G x).trans (p.used_rows h x)) ?_)
  refine card_biUnion_le.trans ?_
  apply (sum_le_sum (fun y hy => p.pair x y (Ne.symm (ne_of_mem_erase hy)))).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply (card_le_card (erase_subset _ _)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add ((busy_le G i).trans
    (Nat.mul_le_mul_right _ (p.used_cols h i))) (p.full_rows_le h))

theorem Supply.safe_hole (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (sub : S ⊆ demands H E) (pending : Sum.inl (x,i) ∈ S)
    (m : T ∈ link R Y x i) (allowed : T ∉ reject G R b x i) :
    Safe G b c (.inl (x,i)) (T,i) := by
  obtain ⟨cap,no⟩ := not_or.mp (mt mem_union.mpr allowed)
  obtain ⟨tr,tx,_⟩ := mem_filter.mp m
  have avoid (y : Fin n) (hy : y ∈ T.val) (ne : y ≠ x) :
      y ∉ busy G i ∪ fullRows b G := by
    intro mem
    exact no (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨ne,mem⟩,mem_filter.mpr ⟨tr,tx,hy⟩⟩)
  constructor
  · intro w hw
    constructor
    · intro e
      change T = w.1 at e
      exact cap (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,e ▸ tx⟩,e.symm⟩)
    · intro e
      apply disjoint_left.mpr
      intro y hy my
      have mem : y ∈ busy G i := mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,e.symm⟩,my⟩
      by_cases ne : y = x
      · subst y
        exact h.hole_free p.away sub pending mem
      exact avoid y hy ne (mem_union.mpr (Or.inl mem))
  · exact fun y hy ne => lt_of_not_ge fun m =>
      avoid y hy ne (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,m⟩)))
  · exact fun no => (no rfl).elim

theorem Supply.for_hole (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (sub : S ⊆ demands H E) (pending : Sum.inl (x,i) ∈ S) :
    ∃ A ⊆ menu R Y (.inl (x,i)), l ≤ A.card ∧ ∀ z ∈ A, Safe G b c (.inl (x,i)) z := by
  let J := link R Y x i \ reject G R b x i
  refine ⟨J.image (fun T => (T,i)), image_mono _ sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ (by intro T U e;exact congrArg Prod.fst e)]
    have a := p.holes i x (hole.mp (sub pending))
    have m := p.reject_count h x i
    exact (show l ≤ (link R Y x i).card - (reject G R b x i).card by omega).trans
      (le_card_sdiff _ _)
  · intro z hz
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
    exact p.safe_hole h sub pending (mem_sdiff.mp hT).1 (mem_sdiff.mp hT).2

end
end Designs.Resolvable.Patch
