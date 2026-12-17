module

public import ResolvableDesigns.Pending

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}

def ban (G : Record n k r) (c : ℕ) (T : Face n k) :=
  fullCols c G ∪ T.val.biUnion (seen G)

theorem Supply.ban_count (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (T : Face n k) :
    (ban G c T).card ≤ s+k*u := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (p.full_cols_le h)
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun x _ => (seen_le G x).trans (p.used_rows h x))).trans_eq
  rw [sum_const,smul_eq_mul,T.property]

theorem Supply.safe_block (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (sub : S ⊆ demands H E) (pending : Sum.inr T ∈ S)
    (allowed : i ∉ ban G c T) : Safe G b c (.inr T) (T,i) := by
  obtain ⟨cap,no⟩ := not_or.mp (mt mem_union.mpr allowed)
  constructor
  · intro w hw
    refine ⟨h.block_free p.dis sub pending w hw,fun e => disjoint_left.mpr fun y hy m => ?_⟩
    exact no (mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,m⟩,e.symm⟩⟩)
  · intro y hy miss
    exact (miss hy).elim
  · exact fun _ => lt_of_not_ge fun big => cap (mem_filter.mpr ⟨mem_univ _,big⟩)

/-- Each remaining ordinary block can be offered l nonconflicting colours. -/
theorem Supply.for_block (p : Supply H Y R E b c u v a s d l)
    (h : State H Y R E b c S G) (sub : S ⊆ demands H E) (pending : Sum.inr T ∈ S) :
    ∃ A ⊆ menu R Y (.inr T), l ≤ A.card ∧ ∀ z ∈ A, Safe G b c (.inr T) z := by
  let J := palette Y T \ ban G c T
  refine ⟨J.image (fun i => (T,i)),image_mono _ sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ (by intro i j e;exact congrArg Prod.snd e)]
    have a := p.lists T (block.mp (sub pending))
    have m := p.ban_count h T
    exact (show l ≤ (palette Y T).card - (ban G c T).card by omega).trans (le_card_sdiff _ _)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact p.safe_block h sub pending (mem_sdiff.mp hi).2

end
end Designs.Resolvable.Patch
