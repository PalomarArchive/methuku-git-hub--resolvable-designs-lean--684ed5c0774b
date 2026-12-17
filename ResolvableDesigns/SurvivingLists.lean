module

public import ResolvableDesigns.ListLoss

@[expose] public section
namespace Designs.Resolvable.Patch
open Finset Designs.Resolvable.Greedy
open scoped Classical
noncomputable section

variable {n k r : ℕ} {H Y : Board n r} {R E : Family n k}
  {G : Record n k r} {i : Fin r} {x : Fin n} {T : Face n k}
  {S : Tasks n k r} {b c : ℕ} {u v a d s l : ℕ} {z : Face n k × Fin r}
  {B W X F : Board n r} {D P : Family n k} {f : Colouring n k r}
  {U : Board n r} {R' A : Family n k} {j : Fin r} {m : ℕ}

theorem incident_loss (sub : A ⊆ R) (cut : (R \ R').card ≤ m)
    (col : (Y i \ U i).card ≤ v) :
    (incident A Y i).card ≤
      (univ.filter fun T : R' => i ∈ trimmed A U R' T).card + (m + v * delta 1 R) := by
  have z := (card_union_le (R \ R') (spills R Y U i)).trans
    (Nat.add_le_add cut (spills_count col))
  refine le_trans ?_ (Nat.add_le_add_left z _)
  apply cost_cut
  intro T ht no
  obtain ⟨a,fit⟩ := mem_filter.mp ht
  have r' : T ∈ R' := by
    by_contra miss
    exact no (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨sub a,miss⟩)))
  exact ⟨⟨T,r'⟩,mem_filter.mpr ⟨mem_univ _,trimmed_mem.mpr
    ⟨a,no_spill (sub a) fit (fun h => no (mem_union.mpr (Or.inr h)))⟩⟩,rfl⟩

theorem common_loss (sub : A ⊆ R) (cut : (R \ R').card ≤ m)
    (col : ∀ i, (Y i \ U i).card ≤ v) (i j : Fin r) :
    (common A Y i j).card ≤
      (univ.filter fun T : R' => i ∈ trimmed A U R' T ∧ j ∈ trimmed A U R' T).card +
        (m + 2 * (v * delta 1 R)) := by
  have z : ((R \ R') ∪ (spills R Y U i ∪ spills R Y U j)).card ≤ m + 2 * (v * delta 1 R) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add cut
      ((card_union_le _ _).trans (Nat.add_le_add (spills_count (col i)) (spills_count (col j)))))
  refine le_trans ?_ (Nat.add_le_add_left z _)
  apply cost_cut
  intro T ht no
  obtain ⟨a,fi,fj⟩ := mem_filter.mp ht
  simp only [mem_union,not_or] at no
  have r' : T ∈ R' := Classical.byContradiction fun h => no.1 (mem_sdiff.mpr ⟨sub a,h⟩)
  exact ⟨⟨T,r'⟩,mem_filter.mpr ⟨mem_univ _,trimmed_mem.mpr ⟨a,no_spill (sub a) fi no.2.1⟩,
    trimmed_mem.mpr ⟨a,no_spill (sub a) fj no.2.2⟩⟩,rfl⟩

theorem trimmed_subset (col : ∀ i, U i ⊆ Y i) (T : R') :
    trimmed A U R' T ⊆ palette Y T.val := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun _ h => col i ((trimmed_mem.mp hi).2 h)⟩

theorem remaining_degree (sub : R' ⊆ R) (T : R') :
    (conflicts R' T).card ≤ k * delta 1 R := by
  apply (conflicts_bound T).trans
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  exact fun U _ => (degree_mono sub U.val).trans (degree_le_delta R U)

end
end Designs.Resolvable.Patch
