module

public import ResolvableDesigns.PatchFinish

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

def spills (R : Family n k) (Y U : Board n r) (i : Fin r) :=
  (Y i \ U i).biUnion fun x => R.filter fun T => x ∈ T.val

def incident (A : Family n k) (Y : Board n r) (i : Fin r) :=
  A.filter fun T => T.val ⊆ Y i

def common (A : Family n k) (Y : Board n r) (i j : Fin r) :=
  A.filter fun T => T.val ⊆ Y i ∧ T.val ⊆ Y j

def trimmed (A : Family n k) (U : Board n r) (R' : Family n k) (T : R') :=
  if T.val ∈ A then palette U T.val else ∅

theorem spills_count (h : (Y i \ U i).card ≤ v) :
    (spills R Y U i).card ≤ v * delta 1 R := by
  refine card_biUnion_le.trans ?_
  have e (x : Fin n) : (R.filter fun T => x ∈ T.val).card ≤ delta 1 R := by
    simpa [degree] using degree_le_delta R (⟨{x},card_singleton _⟩ : Face n 1)
  apply (sum_le_sum (fun x _ => e x)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

theorem no_spill (t : T ∈ R) (h : T.val ⊆ Y i) (ok : T ∉ spills R Y U i) : T.val ⊆ U i := by
  intro x hx
  by_contra no
  exact ok (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨h hx,no⟩,mem_filter.mpr ⟨t,hx⟩⟩)

theorem palette_loss (T : Face n k)
    (h : ∀ x, (univ.filter fun i => x ∈ Y i ∧ x ∉ U i).card ≤ u) :
    (palette Y T).card ≤ (palette U T).card + k*u := by
  let bad (x : Fin n) := univ.filter fun i => x ∈ Y i ∧ x ∉ U i
  have sub : palette Y T ⊆ palette U T ∪ T.val.biUnion bad := by
    intro i hi
    by_cases m : T.val ⊆ U i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,m⟩))
    obtain ⟨x,hx,no⟩ := not_subset.mp m
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hi).2 hx,no⟩⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun x _ => h x)).trans_eq
  rw [sum_const,smul_eq_mul,T.property]

theorem trimmed_mem {T : R'} :
    i ∈ trimmed A U R' T ↔ T.val ∈ A ∧ T.val.val ⊆ U i := by
  by_cases m : T.val ∈ A <;> simp [trimmed,m,palette]

theorem cost_cut {V Z : Family n k} {B : Finset R'}
    (sub : ∀ T ∈ V, T ∉ Z → ∃ t ∈ B, (t : Face n k) = T) :
    V.card ≤ B.card + Z.card := by
  have inc : V ⊆ B.image Subtype.val ∪ Z := by
    intro T ht
    by_cases m : T ∈ Z
    · exact mem_union.mpr (Or.inr m)
    · exact mem_union.mpr (Or.inl (mem_image.mpr (sub T ht m)))
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))

end
end Designs.Resolvable.Patch
