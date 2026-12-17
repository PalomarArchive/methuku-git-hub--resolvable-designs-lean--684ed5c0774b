module

public import ResolvableDesigns.PartitionRatio
public import ResolvableDesigns.Paint

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Entropy
variable {n k m r M : ℕ} {S R : Finset (Fin n)} {D E : Family n k}
  {T A : Face n k}

def points (D : Family n k) := D.biUnion Subtype.val

def perfect (k : ℕ) (S : Finset (Fin n)) :=
  (univ : Finset (Family n k)).filter fun D =>
    D.image Subtype.val ∈ partitions k S

theorem perfect_count (k : ℕ) (S : Finset (Fin n)) :
    (perfect k S).card = (partitions k S).card := by
  apply card_bij (fun D _ => D.image Subtype.val)
  · exact fun _ h => (mem_filter.mp h).2
  · intro D _ E _ e
    ext T
    have h : T.val ∈ D.image Subtype.val ↔ T.val ∈ E.image Subtype.val := by rw [e]
    simpa [T.property] using h
  · intro P hp
    let D : Family n k := univ.filter fun T => T.val ∈ P
    have e : D.image Subtype.val = P := by
      ext A
      rw [mem_image]
      constructor
      · rintro ⟨T,h,rfl⟩;exact (mem_filter.mp h).2
      · intro h
        exact ⟨⟨A,(mem_partitions.mp hp).size _ h⟩,
          mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    exact ⟨D,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hp⟩,e⟩

theorem perfect_nonempty (s : S.card = m*k) : (perfect k S).Nonempty := by
  rw [← card_pos,perfect_count]
  exact card_pos.mpr (partitions_nonempty s)

def Matching (D : Family n k) : Prop :=
  ∀ T ∈ D, ∀ A ∈ D, T ≠ A → Disjoint T.val A.val

theorem mem_perfect : D ∈ perfect k S ↔ Matching D ∧ points D = S := by
  simp only [perfect,mem_filter,mem_univ,true_and,mem_partitions]
  have e : (D.image Subtype.val).biUnion id = points D := by
    ext x
    simp [points]
  constructor
  · intro h
    exact ⟨fun T ht A ha ne => h.sep _ (mem_image_of_mem _ ht) _
      (mem_image_of_mem _ ha) (fun v => ne (Subtype.ext v)),e.symm.trans h.covers⟩
  · rintro ⟨m,v⟩
    refine ⟨?_,?_,e.trans v⟩
    · intro B h
      obtain ⟨T,_,rfl⟩ := mem_image.mp h
      exact T.property
    · intro B h C t ne
      obtain ⟨T,u,rfl⟩ := mem_image.mp h
      obtain ⟨A,w,rfl⟩ := mem_image.mp t
      exact m _ u _ w (fun e => ne (congrArg Subtype.val e))

theorem Matching.card (h : Matching D) : (points D).card = D.card*k := by
  rw [points,card_biUnion]
  · rw [sum_congr rfl (fun T _ => T.property),sum_const,smul_eq_mul]
  · exact fun T ht A ha ne => h T ht A ha ne

end
end Designs.Resolvable.Omissions
