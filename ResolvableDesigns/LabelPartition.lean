module

public import ResolvableDesigns.PositionLabels

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {n k q : ℕ} {U : Fin n → Finset (Fin q)} {V : Finset (Fin n)} {C : ℝ}
  {D : Family n k} {T R : Face n k} {x : Fin n} {i j : Fin q}

theorem tag_card (a : Labels D U) (ht : T ∈ D) : (tag a T).card = k := by
  have u : Set.InjOn Prod.fst (tag a T : Set (Fin n × Fin q)) := by
    rintro ⟨x,i⟩ h ⟨y,j⟩ g e
    change x = y at e
    subst y
    obtain ⟨hi,s⟩ := (mem_tag a).mp h
    obtain ⟨hj,t⟩ := (mem_tag a).mp g
    have r : (⟨i,hi⟩ : U x) = ⟨j,hj⟩ := (a x).injective (Subtype.ext (s.trans t.symm))
    rw [show i = j from congrArg Subtype.val r]
  rw [← card_image_iff.mpr u,tag_project a ht,T.property]

theorem tag_same (a : Labels D U) (h : (x,i) ∈ tag a T) (g : (x,i) ∈ tag a R) :
    T = R := by
  obtain ⟨_,rfl⟩ := (mem_tag a).mp h
  obtain ⟨_,rfl⟩ := (mem_tag a).mp g
  rfl

theorem tag_partition (a : Labels D U) : D.image (tag a) ∈ partitions k (slots U) := by
  apply mem_partitions.mpr
  constructor
  · intro A h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    exact tag_card _ ht
  · intro A h B u e
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    obtain ⟨R,hr,rfl⟩ := mem_image.mp u
    apply disjoint_left.mpr
    rintro ⟨x,i⟩ m b
    exact e (congrArg (tag a) (tag_same a m b))
  · ext ⟨x,i⟩
    rw [mem_biUnion,slots,mem_filter]
    constructor
    · rintro ⟨A,h,m⟩
      obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact ⟨mem_univ _,((mem_tag a).mp m).choose⟩
    · rintro ⟨_,m⟩
      let T := a x ⟨i,m⟩
      exact ⟨tag a T.val,mem_image.mpr ⟨_,(mem_through.mp T.property).1,rfl⟩,
        (mem_tag a).mpr ⟨m,rfl⟩⟩

theorem labels_recover {D' : Family n k} (a : Labels D U) (b : Labels D' U)
    (e : D.image (tag a) = D'.image (tag b)) : D ⊆ D' := by
  intro T ht
  obtain ⟨R,hr,f⟩ := mem_image.mp (e ▸ (mem_image_of_mem (tag a) ht) :
    tag a T ∈ D'.image (tag b))
  have t : T = R := Subtype.ext (by rw [← tag_project a ht,← tag_project b hr,f])
  exact t.symm ▸ hr

end
end Designs.Resolvable.Omissions
