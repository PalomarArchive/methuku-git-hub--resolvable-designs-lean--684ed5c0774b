module

public import ResolvableDesigns.PartitionBound

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Entropy Real
variable {X : Type} [Fintype X] [DecidableEq X]
  {S : Finset X} {P : Finset (Finset X)} {n k m M B : ℕ}

def strip (b : (Fin m × Fin k) ≃ S) (i : Fin m) :=
  univ.image fun j => (b (i,j)).val

omit [Fintype X] in
theorem strip_inj (hk : 1 ≤ k) (b : (Fin m × Fin k) ≃ S) :
    Function.Injective (strip b) := by
  intro i j e
  have a : (b (i,⟨0,hk⟩)).val ∈ strip b j :=
    e ▸ mem_image_of_mem (fun t => (b (i,t)).val) (mem_univ _)
  obtain ⟨z,_,u⟩ := mem_image.mp a
  exact (congrArg Prod.fst (b.injective (Subtype.ext u))).symm

theorem decode_ok (b : (Fin m × Fin k) ≃ S) : decode b ∈ partitions k S := by
  apply mem_partitions.mpr
  constructor
  · intro A h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact fun j l e => congrArg Prod.snd (b.injective (Subtype.ext e))
  · intro A h B t ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨a,_,rfl⟩ := mem_image.mp u
    obtain ⟨z,_,e⟩ := mem_image.mp v
    exact ne (congrArg (strip b) (congrArg Prod.fst (b.injective (Subtype.ext e))).symm)
  · ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨A,h,v⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp v
      exact (b _).property
    · intro hx
      obtain ⟨⟨i,j⟩,t⟩ := b.surjective ⟨x,hx⟩
      exact ⟨strip b i,mem_image_of_mem (strip b) (mem_univ _),
        mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val t⟩⟩

omit [Fintype X] in
theorem same_row {b c : (Fin m × Fin k) ≃ S} {i j : Fin m}
    (e : strip b i = strip c j) :
    ∃ p : Order k, ∀ z, c (j,p z) = b (i,z) := by
  have h (z : Fin k) : ∃ t, c (j,t) = b (i,z) := by
    have g : (b (i,z)).val ∈ strip b i := mem_image_of_mem _ (mem_univ z)
    rw [e] at g
    obtain ⟨t,_,v⟩ := mem_image.mp g
    exact ⟨t,Subtype.ext v⟩
  choose p eq using h
  have inj : Function.Injective p := by
    intro x y u
    exact congrArg Prod.snd (b.injective (show b (i,x) = b (i,y) by rw [← eq x,← eq y,u]))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),eq⟩

end
end Designs.Resolvable.Omissions
