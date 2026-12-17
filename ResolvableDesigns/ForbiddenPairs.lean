module

public import ResolvableDesigns.EraseColours
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Designs.Resolvable.Omissions
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k q M : ℕ} {S : Board n q} {V F : Finset (Fin n)}
  {A Z : Board n q} {c d : Colouring n k q} {D E : Family n k}
  {T R : Face n k} {i j : Fin q} {B : Family n k}

def superblocks (k : ℕ) (V U : Finset (Fin n)) : Family n k :=
  univ.filter fun T => U ⊆ T.val ∧ T.val ⊆ V

def within (k : ℕ) (V : Finset (Fin n)) := superblocks k V ∅

def collisions (T : Face n k) (V : Finset (Fin n)) :=
  (T.val.powersetCard 2).biUnion (superblocks k V)

theorem superblock_count (k : ℕ) (V U : Finset (Fin n)) :
    (superblocks k V U).card ≤ V.card^(k-U.card) := by
  refine le_trans ?_ (Nat.choose_le_pow V.card (k-U.card))
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun T => T.val \ U)
  · intro T h
    obtain ⟨_,a,b⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans b,by
      rw [card_sdiff_of_subset a,T.property]⟩
  · intro T h R g e
    dsimp only at e
    apply Subtype.ext
    rw [← sdiff_union_of_subset (mem_filter.mp h).2.1,
      ← sdiff_union_of_subset (mem_filter.mp g).2.1,e]

@[simp] theorem mem_within : T ∈ within k V ↔ T.val ⊆ V := by simp [within,superblocks]

theorem within_count (k : ℕ) (V : Finset (Fin n)) :
    (within k V).card ≤ V.card^k := by simpa [within] using superblock_count k V ∅

theorem collision_mem (s : R.val ⊆ V) (h : 2 ≤ (T.val ∩ R.val).card) :
    R ∈ collisions T V := by
  obtain ⟨U,u,v⟩ := exists_subset_card_eq h
  exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨u.trans inter_subset_left,v⟩,
    mem_filter.mpr ⟨mem_univ _,u.trans inter_subset_right,s⟩⟩

theorem collision_count (T : Face n k) (V : Finset (Fin n)) :
    (collisions T V).card ≤ k^2*V.card^(k-2) := by
  refine card_biUnion_le.trans ?_
  have e (U : Finset (Fin n)) (u : U ∈ T.val.powersetCard 2) :
      (superblocks k V U).card ≤ V.card^(k-2) := by
    simpa only [(mem_powersetCard.mp u).2] using superblock_count k V U
  refine (sum_le_sum e).trans ?_
  rw [sum_const,smul_eq_mul,card_powersetCard,T.property]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

end
end Designs.Resolvable.Omissions
