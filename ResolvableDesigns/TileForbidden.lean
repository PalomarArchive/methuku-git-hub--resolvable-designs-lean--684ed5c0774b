module

public import ResolvableDesigns.TileGround
public import ResolvableDesigns.ForbiddenPairs

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q : ℕ} {V : Finset (Fin n)} {T : Tiles k m V}
  {x : Fin n} {i : Fin m} {j : Fin q} {f : Fin 3 → Fin q} {w : Word m}
  {D B : Family n k} {C Z : Board n q} {ε η β ρ : ℝ}

namespace Tiles

/-- Reject core blocks with two points in a single tile. -/
def exceptions (T : Tiles k m V) : Family n k :=
  univ.biUnion fun i => ((T.tile i).ground.powersetCard 2).biUnion
    (Omissions.superblocks k V)

theorem exception_count (T : Tiles k m V) (hk : 2 ≤ k) :
    T.exceptions.card ≤ (2*k)^2 * V.card^(k-1) := by
  have h : 1 ≤ k := by omega
  have e (i : Fin m) :
      (((T.tile i).ground.powersetCard 2).biUnion (Omissions.superblocks k V)).card ≤
        (2*k)^2*V.card^(k-2) := by
    refine card_biUnion_le.trans ?_
    have u (U : Finset (Fin n)) (hu : U ∈ (T.tile i).ground.powersetCard 2) :
        (Omissions.superblocks k V U).card ≤ V.card^(k-2) := by
      simpa only [(mem_powersetCard.mp hu).2] using Omissions.superblock_count k V U
    refine (sum_le_sum u).trans ?_
    rw [sum_const,smul_eq_mul,card_powersetCard,(T.tile i).ground_card h]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  have s : m ≤ V.card := by
    have t := card_le_card T.ground_sub
    rw [T.ground_card h] at t
    exact (Nat.le_mul_of_pos_right m (by omega : 0 < 2*k)).trans t
  refine card_biUnion_le.trans ((sum_le_sum (s := univ) (fun i _ => e i)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ s).trans_eq ?_)
  rw [← pow_succ',show k-2+1=k-1 by omega]

theorem small_intersection (h : Disjoint D T.exceptions)
    (s : ∀ A ∈ D, A.val ⊆ V) (A : Face n k) (u : A ∈ D) (i : Fin m) :
    (A.val ∩ (T.tile i).ground).card ≤ 1 := by
  by_contra! p
  obtain ⟨U,v,z⟩ := exists_subset_card_eq (show 2 ≤ (A.val ∩ (T.tile i).ground).card from p)
  exact disjoint_left.mp h u (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
    ⟨U,mem_powersetCard.mpr ⟨v.trans inter_subset_right,z⟩,
      mem_filter.mpr ⟨mem_univ _,v.trans inter_subset_left,s A u⟩⟩⟩)

end Tiles

end
end Designs.Resolvable.Exchange
