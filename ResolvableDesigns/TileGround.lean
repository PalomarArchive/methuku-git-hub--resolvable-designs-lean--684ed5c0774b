module

public import ResolvableDesigns.TileSwitch
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q : ℕ} {V : Finset (Fin n)} {T : Tiles k m V}
  {x : Fin n} {i : Fin m} {j : Fin q} {f : Fin 3 → Fin q} {w : Word m}
  {D B : Family n k} {C Z : Board n q} {ε η β ρ : ℝ}

theorem Tile.ground_card (A : Tile n k) (hk : 1 ≤ k) : A.ground.card = 2*k := by
  rw [ground,card_biUnion]
  · simp only [A.size,Fin.sum_univ_succ]
    norm_num
    omega
  exact fun i _ j _ ne => A.dis _ _ ne

namespace Tiles

def ground (T : Tiles k m V) := univ.biUnion (fun i => (T.tile i).ground)

theorem ground_sub (T : Tiles k m V) : T.ground ⊆ V := by
  intro x h
  obtain ⟨i,_,m⟩ := mem_biUnion.mp h
  exact T.valid i m

theorem ground_card (T : Tiles k m V) (hk : 1 ≤ k) : T.ground.card = m*(2*k) := by
  rw [ground,card_biUnion]
  · rw [sum_congr rfl (fun i _ => (T.tile i).ground_card hk),sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul]
  exact fun i _ j _ ne => T.sep _ _ ne

theorem hole_ground (h : x ∈ T.holes f w j) : x ∈ T.ground := by
  obtain ⟨i,_,u⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,mem_univ _,(T.tile i).marked_sub f _ _ j u⟩

theorem hole_colour {a : Fin 4} (h : x ∈ (T.tile i).part a) :
    x ∈ T.holes f w j ↔ j = f (tone (w i) a) := by
  constructor
  · intro t
    obtain ⟨l,_,u⟩ := mem_biUnion.mp t
    have e : l = i := by
      by_contra ne
      exact disjoint_left.mp (T.sep _ _ ne) ((T.tile _).marked_sub f _ _ j u)
        ((T.tile i).part_sub a h)
    subst l
    exact (((T.tile i).mark_iff f h (fun _ => True)).mp u).2
  · intro t
    exact mem_biUnion.mpr ⟨i,mem_univ _,
      ((T.tile i).mark_iff f h (fun _ => True)).mpr ⟨trivial,t⟩⟩

end Tiles

end
end Designs.Resolvable.Exchange
