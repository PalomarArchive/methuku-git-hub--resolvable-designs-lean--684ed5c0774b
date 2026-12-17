module

public import ResolvableDesigns.GroundSupply

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}

structure GoodGround (m : ℕ) (R : Roots n l) (B : Family n k)
    (V : Finset (Fin n)) (G : Family n (2*k)) : Prop where
  sep : Omissions.Matching G
  size : 2*m ≤ G.card
  inside : ∀ A ∈ G, A.val ⊆ V
  few : passes m (excluded R B V) G

theorem sample_ground (h : Host B V η) (R : Roots n l) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (room : 4*m*k ≤ V.card)
    (hη : 384*η*Omissions.factor (2*k)*V.card ≤ m)
    (tail : 2*((l:ℝ)+1) ≤ exp ((m:ℝ)/192)) :
    ∃ d : Draw (Family n (2*k)), d.Spread (2*Omissions.rate (2*k) V.card) ∧
      ∀ i, GoodGround m R B V (d.value i) := by
  have p : 0 < V.card := lt_of_lt_of_le (by positivity) room
  have hp := (Omissions.rate_pos (2*k) p).le
  obtain ⟨d,s,g⟩ := ground_supply hk hm room
  have t := all_pass s hp (excluded R B V) (h.moment R hk p hη) (by simpa using tail)
  refine Nibble.retain d (GoodGround m R B V) hp s (t.trans ?_)
  rw [Draw.prob,Draw.prob]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨u,a,b⟩ := g i
    exact mem_filter.mpr ⟨mem_univ _,u,a,b,(mem_filter.mp hi).2⟩
  · exact fun i _ _ => (d.pos i).le

namespace GoodGround

theorem available (h : GoodGround m R B V G) :
    m ≤ (G \ banned B V).card := by
  have u : 48*(banned B V ∩ G).card ≤ m := h.few none
  have e := card_inter_add_card_sdiff G (banned B V)
  rw [inter_comm] at e
  have := h.size
  omega

theorem enumerate (h : GoodGround m R B V G) :
    ∃ L : Fin m ↪ Face n (2*k), ∀ i, L i ∈ G ∧ L i ∉ banned B V := by
  obtain ⟨S,a,z⟩ := exists_subset_card_eq h.available
  let e : Fin m ≃ S := Fintype.equivOfCardEq (by simp [z])
  exact ⟨⟨fun i => (e i).val,fun _ _ u => e.injective (Subtype.ext u)⟩,
    fun i => mem_sdiff.mp (a (e i).property)⟩

end GoodGround

end
end Designs.Resolvable.Exchange
