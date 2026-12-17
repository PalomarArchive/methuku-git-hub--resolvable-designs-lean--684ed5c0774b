module

public import ResolvableDesigns.LossBudget

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {n k t m L : ℕ} {F G : Family n k}

structure Plan (t m L : ℕ) (F : Family n k) : Prop where
  order : 2*k ≤ n
  strength : 2 ≤ t
  block : t < k
  rounds : 0 < m
  limit : 0 < L
  host : factor k * delta 1 F ≤ n^(k-1)
  rows : overhead k*m ≤ n^(t-1)
  links : overhead k*m ≤ n^(t-1-1)*L

theorem Plan.choices (p : Plan t m L F) (x : Fin n)
    (size : G.card ≤ n*m) (deg : degree G {x} ≤ (auxCap k+1)*m) :
    n^(k-1) ≤ factor k * (candidates t m L G F x).card := by
  have a := p.strength
  have b := p.block
  apply four_losses
  · unfold factor
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (star_size x (by omega) p.order)
  · exact (Nat.mul_le_mul_left _ (forbidden_budget F x)).trans p.host
  · exact aux_budget G x (by omega) size p.rounds
  · exact row_budget G x (by omega) p.block size deg (by decide) (by simpa using p.rows)
  · exact row_budget G x (by omega) (by omega) size deg p.limit p.links

theorem no_loss {j : ℕ} {A : Family n j} {x : Fin n} {T : Face n k}
    (hx : x ∈ T.val) (avoid : T ∉ loss k x A)
    (U : Face n j) (sub : U.val ⊆ T.val) : U ∉ A := by
  intro hu
  exact avoid (mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨mem_univ _,insert_subset hx sub⟩⟩)

structure Good (t m L : ℕ) (G F : Family n k) (x : Fin n) (T : Face n k) : Prop where
  root : x ∈ T.val
  host : T ∉ F
  extra : ∀ y ∈ T.val, y ≠ x → degree G {y} < auxCap k*m
  rows : ∀ U : Face n t, U.val ⊆ T.val → degree G U.val = 0
  links : ∀ U : Face n (t-1), U.val ⊆ T.val → degree G U.val < L

theorem candidate_good (x : Fin n) {T : Face n k} (a : T ∈ candidates t m L G F x) :
    Good t m L G F x T := by
  obtain ⟨hx,avoid⟩ := mem_sdiff.mp a
  simp only [mem_union,not_or] at avoid
  have root := singleton_subset_iff.mp (mem_filter.mp hx).2
  refine ⟨root, fun h => avoid.1.1.1 (mem_inter.mpr ⟨hx,h⟩),?_,?_,?_⟩
  · intro y hy ne
    have b := no_loss root avoid.1.1.2 (⟨{y},card_singleton _⟩ : Face n 1)
      (singleton_subset_iff.mpr hy)
    exact lt_of_not_ge fun h =>
      b (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,fun hz => ne (mem_singleton.mp hz).symm⟩)
  · intro U hu
    have b := no_loss root avoid.1.2 U hu
    exact Nat.eq_zero_of_not_pos fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro U hu
    have b := no_loss root avoid.2 U hu
    exact lt_of_not_ge fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end Designs.Resolvable.Greedy
