module

public import ResolvableDesigns.TagTotals

@[expose] public section
namespace Designs.Resolvable.Exchange
open Finset
open scoped Classical
noncomputable section

open Real Greedy
variable {n k m q l d : ℕ} {V : Finset (Fin n)} {R : Roots n l}
  {x : Fin n} {u : Fin l} {T : Face n k} {A : Face n (2*k)}
  {B D : Family n k} {G : Family n (2*k)} {ε η β ρ : ℝ}
  {a : Plan m} {L : Fin l → Finset (Fin m)} {H : Finset (Fin l × Fin m)}
  {f : Fin 3 → Fin q} {U : Face n k} {C : Board n q}
  {Y : Tiles k m V} {hk : 1 ≤ k} {i j : Fin m}

theorem groups_bound (R : Roots n l) (D : Family n k) :
    (groups R D).card ≤ (∑ T ∈ D, pure (tag R T)) + (requested R D).card := by
  let S := D.filter fun T => pure (tag R T) = 1
  have e : S.card = ∑ T ∈ D, pure (tag R T) := by
    rw [show S.card = ∑ _ ∈ S, (1:ℕ) by simp]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro T _
    cases tag R T <;> simp [pure]
  let g : Fin l → Tag n k l := Sum.inr
  have sub : groups R D ⊆ S.image (tag R) ∪ (requested R D).image g := by
    intro b v
    cases b with
    | inl T =>
      obtain ⟨U,t,z⟩ := mem_image.mp v
      exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨U,mem_filter.mpr ⟨t,by rw [z];rfl⟩,z⟩))
    | inr u => exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨u,mem_filter.mpr ⟨mem_univ _,v⟩,rfl⟩))
  rw [← e]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le card_image_le))

theorem requested_le (R : Roots n l) (D : Family n k) :
    (requested R D).card ≤ D.card := by
  let g : Fin l → Tag n k l := Sum.inr
  have u : (requested R D).image g ⊆ groups R D := by
    intro b v
    obtain ⟨u,a,rfl⟩ := mem_image.mp v
    exact (mem_filter.mp a).2
  have e := card_le_card u
  rw [card_image_of_injective _ (show Function.Injective g from Sum.inr_injective)] at e
  exact e.trans card_image_le

theorem ProperTest.balance (h : ProperTest R V D) (out : R.inside V) (hk : 1 ≤ k) :
    (k-1)*D.card + (groups R D).card ≤ internalCount R V D + (requested R D).card := by
  rw [h.size_eq out hk,mul_comm (k-1)]
  have e := groups_bound R D
  omega

end
end Designs.Resolvable.Exchange
