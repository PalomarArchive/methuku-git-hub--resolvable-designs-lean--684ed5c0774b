module

public import ResolvableDesigns.DrawBind
public import ResolvableDesigns.GreedyRun

@[expose] public section
namespace Designs.Resolvable.Greedy
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Each possible choice belongs to at most one request. The legal part
of the menu can vary with all earlier choices. -/
theorem requests (T : Finset α) (menu : α → Finset β)
    (unique : ∀ i ∈ T, ∀ j ∈ T, ∀ b ∈ menu i, b ∈ menu j → i = j)
    (ok : Finset α → Finset β → Prop) (start : ok T ∅)
    {p : ℝ} (hp : 0 ≤ p)
    (step : ∀ S ⊆ T, ∀ G, ok S G → ∀ i ∈ S,
      ∃ A ⊆ menu i, A.Nonempty ∧ (A.card : ℝ)⁻¹ ≤ p ∧
        ∀ b ∈ A, ok (S.erase i) (insert b G)) :
    ∃ d : Draw (Finset β), d.Spread p ∧ ∀ i, ok ∅ (d.value i) := by
  let rate := fun S : Finset α => fun b => if b ∈ S.biUnion menu then p else 0
  have rp (S : Finset α) (b : β) : 0 ≤ rate S b := by unfold rate; split <;> first | exact hp | exact le_rfl
  let good := fun j S G => S ⊆ T ∧ S.card = j ∧ ok S G
  have init : good T.card T ∅ := ⟨Subset.refl _,rfl,start⟩
  have next (j : ℕ) (S : Finset α) (G : Finset β) (h : good (j+1) S G) :
      ∃ S' : Finset α, ∃ A : Finset β, A.Nonempty ∧
        (∀ b ∈ A, good j S' (insert b G)) ∧
        ∃ c : β → ℝ, (∀ b, 0 ≤ c b) ∧ (∀ b ∈ A, (A.card : ℝ)⁻¹ ≤ c b) ∧
          ∀ b, c b + rate S' b ≤ rate S b := by
    obtain ⟨sub,size,h⟩ := h
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨A,am,ne,cost,safe⟩ := step S sub G h i hi
    refine ⟨S.erase i,A,ne,fun b hb => ⟨(erase_subset _ _).trans sub,
      by rw [card_erase_of_mem hi,size];simp,safe b hb⟩,
      fun b => if b ∈ menu i then p else 0,?_,?_,?_⟩
    · intro b
      dsimp only
      split <;> first | exact hp | exact le_rfl
    · intro b hb
      simpa only [ite_eq_left (am hb)] using cost
    · intro b
      have inc : (S.erase i).biUnion menu ⊆ S.biUnion menu :=
        biUnion_subset_biUnion_of_subset_left menu (erase_subset _ _)
      by_cases m : b ∈ menu i
      · have no : b ∉ (S.erase i).biUnion menu := by
          intro z
          obtain ⟨u,hu,bu⟩ := mem_biUnion.mp z
          exact (ne_of_mem_erase hu) (unique u (sub (mem_of_mem_erase hu)) i (sub hi) b bu m)
        simp only [rate,ite_eq_left m,ite_eq_right no,ite_eq_left (show b ∈ S.biUnion menu from mem_biUnion.mpr ⟨i,hi,m⟩),add_zero,le_refl]
      · by_cases e : b ∈ (S.erase i).biUnion menu
        · simp only [rate,ite_eq_right m,ite_eq_left e,ite_eq_left (inc e),zero_add,le_refl]
        · simpa only [rate,ite_eq_right m,ite_eq_right e,zero_add] using rp S b
  obtain ⟨d,h,c⟩ := run good rate rp next _ _ _ init
  refine ⟨d,?_,?_⟩
  · intro V
    refine (c V).trans ?_
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => rp _ _)
    intro b _
    unfold rate
    split <;> first | exact le_rfl | exact hp
  · intro i
    obtain ⟨S,_,e,h⟩ := h i
    simpa only [empty_union,card_eq_zero.mp e] using h

end
end Designs.Resolvable.Greedy
